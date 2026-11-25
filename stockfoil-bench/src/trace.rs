use ed25519_dalek::SigningKey;
use flate2::read::GzDecoder;
use serde::Deserialize;
use std::collections::HashMap;
use std::fs::File;
use std::io::BufReader;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};
use stockfoil::{Author, CommitHash, Signature};

/// Compact binary encoding of text patches for one commit:
/// `u32 patch_count`, then for each patch:
/// `u32 pos, u32 delete_count, u32 insert_byte_len, [u8; insert_byte_len]`.
#[derive(Clone, Debug)]
pub struct TraceTxn {
    pub parents: Vec<usize>,
    pub author: usize,
    pub payload: Vec<u8>,
}

/// Pre-parsed, ready-to-replay commit DAG loaded outside timed/measured regions.
#[derive(Clone, Debug)]
pub struct TraceDag {
    #[allow(dead_code)]
    pub name: String,
    pub keys: Vec<SigningKey>,
    pub authors: Vec<Author>,
    pub txns: Vec<TraceTxn>,
    pub raw_payload_bytes: u64,
    pub expected_end_len: Option<usize>,
}

impl TraceDag {
    pub fn len(&self) -> usize {
        self.txns.len()
    }

    pub fn sign(&self, author_idx: usize, hash: &CommitHash) -> Signature {
        let key = &self.keys[author_idx];
        Signature::from(ed25519_dalek::Signer::sign(key, hash.as_bytes()))
    }

    /// Take a causally closed prefix of at most `limit` transactions.
    ///
    /// Because all traces are topologically ordered (`parent < idx`), any
    /// prefix `0..limit` is guaranteed causally closed.
    pub fn prefix(&self, label: impl Into<String>, limit: usize) -> Self {
        let n = limit.min(self.txns.len());
        let txns = self.txns[..n].to_vec();
        let raw_payload_bytes = txns.iter().map(|t| t.payload.len() as u64).sum();
        let expected_end_len = if n == self.txns.len() {
            self.expected_end_len
        } else {
            None
        };
        Self {
            name: label.into(),
            keys: self.keys.clone(),
            authors: self.authors.clone(),
            txns,
            raw_payload_bytes,
            expected_end_len,
        }
    }
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct RawEditTrace {
    end_content: String,
    num_agents: usize,
    txns: Vec<RawTxn>,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct RawTxn {
    parents: Vec<usize>,
    agent: usize,
    patches: Vec<RawPatch>,
}

#[derive(Debug, Deserialize)]
struct RawPatch(usize, usize, String);

pub fn deterministic_key(seed_group: u32, agent: usize) -> SigningKey {
    let mut bytes = [0u8; 32];
    bytes[..4].copy_from_slice(&seed_group.to_le_bytes());
    bytes[4..12].copy_from_slice(&(agent as u64).to_le_bytes());
    bytes[12..16].copy_from_slice(b"stkf");
    SigningKey::from_bytes(&bytes)
}

pub fn encode_patches(patches: &[(usize, usize, &str)]) -> Vec<u8> {
    let cap: usize = 4 + patches.iter().map(|(_, _, s)| 12 + s.len()).sum::<usize>();
    let mut out = Vec::with_capacity(cap);
    out.extend_from_slice(&(patches.len() as u32).to_le_bytes());
    for &(pos, del, ins) in patches {
        out.extend_from_slice(&(pos as u32).to_le_bytes());
        out.extend_from_slice(&(del as u32).to_le_bytes());
        out.extend_from_slice(&(ins.len() as u32).to_le_bytes());
        out.extend_from_slice(ins.as_bytes());
    }
    out
}

/// Apply compactly encoded patches to a UTF-8 `Vec<char>` buffer (matching the
/// Eg-walker trace's Unicode code point indexing with clamping).
pub fn apply_encoded_patches(doc: &mut Vec<char>, payload: &[u8]) {
    if payload.len() < 4 {
        return;
    }
    let count = u32::from_le_bytes(payload[0..4].try_into().unwrap()) as usize;
    let mut offset = 4;
    for _ in 0..count {
        if offset + 12 > payload.len() {
            break;
        }
        let pos = u32::from_le_bytes(payload[offset..offset + 4].try_into().unwrap()) as usize;
        let del = u32::from_le_bytes(payload[offset + 4..offset + 8].try_into().unwrap()) as usize;
        let ins_len =
            u32::from_le_bytes(payload[offset + 8..offset + 12].try_into().unwrap()) as usize;
        offset += 12;
        if offset + ins_len > payload.len() {
            break;
        }
        let ins = std::str::from_utf8(&payload[offset..offset + ins_len]).unwrap_or("");
        offset += ins_len;

        let start = pos.min(doc.len());
        let end = pos.saturating_add(del).min(doc.len());
        doc.splice(start..end, ins.chars());
    }
}

fn data_path(trace_name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("data")
        .join(format!("{trace_name}.json.gz"))
}

fn seed_for_name(name: &str) -> u32 {
    let mut h = 2166136261u32;
    for b in name.bytes() {
        h ^= u32::from(b);
        h = h.wrapping_mul(16777619);
    }
    h
}

static TRACE_CACHE: OnceLock<Mutex<HashMap<String, Arc<TraceDag>>>> = OnceLock::new();

/// Load and cache a full Eg-walker trace (`"S1"`, `"S2"`, `"S3"`, `"C1"`,
/// `"C2"`, `"A1"`, `"A2"`).
///
/// Sequential single-transaction traces (`S1`–`S3`) are expanded into a linear
/// chain of one commit per patch so they exercise realistic interactive histories.
pub fn load_egwalker(trace_name: &str) -> Arc<TraceDag> {
    let cache = TRACE_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(existing) = cache.lock().unwrap().get(trace_name).cloned() {
        return existing;
    }

    let path = data_path(trace_name);
    let file = File::open(&path)
        .unwrap_or_else(|e| panic!("failed to open trace {}: {e}", path.display()));
    let raw: RawEditTrace = serde_json::from_reader(BufReader::new(GzDecoder::new(file)))
        .unwrap_or_else(|e| panic!("failed to parse trace {}: {e}", path.display()));

    let seed = seed_for_name(trace_name);
    let num_agents = raw.num_agents.max(1);
    let keys: Vec<SigningKey> = (0..num_agents)
        .map(|a| deterministic_key(seed, a))
        .collect();
    let authors: Vec<Author> = keys.iter().map(Author::from).collect();

    let txns: Vec<TraceTxn> = if raw.txns.len() == 1 && raw.txns[0].patches.len() > 1 {
        // Sequential single-txn trace: explode into one commit per patch.
        let single = &raw.txns[0];
        single
            .patches
            .iter()
            .enumerate()
            .map(|(i, RawPatch(pos, del, ins))| TraceTxn {
                parents: if i == 0 { vec![] } else { vec![i - 1] },
                author: single.agent,
                payload: encode_patches(&[(*pos, *del, ins.as_str())]),
            })
            .collect()
    } else {
        raw.txns
            .iter()
            .map(|txn| {
                let patch_refs: Vec<(usize, usize, &str)> = txn
                    .patches
                    .iter()
                    .map(|RawPatch(pos, del, ins)| (*pos, *del, ins.as_str()))
                    .collect();
                TraceTxn {
                    parents: txn.parents.clone(),
                    author: txn.agent,
                    payload: encode_patches(&patch_refs),
                }
            })
            .collect()
    };

    let raw_payload_bytes = txns.iter().map(|t| t.payload.len() as u64).sum();
    let dag = Arc::new(TraceDag {
        name: trace_name.to_string(),
        keys,
        authors,
        txns,
        raw_payload_bytes,
        expected_end_len: Some(raw.end_content.chars().count()),
    });

    cache
        .lock()
        .unwrap()
        .insert(trace_name.to_string(), Arc::clone(&dag));
    dag
}

/// Known commit count for a trace or prefix slice (for B/commit reporting).
pub fn trace_commit_count(trace_name: &str, limit: Option<usize>) -> Option<u64> {
    let full = match trace_name {
        "S1" => 166_296,
        "S2" => 67_620,
        "S3" => 84_635,
        "C1" => 93_151,
        "C2" => 134_476,
        "A1" => 955,
        "A2" => 3_210,
        _ => return limit.map(|n| n as u64),
    };
    Some(limit.map_or(full, |n| n.min(full)) as u64)
}

/// Load a trace or a named causally-closed prefix slice.
pub fn load_slice(trace_name: &str, label: &str, limit: Option<usize>) -> Arc<TraceDag> {
    let full = load_egwalker(trace_name);
    match limit {
        Some(n) if n < full.len() => Arc::new(full.prefix(label, n)),
        _ => full,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn loads_and_validates_all_egwalker_traces() {
        let expected = [
            ("S1", 166_296, 1),
            ("S2", 67_620, 1),
            ("S3", 84_635, 1),
            ("C1", 93_151, 2),
            ("C2", 134_476, 3),
            ("A1", 955, 204),
            ("A2", 3_210, 375),
        ];
        for (name, count, agents) in expected {
            let dag = load_egwalker(name);
            assert_eq!(dag.len(), count, "{name}");
            assert_eq!(dag.authors.len(), agents, "{name}");
            for (idx, txn) in dag.txns.iter().enumerate() {
                assert!(txn.author < dag.authors.len());
                for &p in &txn.parents {
                    assert!(p < idx, "{name}: parent {p} >= idx {idx}");
                }
            }
        }
    }

    #[test]
    fn replays_s1_patches_to_exact_end_length() {
        let dag = load_egwalker("S1");
        let mut buf = Vec::new();
        for txn in &dag.txns {
            apply_encoded_patches(&mut buf, &txn.payload);
        }
        assert_eq!(Some(buf.len()), dag.expected_end_len);
    }
}
