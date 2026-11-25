use crate::trace::{TraceDag, TraceTxn, deterministic_key};
use ed25519_dalek::SigningKey;
use stockfoil::Author;

fn make_payload(tag: u32, idx: usize) -> Vec<u8> {
    let mut buf = [0u8; 24];
    buf[..4].copy_from_slice(&tag.to_le_bytes());
    buf[4..12].copy_from_slice(&(idx as u64).to_le_bytes());
    buf[12..20].copy_from_slice(&((idx as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15)).to_le_bytes());
    buf[20..24].copy_from_slice(b"pld0");
    buf.to_vec()
}

fn build_dag(name: String, seed: u32, num_authors: usize, txns: Vec<TraceTxn>) -> TraceDag {
    let keys: Vec<SigningKey> = (0..num_authors)
        .map(|a| deterministic_key(seed, a))
        .collect();
    let authors: Vec<Author> = keys.iter().map(Author::from).collect();
    let raw_payload_bytes = txns.iter().map(|t| t.payload.len() as u64).sum();
    TraceDag {
        name,
        keys,
        authors,
        txns,
        raw_payload_bytes,
        expected_end_len: None,
    }
}

/// Models a long-lived document matching the legacy `benches/history.rs` shape:
/// 3 active device keys rotating every `rotate_every` commits, mostly linear
/// with occasional two-way forks (every 89) and merges (every 97).
pub fn rotating_linear(n: usize, rotate_every: usize) -> TraceDag {
    let generations = n.div_ceil(rotate_every.max(1)).max(1);
    let num_authors = generations * 3;
    let mut txns = Vec::with_capacity(n);
    let mut tips: Vec<usize> = Vec::new();

    for i in 0..n {
        let generation = i / rotate_every.max(1);
        let author = generation * 3 + (i % 3);
        let parents = if i % 97 == 0 && tips.len() > 1 {
            std::mem::take(&mut tips)
        } else if i % 89 == 0 {
            tips.last().copied().into_iter().collect()
        } else {
            tips.pop().into_iter().collect()
        };
        txns.push(TraceTxn {
            parents,
            author,
            payload: make_payload(0x524f_5431, i),
        });
        tips.push(i);
    }

    build_dag(format!("rotating_linear_{n}"), 0x1001, num_authors, txns)
}

/// `k_peers` offline peers branch from a shared root, each authoring
/// `commits_per_peer` sequential commits, then merge back either via a single
/// wide `k_peers`-parent commit or a balanced binary merge tree.
pub fn fanout_fanin(k_peers: usize, commits_per_peer: usize, wide_merge: bool) -> TraceDag {
    assert!(k_peers >= 2);
    let total_est = 1 + k_peers * commits_per_peer + k_peers;
    let mut txns = Vec::with_capacity(total_est);

    // Shared root authored by peer 0
    txns.push(TraceTxn {
        parents: vec![],
        author: 0,
        payload: make_payload(0x4641_4e00, 0),
    });

    let mut branch_tips = Vec::with_capacity(k_peers);
    for peer in 0..k_peers {
        let mut parent = 0usize;
        for step in 0..commits_per_peer {
            let idx = txns.len();
            txns.push(TraceTxn {
                parents: vec![parent],
                author: peer,
                payload: make_payload(0x4641_4e01, peer * 1_000_000 + step),
            });
            parent = idx;
        }
        branch_tips.push(parent);
    }

    if wide_merge {
        let idx = txns.len();
        txns.push(TraceTxn {
            parents: branch_tips,
            author: 0,
            payload: make_payload(0x4641_4e02, idx),
        });
    } else {
        // Balanced binary merge tree
        let mut frontier = branch_tips;
        let mut round = 0usize;
        while frontier.len() > 1 {
            let mut next = Vec::with_capacity(frontier.len().div_ceil(2));
            let mut i = 0;
            while i < frontier.len() {
                if i + 1 < frontier.len() {
                    let idx = txns.len();
                    txns.push(TraceTxn {
                        parents: vec![frontier[i], frontier[i + 1]],
                        author: (round + i) % k_peers,
                        payload: make_payload(0x4641_4e03, idx),
                    });
                    next.push(idx);
                    i += 2;
                } else {
                    next.push(frontier[i]);
                    i += 1;
                }
            }
            frontier = next;
            round += 1;
        }
    }

    let style = if wide_merge { "wide" } else { "binary" };
    build_dag(
        format!("fanout_fanin_{style}_{k_peers}x{commits_per_peer}"),
        0x2002,
        k_peers,
        txns,
    )
}

/// Two long-lived offline branches diverge from a shared root for
/// `branch_len` commits each, then optionally merge at the end.
/// Returns `(dag, left_tip_idx, right_tip_idx)`.
pub fn deep_unmerged_fork(branch_len: usize, merge_end: bool) -> (TraceDag, usize, usize) {
    let mut txns = Vec::with_capacity(1 + 2 * branch_len + usize::from(merge_end));
    txns.push(TraceTxn {
        parents: vec![],
        author: 0,
        payload: make_payload(0x464f_524b, 0),
    });

    let mut left = 0usize;
    let mut right = 0usize;
    for i in 0..branch_len {
        let l_idx = txns.len();
        txns.push(TraceTxn {
            parents: vec![left],
            author: 0,
            payload: make_payload(0x464f_524c, i),
        });
        left = l_idx;

        let r_idx = txns.len();
        txns.push(TraceTxn {
            parents: vec![right],
            author: 1,
            payload: make_payload(0x464f_5252, i),
        });
        right = r_idx;
    }

    if merge_end {
        let m_idx = txns.len();
        txns.push(TraceTxn {
            parents: vec![left, right],
            author: 0,
            payload: make_payload(0x464f_524d, m_idx),
        });
    }

    let dag = build_dag(format!("deep_fork_2x{branch_len}"), 0x3003, 2, txns);
    (dag, left, right)
}

/// Long-lived Keyhive device-key rotation history: `num_keys` sequential
/// device keys each authoring `commits_per_key` commits (with occasional
/// handoff concurrency between outgoing and incoming keys).
/// Returns `(dag, rotation_anchor_indices)` where entry `k` is the last
/// legitimate commit before device key `k` was rotated out.
pub fn key_rotation(num_keys: usize, commits_per_key: usize) -> (TraceDag, Vec<usize>) {
    assert!(num_keys >= 2 && commits_per_key >= 2);
    let mut txns = Vec::with_capacity(num_keys * commits_per_key);
    let mut rotation_anchors = Vec::with_capacity(num_keys);

    let mut tip: Option<usize> = None;
    for k in 0..num_keys {
        let mut prev_anchor = tip;
        for step in 0..commits_per_key {
            let idx = txns.len();
            let parents = if step == 0 && k > 0 {
                // Incoming key branches from the predecessor's penultimate commit
                // if available, modeling brief overlap during device handoff.
                prev_anchor.into_iter().collect()
            } else if step == 1 && k > 0 {
                // Merge the outgoing key's final commit with the incoming key's first commit.
                let prev_tip = tip.unwrap();
                let mut ps = vec![idx - 1];
                if prev_tip != idx - 1 {
                    ps.push(prev_tip);
                }
                ps
            } else {
                tip.into_iter().collect()
            };
            txns.push(TraceTxn {
                parents,
                author: k,
                payload: make_payload(0x524f_544b, k * 100_000 + step),
            });
            if step + 2 == commits_per_key {
                prev_anchor = Some(idx);
            }
            tip = Some(idx);
        }
        rotation_anchors.push(tip.unwrap());
    }

    let dag = build_dag(
        format!("key_rotation_{num_keys}x{commits_per_key}"),
        0x4004,
        num_keys,
        txns,
    );
    (dag, rotation_anchors)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generators_are_topologically_valid() {
        let dags = vec![
            rotating_linear(500, 100),
            fanout_fanin(8, 20, true),
            fanout_fanin(8, 20, false),
            deep_unmerged_fork(50, true).0,
            key_rotation(16, 10).0,
        ];
        for dag in dags {
            assert!(dag.len() > 0);
            for (idx, txn) in dag.txns.iter().enumerate() {
                assert!(txn.author < dag.authors.len());
                for &p in &txn.parents {
                    assert!(p < idx, "{}: parent {p} >= {idx}", dag.name);
                }
            }
        }
    }
}
