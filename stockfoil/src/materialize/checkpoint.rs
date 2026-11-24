//! Durable checkpoint values, staging/replay transitions, and deterministic serialization.
use crate::{
    commit_hash::CommitHash,
    error::Error,
    materialize::checkpoint_parts as parts,
    materialize::view::{MaterializationCursor, ViewPoint},
    wire::metadata_encoding::encode_u64,
    wire::reader::Reader,
    wire::rejection_codec as rejections,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{
    materialize::checkpoint_parts::{FollowData, ProgressData},
    materialize::view::CursorData,
    wire::reader::{fits_count, prefix_count},
};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/checkpoint.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub use verus_proofs::{CheckpointData, same_progress};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{frame_roundtrip, frame_unique, framed, magic, parse_frame};

verus! {

/// Which view of a ledger a materialization follows.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Follow {
    /// Everything delivered, including unsigned local drafts: the working copy.
    Working,
    /// Authenticated history only. Drafts participate once signed.
    Signed,
    /// Fixed heads. A materialization can follow a branch by changing its pin;
    /// a local edit against it commits on these heads and moves the pin.
    Pinned(Vec<CommitHash>),
}

/// Durable progress of one materialization, to save atomically with its state.
///
/// The checkpoint contains the follow rule, the last completed cursor, rejected
/// hashes (and whether their descendants are tainted), and optionally a captured
/// traversal plus the number of records already processed. It contains no
/// payloads, payload IDs, or process-local indices: a history rebuilt from the
/// same stored items in a different arrival order can interpret it.
///
/// A partial traversal captures **both** its target view and its delivery heads.
/// The target alone is insufficient: change traversals report newly delivered
/// commits even outside that view, and new items may arrive before resuming.
/// Resume re-plans this fixed selection in canonical order and skips the saved
/// record count. The count is of source change records, not subsequent payload
/// requests or suppressed events.
///
/// All named heads must exist on resume: persist items in the sedimentree store
/// before materializing them. A checkpoint is metadata, not a copy of history;
/// it cannot make an unsigned draft durable. Parsing checks structure only;
/// the planner must validate heads and progress against the rebuilt history.
///
/// Serialized size is proportional to heads, permissions, and rejected commits.
/// Rejection reasons are not saved. Collection lengths are checked against the
/// input size before allocation, and unknown versions/tags are rejected.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub struct Checkpoint {
    pub(crate) follow: Follow,
    pub(crate) cursor: MaterializationCursor,
    pub(crate) rejected: BTreeMap<CommitHash, bool>,
    pub(crate) in_progress: Option<InProgress>,
}

/// A fixed traversal, independent of delivery order and later history growth.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub struct InProgress {
    pub target: ViewPoint,
    pub delivery_heads: Vec<CommitHash>,
    pub applied: u64,
}

impl Default for Follow {
    fn default() -> (out: Self) ensures out is Working, { Self::Working }
}

impl Clone for Follow {
    fn clone(&self) -> (out: Self) ensures out.same(self),
    { match self { Self::Working => Self::Working, Self::Signed => Self::Signed, Self::Pinned(heads) => Self::Pinned(heads.clone()) } }
}

impl Clone for InProgress {
    fn clone(&self) -> (out: Self) ensures out.same(self),
    { Self { target: self.target.clone(), delivery_heads: self.delivery_heads.clone(), applied: self.applied } }
}

impl Checkpoint {
    /// Empty state, following `follow`, before any delivery.
    pub fn new(follow: Follow) -> (out: Self)
        ensures out.follow_view() == follow, out.cursor_view().delivery_view().len() == 0,
            out.cursor_view().target_view().heads_view().len() == 0,
            out.cursor_view().target_view().permissions_view().authors().is_empty(),
            out.cursor_view().target_view().permissions_view().fallback() is Denied,
            out.rejected_view().is_empty(), out.progress_view() is None,
    { Self { follow, cursor: MaterializationCursor::new(), rejected: BTreeMap::new(), in_progress: None } }

    pub fn follow(&self) -> (out: &Follow) ensures *out == self.follow_view(), { &self.follow }

    /// Heads of the last **completed** view, not a claim that a partial state
    /// already reflects the entire target. Check [`is_partial`](Self::is_partial)
    /// before using these to label a checkout.
    pub fn heads(&self) -> (out: &[CommitHash]) ensures out@ == self.cursor_view().target_view().heads_view(),
    { self.cursor.view_point().heads() }

    pub fn is_partial(&self) -> (out: bool) ensures out == (self.progress_view() is Some), { self.in_progress.is_some() }

    /// Build pending progress without changing the currently published checkpoint.
    pub(crate) fn prepare_next(&self, base: &MaterializationCursor, target: &ViewPoint,
        delivery: &[CommitHash], processed: u64, done: &Option<MaterializationCursor>) -> (out: Self)
        ensures out.follow_view().same(&self.follow_view()), out.rejected_view() == self.rejected_view(),
            match done {
                Some(cursor) => out.cursor_view().same(cursor) && out.progress_view() is None,
                None => out.cursor_view().same(base) && out.progress_view() is Some
                    && out.progress_view().unwrap().target.same(target)
                    && out.progress_view().unwrap().delivery_heads@ == delivery@
                    && out.progress_view().unwrap().applied == processed,
            },
    {
        let mut next = self.clone();
        match done {
            Some(cursor) => { next.cursor = cursor.clone(); next.in_progress = None; },
            None => {
                next.cursor = base.clone();
                let mut delivery_heads = Vec::new();
                delivery_heads.extend_from_slice(delivery);
                next.in_progress = Some(InProgress { target: target.clone(), delivery_heads, applied: processed });
            },
        }
        next
    }

    /// Reset replay progress while keeping the captured frontier, follow rule and rejections.
    pub(crate) fn restart(&mut self, target: &ViewPoint, delivery: &[CommitHash])
        ensures final(self).follow_view() == old(self).follow_view(), final(self).rejected_view() == old(self).rejected_view(),
            final(self).cursor_view().delivery_view().len() == 0,
            final(self).cursor_view().target_view().heads_view().len() == 0,
            final(self).cursor_view().target_view().permissions_view().authors().is_empty(),
            final(self).cursor_view().target_view().permissions_view().fallback() is Denied,
            final(self).progress_view() is Some && final(self).progress_view().unwrap().target.same(target)
                && final(self).progress_view().unwrap().delivery_heads@ == delivery@
                && final(self).progress_view().unwrap().applied == 0,
    {
        self.cursor = MaterializationCursor::new();
        let mut delivery_heads = Vec::new();
        delivery_heads.extend_from_slice(delivery);
        self.in_progress = Some(InProgress { target: target.clone(), delivery_heads, applied: 0 });
    }

    /// Record a permanent rejection; an existing cascade can never be weakened.
    pub(crate) fn reject(&mut self, hash: CommitHash, cascade: bool) -> (new: bool)
        ensures new == !old(self).rejected_view().contains_key(hash),
            final(self).rejected_view() == old(self).rejected_view().insert(hash,
                cascade || (old(self).rejected_view().contains_key(hash) && old(self).rejected_view()[hash])),
            final(self).follow_view() == old(self).follow_view(), final(self).cursor_view() == old(self).cursor_view(),
            final(self).progress_view() == old(self).progress_view(),
    {
        proof { crate::trusted::stdlib::commit_order_model(); }
        let old = self.rejected.insert(hash, cascade);
        if old == Some(true) { self.rejected.insert(hash, true); }
        old.is_none()
    }
}

impl Default for Checkpoint {
    fn default() -> (out: Self)
        ensures out.follow_view() is Working, out.cursor_view().delivery_view().len() == 0,
            out.cursor_view().target_view().heads_view().len() == 0, out.rejected_view().is_empty(), out.progress_view() is None,
    { Self::new(Follow::Working) }
}

impl Clone for Checkpoint {
    fn clone(&self) -> (out: Self) ensures out.same(self),
    {
        let in_progress = match &self.in_progress { None => None, Some(p) => Some(p.clone()) };
        Self { follow: self.follow.clone(), cursor: self.cursor.clone(), rejected: self.rejected.clone(), in_progress }
    }
}

broadcast use {vstd::seq::group_seq_lemmas,vstd::seq_lib::group_seq_properties};

fn encode_frame(out:&mut Vec<u8>,cursor:&MaterializationCursor)
    ensures exists|bytes:Seq<u8>| framed(cursor,bytes) && final(out)@ == old(out)@+bytes,
{
    let ghost prefix = out@;
    let body = cursor.to_bytes();
    encode_u64(out,body.len() as u64);
    out.extend_from_slice(&body);
    proof {
        let bytes = vstd::bytes::spec_u64_to_le_bytes(body.len() as u64)+body@;
        assert(framed(cursor,bytes));
        assert(out@ == prefix+bytes);
    }
}

fn decode_frame(r:&mut Reader<'_>) -> (out:Result<MaterializationCursor,Error>)
    ensures match out {
        Ok(cursor) => parse_frame(old(r).unread()) == Some((cursor.codec_data(),final(r).unread())),
        Err(e) => e is Malformed && parse_frame(old(r).unread()) is None,
    },
{
    proof { reveal(parse_frame); }
    let ghost original = r.unread();
    let len = r.count(1)?;
    let body = r.take(len)?;
    assert(body@ =~= original.subrange(8,8+len));
    assert(r.unread() =~= original.skip(8+len));
    MaterializationCursor::from_bytes(body)
}

impl Checkpoint {
    /// A deterministic, versioned encoding. Permission maps and rejected sets
    /// are encoded in sorted key order, independent of map insertion order.
    pub fn to_bytes(&self) -> (out:Vec<u8>)
        ensures Self::decode_model(out@) == Some(self.codec_data()), self.encoding_matches(out@),
    {
        let mut out = vec![83u8,70u8,67u8,80u8,1u8];
        parts::encode_follow(&mut out,&self.follow);
        let ghost before_cursor = out@;
        encode_frame(&mut out,&self.cursor);
        let ghost cursor = choose|bytes:Seq<u8>| framed(&self.cursor,bytes) && out@ == before_cursor+bytes;
        let ghost before_rejected = out@;
        rejections::encode(&mut out,&self.rejected);
        let ghost rejected = choose|bytes:Seq<u8>| rejections::encoded(self.rejected@,bytes) && out@ == before_rejected+bytes;
        let ghost before_progress = out@;
        parts::encode_progress(&mut out,&self.in_progress);
        proof {
            let progress = choose|bytes:Seq<u8>| parts::progress_encoded(&self.in_progress,bytes) && out@ == before_progress+bytes;
            vstd::std_specs::vec::axiom_spec_len(&out);
            assert(out@ == magic()+parts::follow_bytes(&self.follow)+cursor+rejected+progress);
            assert(self.encoding_matches(out@));
            parts::progress_roundtrip(&self.in_progress,progress,Seq::empty());
            rejections::encoding_decodes(self.rejected@,rejected,progress);
            frame_roundtrip(&self.cursor,cursor,rejected+progress);
            parts::follow_roundtrip(&self.follow,cursor+(rejected+progress));
            assert(out@.take(5) =~= magic());
            assert(out@.skip(5) =~= parts::follow_bytes(&self.follow)+(cursor+(rejected+progress)));
        }
        out
    }

    /// Decode a checkpoint without consulting a history. Invalid/truncated
    /// collections, duplicate keys, trailing bytes, and unknown versions or
    /// tags are errors. Semantic validation happens when the planner resumes.
    pub fn from_bytes(bytes:&[u8]) -> (out:Result<Self,Error>)
        ensures match out {
            Ok(checkpoint) => Self::decode_model(bytes@) == Some(checkpoint.codec_data()),
            Err(e) => e is Malformed && Self::decode_model(bytes@) is None,
        },
    {
        match Self::decode(bytes) { Ok(c) => Ok(c), Err(_) => Err(Error::Malformed("materialization checkpoint")) }
    }

    fn decode(bytes:&[u8]) -> (out:Result<Self,Error>)
        ensures match out {
            Ok(checkpoint) => Self::decode_model(bytes@) == Some(checkpoint.codec_data()),
            Err(e) => e is Malformed && Self::decode_model(bytes@) is None,
        },
    {
        let mut r = Reader::new(bytes);
        let header = r.array::<5>()?;
        if header != [83u8,70u8,67u8,80u8,1u8] { return Err(Error::Malformed("checkpoint version")); }
        proof { assert(header@ =~= magic()); }
        let follow = parts::decode_follow(&mut r)?;
        let cursor = decode_frame(&mut r)?;
        let rejected = rejections::decode(&mut r)?;
        let in_progress = parts::decode_progress(&mut r)?;
        r.finish()?;
        Ok(Self { follow,cursor,rejected,in_progress })
    }
}

} // verus!

#[cfg(test)]
mod codec_tests {
    use super::*;
    use crate::materialize::view::ViewPoint;
    use crate::{Author, CommitHash, Follow, WritePermission, WritePermissions};
    use std::collections::BTreeMap;

    // Independent copy of the previous outer format, with native length/boolean conversions.
    fn legacy(checkpoint: &Checkpoint) -> Vec<u8> {
        fn hashes(out: &mut Vec<u8>, heads: &[CommitHash]) {
            out.extend((heads.len() as u64).to_le_bytes());
            for h in heads {
                out.extend(h.0);
            }
        }
        let mut out = b"SFCP\x01".to_vec();
        match &checkpoint.follow {
            Follow::Working => out.push(0),
            Follow::Signed => out.push(1),
            Follow::Pinned(heads) => {
                out.push(2);
                hashes(&mut out, heads);
            }
        }
        let cursor = checkpoint.cursor.to_bytes();
        out.extend((cursor.len() as u64).to_le_bytes());
        out.extend(cursor);
        out.extend((checkpoint.rejected.len() as u64).to_le_bytes());
        for (h, cascade) in &checkpoint.rejected {
            out.extend(h.0);
            out.push(u8::from(*cascade));
        }
        match &checkpoint.in_progress {
            None => out.push(0),
            Some(p) => {
                out.push(1);
                p.target.encode_into(&mut out);
                hashes(&mut out, &p.delivery_heads);
                out.extend(p.applied.to_le_bytes());
            }
        }
        out
    }

    #[test]
    fn checkpoint_format_is_compatible_for_all_follow_and_progress_variants() {
        let heads = vec![
            CommitHash([7; 32]),
            CommitHash([3; 32]),
            CommitHash([7; 32]),
        ];
        let mut permissions =
            WritePermissions::new().with_unlisted(WritePermission::Bounded(heads.clone()));
        permissions.insert(Author([2; 32]), WritePermission::Denied);
        permissions.insert(Author([1; 32]), WritePermission::Unbounded);
        let target = ViewPoint::from_parts(heads.clone(), permissions);
        for follow in [
            Follow::Working,
            Follow::Signed,
            Follow::Pinned(vec![]),
            Follow::Pinned(heads.clone()),
        ] {
            for applied in [None, Some(0), Some(1), Some(u64::MAX)] {
                for rejected in [
                    BTreeMap::new(),
                    BTreeMap::from([(heads[0], false), (heads[1], true)]),
                ] {
                    let checkpoint = Checkpoint {
                        follow: follow.clone(),
                        cursor: MaterializationCursor::from_parts(heads.clone(), target.clone()),
                        rejected,
                        in_progress: applied.map(|applied| InProgress {
                            target: target.clone(),
                            delivery_heads: heads.clone(),
                            applied,
                        }),
                    };
                    let bytes = checkpoint.to_bytes();
                    assert_eq!(bytes, legacy(&checkpoint));
                    assert_eq!(Checkpoint::from_bytes(&bytes).unwrap(), checkpoint);
                }
            }
        }
    }

    #[test]
    fn checkpoint_rejection_entries_accept_unsorted_keys_and_reject_duplicates_and_bad_flags() {
        let mut checkpoint = Checkpoint::new(Follow::Working);
        checkpoint.rejected =
            BTreeMap::from([(CommitHash([1; 32]), false), (CommitHash([2; 32]), true)]);
        let bytes = checkpoint.to_bytes();
        let start = 5 + 1 + 8 + checkpoint.cursor.to_bytes().len() + 8;
        let mut unsorted = bytes.clone();
        unsorted[start..start + 33].copy_from_slice(&bytes[start + 33..start + 66]);
        unsorted[start + 33..start + 66].copy_from_slice(&bytes[start..start + 33]);
        let decoded = Checkpoint::from_bytes(&unsorted).unwrap();
        assert_eq!(decoded, checkpoint);
        assert_eq!(decoded.to_bytes(), bytes);
        let mut duplicate = bytes.clone();
        duplicate[start + 33..start + 65].copy_from_slice(&bytes[start..start + 32]);
        assert!(Checkpoint::from_bytes(&duplicate).is_err());
        for offset in [start + 32, start + 65, start + 66] {
            let mut malformed = bytes.clone();
            malformed[offset] = 2;
            assert!(Checkpoint::from_bytes(&malformed).is_err());
        }
        for len in 0..bytes.len() {
            assert!(Checkpoint::from_bytes(&bytes[..len]).is_err());
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(Checkpoint::from_bytes(&trailing).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
impl Checkpoint {
    /// Rejected commits and whether each taints its descendants, in hash order.
    pub fn rejected(
        &self,
    ) -> impl ExactSizeIterator<Item = (crate::commit_hash::CommitHash, bool)> + '_ {
        self.rejected
            .iter()
            .map(|(&hash, &cascade)| (hash, cascade))
    }
}

#[cfg(test)]
mod tests;
