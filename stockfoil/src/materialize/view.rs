//! Public view and completed-cursor values and their deterministic binary codecs.
#[cfg(verus_keep_ghost)]
use crate::{
    author::Author,
    wire::metadata_encoding::{encoded_hashes, hash_layout},
    wire::permission_codec::permission_bytes,
    wire::permission_map_codec as maps,
    wire::reader::{fits_count, prefix_count},
};
use crate::{
    commit_hash::CommitHash, error::Error, wire::metadata_encoding::encode_hashes,
    wire::reader::Reader, write_permissions::WritePermissions,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// History heads and write permissions. Bounds outside the view's history grant nothing.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct ViewPoint {
    pub(crate) heads: Vec<CommitHash>,
    pub(crate) write_permissions: WritePermissions,
}

impl ViewPoint {
    pub(crate) proof fn representation(&self)
        ensures self.heads_view() == self.heads@, self.permissions_view() == self.write_permissions,
    {}

    pub closed spec fn heads_view(&self) -> Seq<CommitHash> { self.heads@ }
    pub closed spec fn permissions_view(&self) -> WritePermissions { self.write_permissions }
    pub open spec fn same(&self, other: &Self) -> bool {
        self.heads_view() == other.heads_view() && self.permissions_view().same(&other.permissions_view())
    }
    pub proof fn same_authorization(&self, other: &Self, history: &crate::history::History)
        requires self.same(other),
        ensures history.authorized_from(self.heads_view(), &self.permissions_view()) == history.authorized_from(other.heads_view(), &other.permissions_view()),
    {
        assert forall|h: CommitHash| history.authorized_from(self.heads_view(), &self.permissions_view()).contains(h)
            == history.authorized_from(other.heads_view(), &other.permissions_view()).contains(h) by {
            if history.known(h) {
                let author = history.owners_view()[history.read_state().labels[history.read_state().hashes[h]@ as int] as int];
                crate::permission_refinement::same_rule(history.read_state().hashes, &self.permissions_view(), &other.permissions_view(), author);
            }
        }
        assert(history.authorized_from(self.heads_view(), &self.permissions_view()) =~= history.authorized_from(other.heads_view(), &other.permissions_view()));
    }

    pub fn from_parts(heads: Vec<CommitHash>, write_permissions: WritePermissions) -> (out: Self)
        ensures out.heads_view() == heads@, out.permissions_view() == write_permissions,
    { Self { heads, write_permissions } }
    pub fn heads(&self) -> (out: &[CommitHash]) ensures out@ == self.heads_view(), { &self.heads }
    pub fn write_permissions(&self) -> (out: &WritePermissions) ensures *out == self.permissions_view(), { &self.write_permissions }
}

impl Default for ViewPoint {
    fn default() -> (out: Self)
        ensures out.heads_view() == Seq::<CommitHash>::empty(), out.permissions_view().authors().is_empty(), out.permissions_view().fallback() is Denied,
    { Self { heads: Vec::new(), write_permissions: WritePermissions::default() } }
}

impl Clone for ViewPoint {
    fn clone(&self) -> (out: Self) ensures out.same(self),
    { Self { heads: self.heads.clone(), write_permissions: self.write_permissions.clone() } }
}

/// Completed delivery and visibility progress. Persist atomically with the materialized state.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct MaterializationCursor {
    pub(crate) delivery_heads: Vec<CommitHash>,
    pub(crate) view_point: ViewPoint,
}

impl MaterializationCursor {
    pub(crate) proof fn representation(&self)
        ensures self.delivery_view() == self.delivery_heads@, self.target_view() == self.view_point,
    {}

    pub closed spec fn delivery_view(&self) -> Seq<CommitHash> { self.delivery_heads@ }
    pub closed spec fn target_view(&self) -> ViewPoint { self.view_point }
    pub open spec fn same(&self, other: &Self) -> bool {
        self.delivery_view() == other.delivery_view() && self.target_view().same(&other.target_view())
    }
    pub fn new() -> (out: Self)
        ensures out.delivery_view().len() == 0, out.target_view().heads_view().len() == 0,
            out.target_view().permissions_view().authors().is_empty(), out.target_view().permissions_view().fallback() is Denied,
    { Self::default() }
    pub(crate) fn from_parts(delivery_heads: Vec<CommitHash>, view_point: ViewPoint) -> (out: Self)
        ensures out.delivery_view() == delivery_heads@, out.target_view() == view_point,
    { Self { delivery_heads, view_point } }
    pub fn delivery_heads(&self) -> (out: &[CommitHash]) ensures out@ == self.delivery_view(), { &self.delivery_heads }
    pub fn view_point(&self) -> (out: &ViewPoint) ensures *out == self.target_view(), { &self.view_point }
}

impl Default for MaterializationCursor {
    fn default() -> (out: Self)
        ensures out.delivery_view().len() == 0, out.target_view().heads_view().len() == 0,
            out.target_view().permissions_view().authors().is_empty(), out.target_view().permissions_view().fallback() is Denied,
    { Self { delivery_heads: Vec::new(), view_point: ViewPoint::default() } }
}

impl Clone for MaterializationCursor {
    fn clone(&self) -> (out: Self) ensures out.same(self),
    { Self { delivery_heads: self.delivery_heads.clone(), view_point: self.view_point.clone() } }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for ViewPoint {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}
impl Eq for ViewPoint {}

impl PartialEq for ViewPoint {
    fn eq(&self, other: &Self) -> (out: bool) ensures out == self.same(other),
    { crate::write_permission::same_heads(&self.heads, &other.heads) && self.write_permissions == other.write_permissions }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for MaterializationCursor {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}
impl Eq for MaterializationCursor {}

impl PartialEq for MaterializationCursor {
    fn eq(&self, other: &Self) -> (out: bool) ensures out == self.same(other),
    { crate::write_permission::same_heads(&self.delivery_heads, &other.delivery_heads) && self.view_point == other.view_point }
}


broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

#[cfg(verus_keep_ghost)]
pub type ViewData = (Seq<CommitHash>, Map<Author,Seq<u8>>, Seq<u8>);
#[cfg(verus_keep_ghost)]
pub type CursorData = (Seq<CommitHash>, ViewData);

#[verifier::opaque]
pub(crate) open spec fn hashes_data(bytes: Seq<u8>) -> Seq<CommitHash> {
    Seq::new(prefix_count(bytes) as nat, |i: int| CommitHash(maps::author_at(bytes.subrange(8+32*i,8+32*(i+1))).0))
}
pub(crate) open spec fn hashes_end(bytes: Seq<u8>) -> int { 8+32*prefix_count(bytes) }
pub(crate) proof fn hashes_match(hashes: Seq<CommitHash>, bytes: Seq<u8>)
    requires fits_count(bytes,32), hashes.len() == prefix_count(bytes),
        forall|i: int| 0 <= i < hashes.len() ==> hashes[i].0@ == bytes.subrange(8+32*i,8+32*(i+1)),
    ensures hashes_data(bytes) == hashes,
{
    reveal(hashes_data);
    assert forall|i: int| 0 <= i < hashes.len() implies hashes_data(bytes)[i] == hashes[i] by {
        maps::author_at_unique(Author(hashes[i].0),bytes.subrange(8+32*i,8+32*(i+1)));
    }
    assert(hashes_data(bytes) =~= hashes);
}
pub(crate) proof fn hashes_layout(hashes: Seq<CommitHash>, suffix: Seq<u8>)
    requires hashes.len() <= usize::MAX, (encoded_hashes(hashes)+suffix).len() <= usize::MAX,
    ensures fits_count(encoded_hashes(hashes)+suffix,32), hashes_data(encoded_hashes(hashes)+suffix) == hashes,
        (encoded_hashes(hashes)+suffix).skip(hashes_end(encoded_hashes(hashes)+suffix)) == suffix,
{
    hash_layout(hashes);
    let bytes = encoded_hashes(hashes)+suffix;
    assert(fits_count(bytes,32)) by(nonlinear_arith)
        requires bytes.len() == 8+32*hashes.len()+suffix.len(), prefix_count(bytes) == hashes.len(), hashes.len() <= usize::MAX;
    assert forall|i: int| 0 <= i < hashes.len() implies hashes[i].0@ == bytes.subrange(8+32*i,8+32*(i+1)) by {
        assert(encoded_hashes(hashes).subrange(8+32*i,8+32*(i+1)) == hashes[i].0@);
    }
    hashes_match(hashes,bytes);
    assert(bytes.skip(hashes_end(bytes)) =~= suffix);
}

pub(crate) open spec fn view_data(view: &ViewPoint) -> ViewData {
    (view.heads@,maps::values(&view.write_permissions),permission_bytes(&view.write_permissions.fallback()))
}
pub(crate) open spec fn view_encoded(view: &ViewPoint, bytes: Seq<u8>) -> bool {
    exists|tail: Seq<u8>| maps::encoded(&view.write_permissions,tail) && bytes == encoded_hashes(view.heads@)+tail
}
#[verifier::opaque]
pub(crate) open spec fn view_parse(bytes: Seq<u8>) -> Option<(ViewData,Seq<u8>)> {
    if !fits_count(bytes,32) { None }
    else { match maps::parse(bytes.skip(hashes_end(bytes))) {
        None => None,
        Some((map,fallback,rest)) => Some(((hashes_data(bytes),map,fallback),rest)),
    } }
}
pub(crate) proof fn view_roundtrip(view: &ViewPoint, bytes: Seq<u8>, suffix: Seq<u8>)
    requires view_encoded(view,bytes), (bytes+suffix).len() <= usize::MAX,
    ensures view_parse(bytes+suffix) == Some((view_data(view),suffix)),
{
    reveal(view_parse);
    let tail = choose|tail: Seq<u8>| maps::encoded(&view.write_permissions,tail) && bytes == encoded_hashes(view.heads@)+tail;
    vstd::std_specs::vec::axiom_spec_len(&view.heads);
    assert(bytes+suffix =~= encoded_hashes(view.heads@)+(tail+suffix));
    hashes_layout(view.heads@,tail+suffix);
    maps::encoding_decodes(&view.write_permissions,tail,suffix);
}

pub(crate) proof fn view_data_same(a:&ViewPoint,b:&ViewPoint)
    ensures (view_data(a) == view_data(b)) == a.same(b),
{
    a.representation(); b.representation();
    maps::same_values(&a.write_permissions,&b.write_permissions);
}

pub(crate) proof fn view_encoding_unique(a: &ViewPoint, b: &ViewPoint, first: Seq<u8>, second: Seq<u8>)
    requires a.same(b), view_encoded(a,first), view_encoded(b,second),
    ensures first == second,
{
    a.representation(); b.representation();
    let ta = choose|tail: Seq<u8>| maps::encoded(&a.write_permissions,tail) && first == encoded_hashes(a.heads@)+tail;
    let tb = choose|tail: Seq<u8>| maps::encoded(&b.write_permissions,tail) && second == encoded_hashes(b.heads@)+tail;
    maps::encoding_unique(&a.write_permissions,&b.write_permissions,ta,tb);
}

impl ViewPoint {
    pub(crate) fn encode_into(&self, out: &mut Vec<u8>)
        ensures exists|bytes: Seq<u8>| view_encoded(self,bytes) && final(out)@ == old(out)@+bytes,
    {
        let ghost prefix = out@;
        encode_hashes(out,&self.heads);
        let ghost before = out@;
        crate::wire::permission_map_codec::encode(out,&self.write_permissions);
        proof {
            let tail = choose|bytes: Seq<u8>| maps::encoded(&self.write_permissions,bytes) && out@ == before+bytes;
            let bytes = encoded_hashes(self.heads@)+tail;
            assert(view_encoded(self,bytes));
            assert(out@ == prefix+bytes);
        }
    }

    pub(crate) fn decode_from(r: &mut Reader<'_>) -> (out: Result<Self,Error>)
        ensures match out {
            Ok(view) => view_parse(old(r).unread()) == Some((view_data(&view),final(r).unread())),
            Err(e) => e is Malformed && view_parse(old(r).unread()) is None,
        },
    {
        proof { reveal(view_parse); }
        let ghost bytes = r.unread();
        let heads = r.hashes()?;
        proof { hashes_match(heads@,bytes); }
        let write_permissions = crate::wire::permission_map_codec::decode(r)?;
        Ok(Self { heads,write_permissions })
    }
}

pub(crate) open spec fn magic() -> Seq<u8> { seq![83u8,70u8,77u8,67u8,1u8] }

impl MaterializationCursor {
    pub closed spec fn encoding_matches(&self, bytes: Seq<u8>) -> bool {
        exists|tail: Seq<u8>| view_encoded(&self.view_point,tail)
            && bytes == magic()+encoded_hashes(self.delivery_heads@)+tail
    }
    pub proof fn encoding_deterministic(&self, other: &Self, first: Seq<u8>, second: Seq<u8>)
        requires self.same(other), self.encoding_matches(first), other.encoding_matches(second),
        ensures first == second,
    {
        self.representation(); other.representation();
        let a = choose|tail: Seq<u8>| view_encoded(&self.view_point,tail) && first == magic()+encoded_hashes(self.delivery_heads@)+tail;
        let b = choose|tail: Seq<u8>| view_encoded(&other.view_point,tail) && second == magic()+encoded_hashes(other.delivery_heads@)+tail;
        view_encoding_unique(&self.view_point,&other.view_point,a,b);
    }
    pub closed spec fn codec_data(&self) -> CursorData { (self.delivery_heads@,view_data(&self.view_point)) }
    pub closed spec fn decode_model(bytes: Seq<u8>) -> Option<CursorData> {
        if bytes.len() < 5 || bytes.take(5) != magic() { None }
        else {
            let body = bytes.skip(5);
            if !fits_count(body,32) { None }
            else { match view_parse(body.skip(hashes_end(body))) {
                Some((view,rest)) => if rest.len() == 0 { Some((hashes_data(body),view)) } else { None },
                None => None,
            } }
        }
    }
    pub proof fn same_codec_data(&self, other: &Self)
        ensures (self.codec_data() == other.codec_data()) == self.same(other),
    {
        self.representation(); other.representation();
        self.view_point.representation(); other.view_point.representation();
        maps::same_values(&self.view_point.write_permissions,&other.view_point.write_permissions);
    }

    /// Deterministic, versioned encoding of completed delivery and visibility progress.
    pub fn to_bytes(&self) -> (out: Vec<u8>)
        ensures Self::decode_model(out@) == Some(self.codec_data()), self.encoding_matches(out@),
    {
        let mut out = vec![83u8,70u8,77u8,67u8,1u8];
        encode_hashes(&mut out,&self.delivery_heads);
        let ghost before = out@;
        self.view_point.encode_into(&mut out);
        proof {
            let bytes = choose|bytes: Seq<u8>| view_encoded(&self.view_point,bytes) && out@ == before+bytes;
            vstd::std_specs::vec::axiom_spec_len(&out);
            vstd::std_specs::vec::axiom_spec_len(&self.delivery_heads);
            assert(self.encoding_matches(out@));
            view_roundtrip(&self.view_point,bytes,Seq::empty());
            hashes_layout(self.delivery_heads@,bytes);
            assert(out@.take(5) =~= magic());
            assert(out@.skip(5) =~= encoded_hashes(self.delivery_heads@)+bytes);
        }
        out
    }

    /// Reject malformed collections, duplicate authors, unknown versions/tags and trailing bytes.
    pub fn from_bytes(bytes: &[u8]) -> (out: Result<Self,Error>)
        ensures match out {
            Ok(cursor) => Self::decode_model(bytes@) == Some(cursor.codec_data()),
            Err(e) => e is Malformed && Self::decode_model(bytes@) is None,
        },
    {
        match Self::decode_cursor(bytes) {
            Ok(cursor) => Ok(cursor),
            Err(_) => Err(Error::Malformed("materialization cursor")),
        }
    }

    fn decode_cursor(bytes: &[u8]) -> (out: Result<Self,Error>)
        ensures match out {
            Ok(cursor) => Self::decode_model(bytes@) == Some(cursor.codec_data()),
            Err(e) => e is Malformed && Self::decode_model(bytes@) is None,
        },
    {
        let mut r = Reader::new(bytes);
        let header = r.array::<5>()?;
        if header != [83u8,70u8,77u8,67u8,1u8] { return Err(Error::Malformed("materialization cursor")); }
        proof { assert(header@ =~= magic()); }
        let delivery_heads = r.hashes()?;
        proof { hashes_match(delivery_heads@,bytes@.skip(5)); }
        let ghost tail = r.unread();
        let view_point = ViewPoint::decode_from(&mut r)?;
        r.finish()?;
        Ok(Self { delivery_heads,view_point })
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Author, CommitHash, WritePermission, WritePermissions};

    // Independent copy of the prior format for compatibility, using native conversions.
    fn legacy(cursor: &MaterializationCursor) -> Vec<u8> {
        fn hashes(out: &mut Vec<u8>, values: &[CommitHash]) {
            out.extend((values.len() as u64).to_le_bytes());
            for hash in values {
                out.extend(hash.0);
            }
        }
        fn permission(out: &mut Vec<u8>, p: &WritePermission) {
            match p {
                WritePermission::Unbounded => out.push(0),
                WritePermission::Denied => out.push(1),
                WritePermission::Bounded(heads) => {
                    out.push(2);
                    hashes(out, heads);
                }
            }
        }
        let mut out = b"SFMC\x01".to_vec();
        hashes(&mut out, &cursor.delivery_heads);
        hashes(&mut out, &cursor.view_point.heads);
        let mut entries: Vec<_> = cursor.view_point.write_permissions.iter().collect();
        entries.sort_unstable_by_key(|(author, _)| **author);
        out.extend((entries.len() as u64).to_le_bytes());
        for (author, p) in entries {
            out.extend(author.0);
            permission(&mut out, p);
        }
        permission(&mut out, cursor.view_point.write_permissions.unlisted());
        out
    }

    #[test]
    fn public_cursor_encoding_preserves_the_existing_format() {
        let repeated = vec![
            CommitHash([7; 32]),
            CommitHash([3; 32]),
            CommitHash([7; 32]),
        ];
        for count in 0..16 {
            for fallback in [
                WritePermission::Denied,
                WritePermission::Unbounded,
                WritePermission::Bounded(repeated.clone()),
            ] {
                let mut p = WritePermissions::new().with_unlisted(fallback);
                for i in (0..count).rev() {
                    p.insert(
                        Author([i as u8; 32]),
                        match i % 3 {
                            0 => WritePermission::Unbounded,
                            1 => WritePermission::Denied,
                            _ => WritePermission::Bounded(repeated.clone()),
                        },
                    );
                }
                let cursor = MaterializationCursor::from_parts(
                    repeated.clone(),
                    ViewPoint::from_parts(repeated.clone(), p),
                );
                let bytes = cursor.to_bytes();
                assert_eq!(bytes, legacy(&cursor));
                assert_eq!(MaterializationCursor::from_bytes(&bytes).unwrap(), cursor);
            }
        }
    }

    #[test]
    fn public_cursor_accepts_unique_unsorted_authors_and_rejects_malformed_data() {
        let p = WritePermissions::from([
            (Author([1; 32]), WritePermission::Denied),
            (Author([2; 32]), WritePermission::Unbounded),
        ]);
        let cursor = MaterializationCursor::from_parts(vec![], ViewPoint::from_parts(vec![], p));
        let bytes = cursor.to_bytes();
        let mut reversed = bytes.clone();
        reversed[29..62].copy_from_slice(&bytes[62..95]);
        reversed[62..95].copy_from_slice(&bytes[29..62]);
        let decoded = MaterializationCursor::from_bytes(&reversed).unwrap();
        assert_eq!(decoded, cursor);
        assert_eq!(decoded.to_bytes(), bytes);
        let mut duplicate = bytes.clone();
        duplicate[62..94].copy_from_slice(&bytes[29..61]);
        assert!(MaterializationCursor::from_bytes(&duplicate).is_err());
        for (offset, value) in [(0, 0), (4, 2), (61, 3), (95, 3)] {
            let mut malformed = bytes.clone();
            malformed[offset] = value;
            assert!(MaterializationCursor::from_bytes(&malformed).is_err());
        }
        for len in 0..bytes.len() {
            assert!(MaterializationCursor::from_bytes(&bytes[..len]).is_err());
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(MaterializationCursor::from_bytes(&trailing).is_err());
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn view(
    history: &crate::history::History,
    heads: crate::history::Heads,
    permissions: &crate::write_permissions::WritePermissions,
) -> ViewPoint {
    ViewPoint::from_parts(history.heads(heads).collect(), permissions.clone())
}

#[cfg(all(not(verus_keep_ghost), any(test, feature = "fuzzing")))]
pub(crate) fn plan_changes(
    history: &crate::history::History,
    cursor: &MaterializationCursor,
    target: &ViewPoint,
) -> Result<crate::history::change_plan::Changes, crate::error::Error> {
    let delivery_heads: Vec<_> = history.topology.heads().iter().copied().collect();
    crate::history::change_plan::plan_changes_at(history, cursor, target, &delivery_heads)
}

#[cfg(test)]
mod view_traversal_tests {
    use super::*;
    use crate::history::change_plan::{Batch, Change, emit_next_changes, plan_changes_at};
    use crate::history::events::Vis;
    use crate::{Author, CommitHash, Error, History, WritePermission, WritePermissions};
    use ed25519_dalek::SigningKey;

    #[test]
    fn emitter_preserves_prefix_and_classifies_arbitrary_typed_cursors() {
        let mut history = History::new();
        let mut wrong = History::new();
        let author = Author([1; 32]);
        let hashes = [1, 2, 3, 4].map(|b| CommitHash([b; 32]));
        for (i, hash) in hashes.iter().enumerate() {
            for h in [&mut history, &mut wrong] {
                h.topology
                    .insert(*hash, author, &[], 10 + i as u64, 0)
                    .unwrap();
            }
        }
        let open = || WritePermissions::new().with_unlisted(WritePermission::Unbounded);
        // Arbitrary typed/persisted cursors may name prior visibility separately
        // from prior delivery. Exercise all four classifier cases at this boundary.
        let base = MaterializationCursor::from_parts(
            vec![],
            ViewPoint::from_parts(vec![hashes[0], hashes[2]], open()),
        );
        let target = ViewPoint::from_parts(vec![hashes[1], hashes[2]], open());
        let delivery = vec![hashes[3], hashes[1], hashes[2], hashes[0]];
        let mut changes = plan_changes_at(&history, &base, &target, &delivery).unwrap();
        let sentinel = Change {
            hash: CommitHash([255; 32]),
            payload: 999,
            newly_delivered: false,
            visibility: Vis::Both,
        };
        let mut out = vec![sentinel];
        assert!(matches!(
            emit_next_changes(&history, &mut changes, &mut out, 0).unwrap(),
            Batch::More
        ));
        assert_eq!(out, vec![sentinel]);
        assert_eq!(changes.remaining(), 4);
        for max in [0, usize::MAX] {
            assert!(matches!(
                emit_next_changes(&wrong, &mut changes, &mut out, max),
                Err(Error::WrongHistory)
            ));
            assert_eq!(out, vec![sentinel]);
            assert_eq!(changes.remaining(), 4);
        }
        assert!(matches!(
            emit_next_changes(&history, &mut changes, &mut out, 2).unwrap(),
            Batch::More
        ));
        assert_eq!(out.len(), 3);
        assert_eq!(changes.remaining(), 2);
        history
            .topology
            .insert(CommitHash([0; 32]), author, &[], 100, 0)
            .unwrap();
        let Batch::Complete(cursor) =
            emit_next_changes(&history, &mut changes, &mut out, usize::MAX).unwrap()
        else {
            panic!("complete captured batch");
        };
        let expected = [Vis::Before, Vis::After, Vis::Both, Vis::Neither];
        assert_eq!(out[0], sentinel);
        assert_eq!(out.len(), 5);
        for (i, change) in out[1..].iter().enumerate() {
            assert_eq!(
                *change,
                Change {
                    hash: hashes[i],
                    payload: 10 + i as u64,
                    newly_delivered: true,
                    visibility: expected[i]
                }
            );
        }
        assert_eq!(cursor.delivery_heads(), delivery);
        assert_eq!(cursor.view_point(), &target);
        let finished = out.clone();
        assert!(matches!(
            emit_next_changes(&history, &mut changes, &mut out, 1).unwrap(),
            Batch::Complete(_)
        ));
        assert_eq!(out, finished);
        assert!(matches!(
            emit_next_changes(&wrong, &mut changes, &mut out, 1),
            Err(Error::WrongHistory)
        ));
        assert_eq!(out, finished);
    }

    #[test]
    fn planning_checks_each_head_source_and_uses_the_captured_frontier() {
        let mut history = History::new();
        let alice = Author([1; 32]);
        let [root, later, unknown] = [7, 8, 99].map(|b| CommitHash([b; 32]));
        history.topology.insert(root, alice, &[], 10, 0).unwrap();
        history
            .topology
            .insert(later, alice, &[root], 11, 0)
            .unwrap();
        let open = || WritePermissions::new().with_unlisted(WritePermission::Unbounded);
        let at = |hash| ViewPoint::from_parts(vec![hash], open());
        let cursor = MaterializationCursor::from_parts(vec![root], at(root));
        let target = at(root);
        let unchanged = plan_changes_at(&history, &cursor, &target, &[root]).unwrap();
        assert_eq!(unchanged.remaining(), 0); // The later delivered commit is outside this capture.

        for (old_delivery, before_head, after_head, captured) in [
            (unknown, root, root, root),
            (root, unknown, root, root),
            (root, root, unknown, root),
            (root, root, root, unknown),
        ] {
            let base = MaterializationCursor::from_parts(vec![old_delivery], at(before_head));
            assert!(
                matches!(plan_changes_at(&history, &base, &at(after_head), &[captured]),
                Err(Error::UnknownCommit(h)) if h == unknown)
            );
        }
        for (old_delivery, before_head, after_head) in [
            (later, root, root),
            (root, later, root),
            (root, root, later),
        ] {
            let base = MaterializationCursor::from_parts(vec![old_delivery], at(before_head));
            assert!(matches!(
                plan_changes_at(&history, &base, &at(after_head), &[root]),
                Err(Error::InvalidItem(_))
            ));
        }

        // Permission bounds are not required heads. Missing bounds and known
        // bounds outside the target ancestry both grant nothing.
        for frontier in [unknown, later] {
            let denied = ViewPoint::from_parts(
                vec![root],
                WritePermissions::from([(alice, WritePermission::Bounded(vec![frontier]))]),
            );
            let mut changes = plan_changes_at(&history, &cursor, &denied, &[root]).unwrap();
            let mut records = Vec::new();
            let Batch::Complete(completed) = history
                .next_changes(&mut changes, &mut records, 10)
                .unwrap()
            else {
                panic!("complete retraction");
            };
            assert_eq!(
                records,
                vec![Change {
                    hash: root,
                    payload: 10,
                    newly_delivered: false,
                    visibility: Vis::Before
                }]
            );
            assert_eq!(completed.delivery_heads(), &[root]);
            assert_eq!(completed.view_point(), &denied);
        }
    }

    #[test]
    fn paused_changes_keep_captured_order_and_metadata_across_history_growth() {
        let mut history = History::new();
        let alice = Author([1; 32]);
        let bob = Author([2; 32]);
        let carol = Author([3; 32]);
        let [root, tip, child, independent, later, new_root, merge] =
            [8, 9, 1, 2, 0, 3, 4].map(|b| CommitHash([b; 32]));
        for (hash, author, parents, payload) in [
            (root, alice, vec![], 10),
            (tip, alice, vec![root], 11),
            (child, bob, vec![tip], 12),
            (independent, carol, vec![], 13),
        ] {
            history
                .topology
                .insert(hash, author, &parents, payload, 0)
                .unwrap();
        }
        let target = ViewPoint::from_parts(
            vec![child, independent],
            WritePermissions::from([(alice, WritePermission::Bounded(vec![root]))]),
        );
        let empty = MaterializationCursor::new();
        let mut baseline = history.changes(&empty, &target).unwrap();
        let mut paused = history.changes(&empty, &target).unwrap();
        let mut expected = Vec::new();
        let Batch::Complete(expected_cursor) = history
            .next_changes(&mut baseline, &mut expected, 20)
            .unwrap()
        else {
            panic!("complete baseline");
        };
        assert_eq!(
            expected.iter().map(|c| c.hash).collect::<Vec<_>>(),
            vec![independent, root, tip, child]
        );
        let mut actual = Vec::new();
        assert!(matches!(
            history.next_changes(&mut paused, &mut actual, 1).unwrap(),
            Batch::More
        ));
        assert_eq!(paused.remaining(), 3);
        let wrong = History::new();
        assert!(matches!(
            wrong.next_changes(&mut paused, &mut actual, 0),
            Err(Error::WrongHistory)
        ));
        assert_eq!(paused.remaining(), 3);
        assert_eq!(actual, expected[..1]);

        // Extend a selected chain, introduce a root, then merge across chains.
        history
            .topology
            .insert(later, alice, &[tip], 14, 0)
            .unwrap();
        history
            .topology
            .insert(new_root, carol, &[], 15, 0)
            .unwrap();
        assert!(matches!(
            history.next_changes(&mut paused, &mut actual, 1).unwrap(),
            Batch::More
        ));
        history
            .topology
            .insert(merge, bob, &[child, later, new_root], 16, 0)
            .unwrap();
        let Batch::Complete(cursor) = history.next_changes(&mut paused, &mut actual, 20).unwrap()
        else {
            panic!("complete captured traversal");
        };
        assert_eq!(actual, expected);
        assert_eq!(cursor, expected_cursor);
        assert_eq!(paused.remaining(), 0);
        assert!(matches!(
            history.next_changes(&mut paused, &mut actual, 1).unwrap(),
            Batch::Complete(_)
        ));
        assert_eq!(actual, expected);
        assert!(matches!(
            wrong.next_changes(&mut paused, &mut actual, 1),
            Err(Error::WrongHistory)
        ));
        assert_eq!(actual, expected);
    }

    #[test]
    fn traversal_retains_intervals_not_one_entry_per_record() {
        let author = Author::from(&SigningKey::from_bytes(&[1; 32]));
        let mut history = History::new();
        let mut hashes = Vec::new();
        for i in 0..10_000u64 {
            let mut builder = history
                .begin_commit(author, hashes.last().copied().into_iter().collect())
                .unwrap();
            builder.update(&i.to_le_bytes());
            let prepared = builder.finish();
            hashes.push(prepared.hash);
            history.publish_commit(prepared, i).unwrap();
        }
        let view = history.view_point(&WritePermissions::from([(
            author,
            WritePermission::Bounded(vec![hashes[99]]),
        )]));
        let mut cold = history
            .changes(&MaterializationCursor::new(), &view)
            .unwrap();
        assert_eq!(cold.remaining(), 10_000);
        assert_eq!(
            cold.plan.traversal.as_ref().unwrap().retained_counts(),
            (1, 1, 1, 0)
        );
        let mut batch = Vec::new();
        let cursor = loop {
            batch.clear();
            if let Batch::Complete(cursor) =
                history.next_changes(&mut cold, &mut batch, 128).unwrap()
            {
                break cursor;
            }
        };
        assert_eq!(cold.remaining(), 0);
        assert_eq!(
            cold.plan.traversal.as_ref().unwrap().retained_counts(),
            (0, 0, 0, 0)
        );

        for i in 10_000..10_030u64 {
            let mut builder = history
                .begin_commit(author, vec![*hashes.last().unwrap()])
                .unwrap();
            builder.update(&i.to_le_bytes());
            let prepared = builder.finish();
            hashes.push(prepared.hash);
            history.publish_commit(prepared, i).unwrap();
        }
        // Two disjoint intervals on the same chain: retract 90 earlier writes
        // and deliver 30 new inactive writes, skipping 9,900 unchanged commits.
        let view = history.view_point(&WritePermissions::from([(
            author,
            WritePermission::Bounded(vec![hashes[9]]),
        )]));
        let mut changes = history.changes(&cursor, &view).unwrap();
        assert_eq!(changes.remaining(), 120);
        assert_eq!(
            changes.plan.traversal.as_ref().unwrap().retained_counts(),
            (1, 2, 1, 0)
        );
        batch.clear();
        assert!(matches!(
            history.next_changes(&mut changes, &mut batch, 200).unwrap(),
            Batch::Complete(_)
        ));
        let expected: Vec<_> = hashes[10..100]
            .iter()
            .chain(&hashes[10_000..])
            .copied()
            .collect();
        assert_eq!(batch.iter().map(|c| c.hash).collect::<Vec<_>>(), expected);
    }
}
