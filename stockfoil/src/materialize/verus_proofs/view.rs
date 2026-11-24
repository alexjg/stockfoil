//! Specifications and Verus proofs for `super` (`materialize/view.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

impl ViewPoint {
    pub(crate) proof fn representation(&self)
        ensures self.heads_view() == self.heads@, self.permissions_view() == self.write_permissions,
    {}

    pub open(super) spec fn heads_view(&self) -> Seq<CommitHash> { self.heads@ }

    pub open(super) spec fn permissions_view(&self) -> WritePermissions { self.write_permissions }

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
}

impl MaterializationCursor {
    pub(crate) proof fn representation(&self)
        ensures self.delivery_view() == self.delivery_heads@, self.target_view() == self.view_point,
    {}

    pub open(super) spec fn delivery_view(&self) -> Seq<CommitHash> { self.delivery_heads@ }

    pub open(super) spec fn target_view(&self) -> ViewPoint { self.view_point }

    pub open spec fn same(&self, other: &Self) -> bool {
        self.delivery_view() == other.delivery_view() && self.target_view().same(&other.target_view())
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for ViewPoint {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for MaterializationCursor {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties};

pub type ViewData = (Seq<CommitHash>, Map<Author,Seq<u8>>, Seq<u8>);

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

pub(crate) open spec fn magic() -> Seq<u8> { seq![83u8,70u8,77u8,67u8,1u8] }

impl MaterializationCursor {
    pub open(super) spec fn encoding_matches(&self, bytes: Seq<u8>) -> bool {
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

    pub open(super) spec fn codec_data(&self) -> CursorData { (self.delivery_heads@,view_data(&self.view_point)) }

    pub open(super) spec fn decode_model(bytes: Seq<u8>) -> Option<CursorData> {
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
}

} // verus!
