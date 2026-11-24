//! Specifications and Verus proofs for `super` (`write_permissions.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq::group_seq_lemmas, vstd::seq_lib::group_seq_properties, vstd::seq_lib::group_seq_lib_default};

impl WritePermissions {
    pub proof fn same_comparison(&self, a: &Self, b: &Self)
        requires a.same(b),
        ensures self.same(a) == self.same(b),
    {
        assert forall|key: Author| self.authors().contains_key(key) && a.authors().contains_key(key)
            implies self.authors()[key].same(&a.authors()[key]) == self.authors()[key].same(&b.authors()[key]) by {}
    }

    pub open spec fn same(&self, other: &Self) -> bool {
        self.authors().dom() == other.authors().dom() && self.fallback().same(&other.fallback())
            && forall|a: Author| self.authors().contains_key(a) ==> self.authors()[a].same(&other.authors()[a])
    }

    pub open(super) spec fn authors(&self) -> Map<Author, WritePermission> { self.authors@ }

    pub open(super) spec fn fallback(&self) -> WritePermission { self.unlisted }

    pub open spec fn rule(&self, author: Author) -> WritePermission {
        if self.authors().contains_key(author) { self.authors()[author] } else { self.fallback() }
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for WritePermissions {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { self.same(other) }
}

} // verus!
