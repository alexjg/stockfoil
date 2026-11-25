//! Specifications and Verus proofs for `super` (`history/events.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub open spec fn before(vis: Vis) -> bool {
    matches!(vis, Vis::Before | Vis::Both)
}

pub open spec fn after(vis: Vis) -> bool {
    matches!(vis, Vis::After | Vis::Both)
}

} // verus!
