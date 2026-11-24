//! Specifications and Verus proofs for `super` (`materialize/progress.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub struct Totals {
    pub delivered: nat,
    pub activated: nat,
    pub retracted: nat,
    pub rejected: nat,
    pub rebuilt: bool,
}

impl Totals {
    pub open spec fn zero() -> Self {
    Self { delivered:0, activated:0, retracted:0, rejected:0, rebuilt:false }
    }
    pub open spec fn plus(self, counts:Counts) -> Self {
    Self { delivered:(self.delivered + counts.delivered) as nat, activated:(self.activated + counts.activated) as nat,
        retracted:(self.retracted + counts.retracted) as nat, rejected:(self.rejected + counts.rejected) as nat,
        rebuilt:self.rebuilt || counts.rebuilt }
    }
    pub open spec fn fits(self) -> bool {
    self.delivered <= usize::MAX && self.activated <= usize::MAX && self.retracted <= usize::MAX && self.rejected <= usize::MAX
    }
}

pub open spec fn sum(counts:Seq<Counts>) -> Totals
    decreases counts.len(),
{
    if counts.len() == 0 { Totals::zero() } else { sum(counts.drop_last()).plus(counts.last()) }
}

impl Progress {
    pub open spec fn totals(&self) -> Totals {
        Totals { delivered:self.delivered as nat, activated:self.activated as nat, retracted:self.retracted as nat,
            rejected:self.rejected as nat, rebuilt:self.rebuilt }
    }

    pub open spec fn same(&self, other:&Self) -> bool {
        self.heads_before@ == other.heads_before@ && self.heads_after@ == other.heads_after@ && self.totals() == other.totals()
    }
}

} // verus!
