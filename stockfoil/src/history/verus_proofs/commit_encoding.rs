//! Specifications and Verus proofs for `super` (`history/commit_encoding.rs`).
#[allow(unused_imports)]
use super::*;
use vstd::prelude::*;

verus! {

pub open spec fn tier(n:u64) -> usize {
    if n < 248 { 0 } else if n < 504 { 1 } else if n < 66040 { 2 }
    else if n < 16843256 { 3 } else if n < 4311810552 { 4 }
    else if n < 1103823438328 { 5 } else if n < 282578800148984 { 6 }
    else if n < 72340172838076920 { 7 } else { 8 }
}

pub open spec fn offset(t:usize) -> u64 {
    match t { 0 => 0, 1 => 248, 2 => 504, 3 => 66040, 4 => 16843256,
        5 => 4311810552, 6 => 1103823438328, 7 => 282578800148984, _ => 72340172838076920 }
}

pub open spec fn encoded(n:u64) -> Seq<u8> {
    if n < 248 { seq![n as u8] }
    else { Seq::new((tier(n)+1) as nat, |i:int| if i == 0 { (247+tier(n)) as u8 }
        else { (((n-offset(tier(n))) as u64) >> ((tier(n) as int-i)*8) as u64) as u8 }) }
}

} // verus!
