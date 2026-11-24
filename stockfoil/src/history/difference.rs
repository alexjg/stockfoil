//! Complete chain-by-chain difference enumeration using the verified tree iterator.
use crate::history::clock::NodeIdx;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::{history::chain_tables, history::clock::below};
use crate::{history::clock, history::tree::Clock};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/difference.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    delta_member, difference_distinct, difference_membership, difference_prefix, prefix_membership,
    selected, selection, selection_membership, tables_view,
};
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::{interval_is_selection, prefix_distinct, selection_distinct};

verus! {

pub(crate) fn difference(chain_nodes: &[Vec<NodeIdx>], after: &Clock, before: &Clock, out: &mut Vec<NodeIdx>)
    requires after.ordered(), before.ordered(),
        forall|c: u32| after.contents().contains_key(c) ==> c < chain_nodes.len(),
        forall|c: int| 0 <= c < chain_nodes.len() ==> clock::ordered(chain_nodes[c]@),
    ensures final(out)@ == old(out)@ + difference_prefix(tables_view(chain_nodes@), after.sequence(), before, after.sequence().len()),
        forall|node: NodeIdx| final(out)@.subrange(old(out)@.len() as int, final(out)@.len() as int).contains(node)
            == delta_member(tables_view(chain_nodes@), after, before, node),
{
    proof { after.sequence_correct(); }
    let ghost initial = out@;
    let ghost mut done: nat = 0;
    let mut iter = after.entries();
    loop
        invariant after.ordered(), before.ordered(), done <= after.sequence().len(),
            iter.remaining() == after.sequence().skip(done as int),
            out@ == initial + difference_prefix(tables_view(chain_nodes@), after.sequence(), before, done),
            forall|c: u32| after.contents().contains_key(c) ==> c < chain_nodes.len(),
            forall|c: int| 0 <= c < chain_nodes.len() ==> clock::ordered(chain_nodes[c]@),
        ensures out@ == initial + difference_prefix(tables_view(chain_nodes@), after.sequence(), before, after.sequence().len()),
        decreases iter.remaining().len(),
    {
        let coordinate = iter.next();
        match coordinate {
            None => break,
            Some((chain, tip)) => {
                proof {
                    after.sequence_correct();
                    assert(after.sequence()[done as int] == (chain, tip));
                }
                let nodes = &chain_nodes[chain as usize];
                let previous = before.position(chain);
                let (start, end) = clock::difference_range(nodes, tip, previous);
                proof { interval_is_selection(nodes@, start as int, end as int, tip, previous); }
                let ghost prior = out@;
                let mut i = start;
                while i < end
                    invariant start <= i <= end <= nodes.len(), out@ == prior + nodes@.subrange(start as int, i as int),
                    decreases end - i,
                {
                    out.push(nodes[i]);
                    i += 1;
                    assert(out@ =~= prior + nodes@.subrange(start as int, i as int));
                }
                proof {
                    done = done + 1;
                    assert(out@ =~= initial + difference_prefix(tables_view(chain_nodes@), after.sequence(), before, done));
                }
            },
        }
    }
    proof {
        assert(out@.subrange(initial.len() as int, out@.len() as int) =~=
            difference_prefix(tables_view(chain_nodes@), after.sequence(), before, after.sequence().len()));
        assert forall|node: NodeIdx| out@.subrange(initial.len() as int, out@.len() as int).contains(node)
            == delta_member(tables_view(chain_nodes@), after, before, node) by {
            difference_membership(tables_view(chain_nodes@), after, before, node);
        }
    }

}

pub(crate) fn symmetric_difference(chain_nodes: &[Vec<NodeIdx>], a: &Clock, b: &Clock, out: &mut Vec<NodeIdx>)
    requires a.ordered(), b.ordered(),
        forall|c: u32| a.contents().contains_key(c) || b.contents().contains_key(c) ==> c < chain_nodes.len(),
        forall|c: int| 0 <= c < chain_nodes.len() ==> clock::ordered(chain_nodes[c]@),
    ensures final(out)@ == old(out)@
        + difference_prefix(tables_view(chain_nodes@), a.sequence(), b, a.sequence().len())
        + difference_prefix(tables_view(chain_nodes@), b.sequence(), a, b.sequence().len()),
{
    difference(chain_nodes, a, b, out);
    difference(chain_nodes, b, a, out);
}

} // verus!
