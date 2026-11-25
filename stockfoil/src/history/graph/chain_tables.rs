//! Production updates to the ordered chain-node tables and their current tips.
#[cfg(any(test, verus_keep_ghost))]
use crate::history::clock::NodeIdx;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::history::difference::tables_view;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs/chain_tables.rs"]
pub(crate) mod verus_proofs;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use verus_proofs::row_append;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
pub(crate) use verus_proofs::{
    extended, extension_preserves_layout, extension_valid, row_ordered, row_valid, table_layout,
    valid,
};

verus! {

/// Append to a selected existing chain, or allocate the next contiguous chain.
/// Selection of a same-author ancestral tip is a separate History obligation.
#[cfg(any(test, verus_keep_ghost))]
pub(crate) fn append(
    tips: &mut Vec<NodeIdx>, tables: &mut Vec<Vec<NodeIdx>>, chain: u32, position: NodeIdx,
)
    requires valid(old(tips)@, tables_view(old(tables)@)), chain <= old(tips).len(),
        chain < old(tips).len() ==> old(tips)@[chain as int]@ < position@,
    ensures valid(final(tips)@, tables_view(final(tables)@)),
        final(tips)@ == if chain < old(tips).len() { old(tips)@.update(chain as int, position) }
            else { old(tips)@.push(position) },
        tables_view(final(tables)@) == extended(tables_view(old(tables)@), chain, position),
{
    let ghost initial = tables_view(tables@);
    proof { extension_valid(tips@, initial, chain, position); }
    if (chain as usize) < tips.len() {
        tips[chain as usize] = position;
        tables[chain as usize].push(position);
        assert(tables_view(tables@) =~= extended(initial, chain, position));
    } else {
        assert(chain == initial.len());
        tips.push(position);
        let row = vec![position];
        assert(row@ =~= seq![position]);
        tables.push(row);
        assert(tables_view(tables@) =~= extended(initial, chain, position));
    }
}

} // verus!
