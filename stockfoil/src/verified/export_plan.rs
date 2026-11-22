//! An owned export snapshot and its acknowledgement bookkeeping. The
//! caller decides when delivery is durable; this type only records that decision.
use super::{
    api_error::Error,
    export_cursor::ExportCursor,
    history_data::{Certificate, ItemId},
    received_publish::copy_item_id,
};
use std::{collections::BTreeSet, sync::Arc};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    super::export_cursor::{CursorItem, cursor_items, insert_view, item_view},
    vstd::prelude::*,
};

verus! {

/// Items to send a destination, captured in dependency order. Later
/// admissions belong to a later plan. Dependencies not provided by earlier
/// slots must already be admitted at the destination, as its cursor promises.
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub struct ExportPlan {
    pub(crate) history: u64,
    pub(crate) added: Vec<Arc<Certificate>>,
    pub(crate) retired: Vec<ItemId>,
    pub(crate) kept: BTreeSet<ItemId>,
    pub(crate) acknowledged: Vec<bool>,
}

spec fn ack_prefix(ids: Seq<CursorItem>, flags: Seq<bool>, n: nat) -> ISet<CursorItem> {
    ISet::new(|key: CursorItem| exists|i: int| 0 <= i < n && #[trigger] ids[i] == key && flags[i])
}

#[verifier::spinoff_prover]
proof fn extend_ack_prefix(ids: Seq<CursorItem>, flags: Seq<bool>, n: nat)
    ensures ack_prefix(ids, flags, n+1) == if flags[n as int] {
        ack_prefix(ids, flags, n).insert(ids[n as int])
    } else { ack_prefix(ids, flags, n) },
{
    let prefix = ack_prefix(ids, flags, n);
    let after = ack_prefix(ids, flags, n+1);
    assert forall|key: CursorItem| after.contains(key) implies
        prefix.contains(key) || (flags[n as int] && ids[n as int] == key) by {
        let i = choose|i: int| 0 <= i <= n && ids[i] == key && flags[i];
        if i < n { assert(prefix.contains(key)); }
    }
    assert forall|key: CursorItem| prefix.contains(key) || (flags[n as int] && ids[n as int] == key) implies
        after.contains(key) by {
        if prefix.contains(key) {
            let i = choose|i: int| 0 <= i < n && ids[i] == key && flags[i];
            assert(0 <= i <= n && ids[i] == key && flags[i]);
        }
    }
    assert(after =~= if flags[n as int] { prefix.insert(ids[n as int]) } else { prefix });
}

impl ExportPlan {
    pub closed spec fn added_ids(&self) -> Seq<CursorItem> {
        self.added@.map(|_i: int, cert: Arc<Certificate>| item_view(cert.id))
    }
    pub closed spec fn retired_ids(&self) -> Seq<CursorItem> {
        self.retired@.map(|_i: int, id: ItemId| item_view(id))
    }
    pub closed spec fn kept_ids(&self) -> ISet<CursorItem> { cursor_items(self.kept@) }
    pub closed spec fn acknowledgement_flags(&self) -> Seq<bool> { self.acknowledged@ }

    pub(crate) proof fn capture_views(&self)
        ensures self.added_ids() == self.added@.map(|_i: int, cert: Arc<Certificate>| item_view(cert.id)),
            self.retired_ids() == self.retired@.map(|_i: int, id: ItemId| item_view(id)),
            self.kept_ids() == cursor_items(self.kept@), self.acknowledgement_flags() == self.acknowledged@,
    {}

    pub closed spec fn same_snapshot(&self, before: &Self) -> bool {
        self.history == before.history && self.added@ == before.added@
            && self.retired@ == before.retired@ && self.kept@ == before.kept@
    }

    pub(crate) proof fn snapshot_facts(&self, before: &Self)
        requires self.same_snapshot(before),
        ensures self.added_ids() == before.added_ids(), self.retired_ids() == before.retired_ids(),
            self.kept_ids() == before.kept_ids(), self.history == before.history, self.added@ == before.added@,
    {}

    pub closed spec fn cursor_view(&self) -> ISet<CursorItem> {
        let n = if self.added@.len() < self.acknowledged@.len() { self.added@.len() } else { self.acknowledged@.len() };
        self.kept_ids().union(ack_prefix(self.added_ids(), self.acknowledgement_flags(), n))
    }

    pub(crate) proof fn cursor_facts(&self)
        ensures forall|key: CursorItem| #[trigger] self.cursor_view().contains(key) <==>
            (self.kept_ids().contains(key) || exists|i: int|
                #![trigger self.added_ids()[i]]
                0 <= i < self.added_ids().len() && i < self.acknowledgement_flags().len()
                    && self.acknowledgement_flags()[i] && self.added_ids()[i] == key),
        self.acknowledgement_flags().len() == self.added_ids().len()
            && (forall|i: int| 0 <= i < self.acknowledgement_flags().len() ==> self.acknowledgement_flags()[i]) ==>
            self.cursor_view() == self.kept_ids().union(self.added_ids().to_set().to_iset()),
    {
        let n = if self.added@.len() < self.acknowledged@.len() { self.added@.len() } else { self.acknowledged@.len() };
        let keys = self.added_ids();
        let flags = self.acknowledgement_flags();
        let selected = ack_prefix(keys, flags, n);
        assert forall|key: CursorItem| self.cursor_view().contains(key) <==>
            (self.kept_ids().contains(key) || exists|i: int|
                #![trigger self.added_ids()[i]]
                0 <= i < self.added_ids().len() && i < self.acknowledgement_flags().len()
                    && self.acknowledgement_flags()[i] && self.added_ids()[i] == key) by {};
        if flags.len() == keys.len() && (forall|i: int| 0 <= i < flags.len() ==> flags[i]) {
            assert(selected =~= keys.to_set().to_iset());
            assert(self.cursor_view() =~= self.kept_ids().union(keys.to_set().to_iset()));
        }
    }

    /// Number of items to send.
    pub fn len(&self) -> (out: usize)
        ensures out == self.added_ids().len(),
    { self.added.len() }

    pub fn is_empty(&self) -> (out: bool)
        ensures out == (self.added_ids().len() == 0),
    { self.added.is_empty() }

    pub closed spec fn id_matches(&self, index: usize, id: Option<&ItemId>) -> bool {
        if index < self.added_ids().len() { id is Some && item_view(*id.unwrap()) == self.added_ids()[index as int] }
        else { id is None }
    }

    pub fn id(&self, index: usize) -> (out: Option<&ItemId>)
        ensures self.id_matches(index, out),
    {
        match self.added.get(index) { Some(cert) => Some(&cert.id), None => None }
    }

    pub closed spec fn retired_matches(&self, items: &[ItemId]) -> bool {
        items@.map(|_i: int, id: ItemId| item_view(id)) == self.retired_ids()
    }

    /// Cursor items no longer selected for this replay snapshot. A certificate
    /// retained as a bootstrap is not retired here. These are not deletion commands.
    pub fn retired(&self) -> (out: &[ItemId])
        ensures self.retired_matches(out),
    { &self.retired }

    /// Record that the destination durably accepted item `index`.
    pub fn acknowledge(&mut self, index: usize) -> (out: Result<(), Error>)
        ensures final(self).same_snapshot(old(self)),
            match out {
                Ok(()) => index < old(self).acknowledgement_flags().len()
                    && final(self).acknowledgement_flags() == old(self).acknowledgement_flags().update(index as int, true),
                Err(error) => error == Error::OutOfRange("export item")
                    && index >= old(self).acknowledgement_flags().len() && *final(self) == *old(self),
            },
    {
        if index >= self.acknowledged.len() { return Err(Error::OutOfRange("export item")); }
        self.acknowledged[index] = true;
        Ok(())
    }

    /// The cursor after the acknowledged items. Unacknowledged items will be
    /// planned again next time.
    #[verifier::spinoff_prover]
    pub fn cursor(&self) -> (out: ExportCursor)
        ensures out.items_view() == self.cursor_view(),
    {
        let mut items = self.kept.clone();
        let n = self.added.len().min(self.acknowledged.len());
        let mut i = 0usize;
        assert(ack_prefix(self.added_ids(), self.acknowledgement_flags(), 0) =~= ISet::<CursorItem>::empty());
        while i < n
            invariant i <= n, n <= self.added.len(), n <= self.acknowledged.len(),
                cursor_items(items@) == self.kept_ids().union(ack_prefix(self.added_ids(), self.acknowledgement_flags(), i as nat)),
            decreases n-i,
        {
            let ghost before = items@;
            proof {
                super::stdlib::itemid_order_model();
                extend_ack_prefix(self.added_ids(), self.acknowledgement_flags(), i as nat);
            }
            if self.acknowledged[i] {
                let id = copy_item_id(&self.added[i].id);
                items.insert(id);
                proof {
                    assert(item_view(id) == self.added_ids()[i as int]);
                    insert_view(before, id);
                    let prior = ack_prefix(self.added_ids(), self.acknowledgement_flags(), i as nat);
                    assert(self.kept_ids().union(prior.insert(item_view(id))) =~= self.kept_ids().union(prior).insert(item_view(id)));
                }
            }
            i += 1;
        }
        let cursor = ExportCursor { items };
        proof { cursor.view_facts(); }
        cursor
    }
}

} // verus!
