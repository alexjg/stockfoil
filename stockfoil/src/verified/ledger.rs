//! The actual Ledger storage. Planning is parametric in untouched receive/queue fields.
use super::{
    author::Author, checkpoint::Follow, history::History, view::ViewPoint,
    write_permissions::WritePermissions,
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// Everything about one document except its bytes.
///
/// The ledger owns history, write permissions, local drafts and a bounded queue
/// of verified items awaiting dependencies. Payloads are only caller-assigned
/// IDs. It never performs I/O, buffers a payload, or awaits a future.
///
/// Receive by servicing a [`begin_receive`](Self::begin_receive) admission's
/// read/decode requests, then [`admit`](Self::admit) it. Commit by feeding a
/// [`CommitBuilder`](crate::CommitBuilder) and your storage together, then [`commit`](Self::commit)
/// with the stored payload's ID. Export describes members and a wire header;
/// you encode from your storage with your own buffers and runtime.
///
/// For payloads in memory, use [`Document`](crate::Document) instead.
///
/// The default type parameters retain the real receive options and admission queue.
/// Planning is checked for arbitrary values of these untouched fields.
pub struct Ledger<
    #[cfg(not(verus_keep_ghost))] Options = crate::ReceiveOptions,
    #[cfg(verus_keep_ghost)] Options,
    #[cfg(not(verus_keep_ghost))] Queue = crate::Queue<crate::ItemId>,
    #[cfg(verus_keep_ghost)] Queue,
> {
    pub(crate) history: History,
    pub(crate) author: Author,
    pub(crate) options: Options,
    pub(crate) permissions: WritePermissions,
    pub(crate) policy_epoch: u64,
    pub(crate) queue: Queue,
}

impl<Options, Queue> Ledger<Options, Queue> {
    pub(crate) proof fn representation(&self)
        ensures self.history_view() == self.history, self.permissions_view() == self.permissions,
    {}
    pub closed spec fn history_view(&self) -> History { self.history }
    pub closed spec fn permissions_view(&self) -> WritePermissions { self.permissions }
    pub fn history(&self) -> (out: &History) ensures *out == self.history_view(), { &self.history }
    pub fn permissions(&self) -> (out: &WritePermissions) ensures *out == self.permissions_view(), { &self.permissions }
    pub closed spec fn policy_update_fits(&self, permissions: &WritePermissions) -> bool {
        self.permissions.same(permissions) || self.policy_epoch < u64::MAX
    }
    pub closed spec fn policy_update(&self, before: &Self, permissions: &WritePermissions) -> bool {
        if before.permissions.same(permissions) { *self == *before }
        else {
            self.permissions == *permissions && self.policy_epoch == before.policy_epoch + 1
                && self.history == before.history && self.options == before.options
                && self.author == before.author && self.queue == before.queue
        }
    }
    /// Local policy, not exported. Materializations observe it on their next plan.
    pub fn set_permissions(&mut self, permissions: WritePermissions)
        requires old(self).policy_update_fits(&permissions),
        ensures final(self).policy_update(old(self), &permissions),
    {
        if self.permissions != permissions {
            self.permissions = permissions;
            self.policy_epoch = self.policy_epoch.checked_add(1).expect("epoch space");
        }
    }

    pub fn view(&self, follow: &Follow) -> (out: ViewPoint)
        ensures self.history_view().follow_target(follow, &self.permissions_view(), &out),
            follow is Signed && self.history_view().admission_safe() ==>
                self.history_view().causal_from(out.heads_view()) == self.history_view().admitted_hashes(),
    { self.history.follow_view(follow, &self.permissions) }
}

} // verus!
