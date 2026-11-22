//! The actual post-hashing payload registration and local publication path.
use super::{
    api_error::Error, document::Document, draft::Draft, history_data::PayloadId,
    publication::Prepared,
};
use std::sync::Arc;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use {
    super::{commit_hash::CommitHash, document_stage::payload_index_valid, publication::Delivered},
    vstd::prelude::*,
};

verus! {
impl<C,O,Q> Document<C,O,Q> {
    pub(crate) open spec fn stored_for_publication(&self,before:&Self,prepared:&Prepared,bytes:Arc<[u8]>,id:PayloadId) -> bool {
        if before.storage.index@.contains_key(prepared.hash) {
            id == before.storage.index@[prepared.hash] && self.storage.index == before.storage.index && self.storage.payloads == before.storage.payloads
        } else {
            before.storage.payloads.len() <= u64::MAX && id == before.storage.payloads.len()
                && self.storage.payloads@ == before.storage.payloads@.push(bytes) && self.storage.index@ == before.storage.index@.insert(prepared.hash,id)
        }
    }
    pub(crate) open spec fn publication_outcome(&self,before:&Self,prepared:&Prepared,bytes:Arc<[u8]>,out:Result<Draft,Error>) -> bool {
        self.codec == before.codec && self.storage.staged == before.storage.staged
            && if !before.storage.index@.contains_key(prepared.hash) && before.storage.payloads.len() > u64::MAX {
                *self == *before && out == Err(Error::Exhausted("payload IDs"))
            } else {
                exists|id:PayloadId| self.stored_for_publication(before,prepared,bytes,id)
                    && self.ledger.commit_outcome(&before.ledger,prepared,id,out)
            }
    }
    pub(crate) open spec fn local_edit_frame(&self, before: &Self, parent_slots: nat) -> bool {
        &&& self.ledger.history.draft_append_frame(&before.ledger.history, parent_slots)
        &&& self.ledger.queue == before.ledger.queue && self.storage.staged == before.storage.staged
        &&& self.ledger.options == before.ledger.options && self.ledger.author == before.ledger.author
        &&& self.ledger.permissions == before.ledger.permissions && self.ledger.policy_epoch == before.ledger.policy_epoch
        &&& self.codec == before.codec
        &&& before.payloads_view().is_prefix_of(self.payloads_view())
        &&& forall|h: CommitHash| #![trigger before.storage.index@.contains_key(h)] before.storage.index@.contains_key(h) ==>
            self.storage.index@.contains_key(h) && self.storage.index@[h] == before.storage.index@[h]
        &&& (payload_index_valid(before.storage.index@, before.payloads_view()) ==>
            payload_index_valid(self.storage.index@, self.payloads_view()))
    }

    pub(crate) proof fn local_edit_reflexive(&self, parent_slots: nat)
        ensures self.local_edit_frame(self, parent_slots),
    { self.ledger.history.draft_append_reflexive(parent_slots); }

    /// Recover the work and storage frame from the actual byte commit used
    /// by Materialization. The slot bound counts the exact ordered parents.
    #[verifier::spinoff_prover]
    pub(crate) proof fn local_edit_facts(&self, before: &Self, bytes: Arc<[u8]>, parents: Vec<CommitHash>,
        out: Result<Draft, Error>, parent_slots: nat)
        requires self.byte_commit_outcome(before, bytes, Some(parents), out), parents.len() <= parent_slots,
        ensures self.local_edit_frame(before, parent_slots),
    {
        self.representation(); before.representation();
        if *self == *before {
            self.local_edit_reflexive(parent_slots);
        } else {
            let prepared = choose|p: Prepared| p.author == before.ledger.author_view()
                && before.ledger.selected_parents(Some(parents), p.parents@)
                && p.hash == super::commit_builder::identity(p.author,p.parents@,(*bytes)@)
                && (forall|i:int| 0 <= i < p.parents.len() ==> before.ledger.history_view().known(p.parents[i]))
                && self.publication_outcome(before, &p, bytes, out);
            let id = choose|id: PayloadId| self.stored_for_publication(before, &prepared, bytes, id)
                && self.ledger.commit_outcome(&before.ledger, &prepared, id, out);
            self.ledger.commit_facts(&before.ledger, &prepared, id, out);
            let old_history = &before.ledger.history;
            let history = &self.ledger.history;
            if prepared.author == before.ledger.author {
                let published = choose|r: Result<Delivered, Error>| history.publish_outcome(old_history, &prepared, id, r)
                    && match r { Err(e) => out == Err(e), Ok(_) => out matches Ok(d)
                        && d.hash == prepared.hash && d.author == prepared.author && d.parents@ == prepared.parents@ };
                history.publish_facts(old_history, &prepared, id, published);
            } else { history.draft_append_reflexive(parent_slots); }
            assert(prepared.parents@ == parents@);
            let old_index = before.storage.index@;
            let index = self.storage.index@;
            let old_bytes = before.payloads_view();
            let payloads = self.payloads_view();
            if !old_index.contains_key(prepared.hash) {
                assert(old_bytes.is_prefix_of(payloads));
                assert forall|h: CommitHash| #![trigger index[h]] index.contains_key(h) implies
                    !payload_index_valid(old_index, old_bytes) || index[h] < payloads.len() by {
                    if h != prepared.hash { assert(old_index.contains_key(h) && old_index[h] == index[h]); }
                }
            }
        }
    }

    /// Register bytes before publishing, preserving the first slot for each hash.
    /// A later Ledger error retains that registration, as in the public commit path.
    pub(crate) fn publish_prepared(&mut self,prepared:Prepared,bytes:Arc<[u8]>) -> (out:Result<Draft,Error>)
        ensures final(self).publication_outcome(old(self),&prepared,bytes,out),
    {
        let ghost before = *self;
        proof { super::stdlib::commit_key_model(); }
        let id = match self.storage.index.get(&prepared.hash) {
            Some(id) => *id,
            None => {
                if self.storage.payloads.len() as u128 > u64::MAX as u128 { return Err(Error::Exhausted("payload IDs")); }
                let id = self.storage.payloads.len() as PayloadId;
                self.storage.payloads.push(bytes);
                self.storage.index.insert(prepared.hash,id);
                id
            },
        };
        let result = self.ledger.commit(prepared,id);
        assert(self.stored_for_publication(&before,&prepared,bytes,id));
        result
    }
}
} // verus!

#[cfg(test)]
mod tests {
    use super::super::{
        author::Author, commit_hash::CommitHash, history::History, ledger::Ledger,
        write_permissions::WritePermissions,
    };
    use super::*;

    fn document() -> Document<(), (), ()> {
        Document {
            ledger: Ledger {
                history: History::new(),
                author: Author([7; 32]),
                options: (),
                permissions: WritePermissions::default(),
                policy_epoch: 0,
                queue: (),
            },
            codec: (),
            storage: crate::verified::document_stage::DocumentStorage::new(),
        }
    }
    fn prepared(id: u8, parents: Vec<CommitHash>) -> Prepared {
        Prepared {
            hash: CommitHash([id; 32]),
            author: Author([7; 32]),
            parents,
        }
    }

    #[test]
    fn publication_keeps_first_bytes_and_slot() {
        let mut document = document();
        let first: Arc<[u8]> = Arc::from(&b"first"[..]);
        document
            .publish_prepared(prepared(1, vec![]), first.clone())
            .unwrap();
        let draft = document
            .publish_prepared(
                prepared(1, vec![CommitHash([99; 32])]),
                Arc::from(&b"second"[..]),
            )
            .unwrap();
        assert_eq!(draft.parents, vec![CommitHash([99; 32])]);
        assert_eq!(document.storage.payloads.len(), 1);
        assert!(Arc::ptr_eq(&document.storage.payloads[0], &first));
        assert_eq!(document.storage.index[&CommitHash([1; 32])], 0);
        assert_eq!(document.ledger.history.epoch(), 1);
    }

    #[test]
    fn failed_publication_retains_registered_bytes_for_retry() {
        let mut document = document();
        let first: Arc<[u8]> = Arc::from(&b"child"[..]);
        let before = format!("{:?}", document.ledger.history);
        let parents = vec![CommitHash([1; 32])];
        assert!(matches!(
            document.publish_prepared(prepared(2, parents.clone()), first.clone()),
            Err(Error::MissingParent(_))
        ));
        assert_eq!(format!("{:?}", document.ledger.history), before);
        assert_eq!(document.storage.index[&CommitHash([2; 32])], 0);
        assert!(Arc::ptr_eq(&document.storage.payloads[0], &first));
        document
            .publish_prepared(prepared(1, vec![]), Arc::from(&b"root"[..]))
            .unwrap();
        document
            .publish_prepared(prepared(2, parents), Arc::from(&b"replacement"[..]))
            .unwrap();
        assert_eq!(document.storage.payloads.len(), 2);
        assert!(Arc::ptr_eq(&document.storage.payloads[0], &first));
        assert_eq!(
            document
                .ledger
                .history
                .publish_commit(prepared(2, vec![]), 99)
                .unwrap()
                .payload,
            0
        );
    }
}
