use crate::{
    Author, Bytes, Codec, CommitHash, Draft, Error, ExportCursor, ExportPlan, ExportedItem, Heads,
    Ledger, Limits, Received, Signature, Signed, Signer, WritePermissions,
};

use crate::ledger::public_export_error;
pub use crate::verified::document::Document;
use crate::verified::document_export::DocumentExportError;
use crate::verified::document_receive::MemoryDecoder;
impl<C: Codec> Document<C> {
    pub fn new(codec: C, author: Author) -> Self {
        let format = codec.format().clone();
        Self::empty_with_format(codec, format, author)
    }
    pub fn with_permissions(mut self, permissions: WritePermissions) -> Self {
        self.ledger.set_permissions(permissions);
        self
    }
    pub fn with_limits(mut self, limits: Limits) -> Self {
        self.ledger = self.ledger.with_limits(limits);
        self
    }
    pub fn with_max_parked(mut self, max: usize) -> Self {
        self.ledger = self.ledger.with_max_parked(max);
        self
    }
    /// Primarily for policy and queries. Raw commits/admissions bypass the
    /// payload table: use document methods for operations involving bytes.
    pub fn ledger_mut(&mut self) -> &mut Ledger {
        &mut self.ledger
    }
    pub fn codec(&self) -> &C {
        &self.codec
    }
    pub fn author(&self) -> Author {
        self.ledger.author()
    }
    pub fn heads(&self, which: Heads) -> Vec<CommitHash> {
        self.ledger.heads(which)
    }
    pub fn permissions(&self) -> &WritePermissions {
        self.ledger.permissions()
    }
    pub fn set_permissions(&mut self, permissions: WritePermissions) {
        self.ledger.set_permissions(permissions);
    }
    pub fn drafts(&self) -> impl Iterator<Item = Draft> + '_ {
        self.ledger.drafts()
    }
    pub fn has_drafts(&self) -> bool {
        self.ledger.has_drafts()
    }
    pub fn payload(&self, hash: &CommitHash) -> Result<Bytes, Error> {
        let id = self
            .ledger
            .payload_id(hash)
            .ok_or(Error::UnknownCommit(*hash))?;
        self.payload_by_id(id)
    }
    pub fn sign_drafts(&mut self, signer: &impl Signer) -> Result<Signed, Error> {
        self.sign_drafts_checked(signer)
    }
    pub fn attach_signature(
        &mut self,
        draft: &Draft,
        signature: Signature,
    ) -> Result<Signed, Error> {
        self.attach_signature_checked(draft, signature)
    }
    /// Verify, admit or park one item. Staging is shared for identical duplicate
    /// parked copies; admission, failure and eviction release their staging references.
    pub fn receive(&mut self, item: &[u8]) -> Result<Received, Error> {
        self.receive_checked(item)
    }
    /// Encode from an owned plan with only a short borrow of the document.
    /// The caller can then await storage/network I/O and keep editing before
    /// acknowledging the plan; no document borrow has to cross that await.
    pub fn export_item(
        &self,
        plan: &ExportPlan,
        index: usize,
    ) -> Result<(ExportedItem, Vec<u8>), Error> {
        match self.export_item_checked(plan, index) {
            Ok((export, bytes)) => Ok((export.item, bytes)),
            Err(DocumentExportError::Envelope(error)) => Err(public_export_error(error)),
            Err(DocumentExportError::Payload(error)) => Err(error),
            Err(DocumentExportError::Codec(error)) => Err(Error::Codec(error.to_string())),
        }
    }

    /// Plan an incrementally replayable export. See [`crate::History::export`].
    pub fn export(&self, cursor: &ExportCursor) -> Export<'_, C> {
        Export {
            document: self,
            plan: self.ledger.export(cursor),
        }
    }
}
impl<C: Codec> MemoryDecoder for C {
    fn decode(&self, meta: &crate::BundleMeta, input: &[u8]) -> Result<Vec<Bytes>, Error> {
        Codec::decode(self, meta, input).map_err(|error| Error::Codec(error.to_string()))
    }
}

/// A captured in-memory export, acknowledged only after the destination has it.
pub struct Export<'a, C: Codec> {
    document: &'a Document<C>,
    plan: ExportPlan,
}
impl<C: Codec> Export<'_, C> {
    pub fn len(&self) -> usize {
        self.plan.len()
    }
    pub fn is_empty(&self) -> bool {
        self.plan.is_empty()
    }
    pub fn item(&self, index: usize) -> Result<(ExportedItem, Vec<u8>), Error> {
        self.document.export_item(&self.plan, index)
    }
    pub fn acknowledge(&mut self, index: usize) -> Result<(), Error> {
        self.plan.acknowledge(index)
    }
    pub fn cursor(&self) -> ExportCursor {
        self.plan.cursor()
    }
    pub fn plan(&self) -> &ExportPlan {
        &self.plan
    }
    /// Release the document borrow while keeping a captured, acknowledgeable plan.
    pub fn into_plan(self) -> ExportPlan {
        self.plan
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meta::Evidence;
    use crate::{Concatenated, FormatId, FragmentRange, ItemId, MemberShape, ParentRef};
    use ed25519_dalek::SigningKey;
    use std::collections::BTreeSet;
    use std::sync::Arc;

    #[test]
    fn codec_bytes_must_authenticate_before_staging() {
        struct WrongBytes(FormatId);
        impl Codec for WrongBytes {
            type Error = &'static str;
            fn format(&self) -> &FormatId {
                &self.0
            }
            fn encode(&self, _: &crate::BundleMeta, _: &[Bytes]) -> Result<Vec<u8>, Self::Error> {
                Err("decode-only test codec")
            }
            fn decode(&self, _: &crate::BundleMeta, _: &[u8]) -> Result<Vec<Bytes>, Self::Error> {
                // The correct member count, but not the bytes that were signed.
                Ok(vec![Bytes::from(&b"wrong canonical bytes"[..])])
            }
        }
        let key = SigningKey::from_bytes(&[1; 32]);
        let format = FormatId::new("test/codec-authentication").unwrap();
        let author = Author::from(&key);
        let mut sender = Document::new(Concatenated::new(format.clone()), author);
        sender.commit(&b"original bytes"[..], None).unwrap();
        sender.sign_drafts(&key).unwrap();
        let item = sender.export(&ExportCursor::new()).item(0).unwrap().1;

        let mut receiver = Document::new(WrongBytes(format), author);
        let epoch = receiver.history().epoch();
        assert!(receiver.receive(&item).is_err());
        assert_eq!(receiver.history().epoch(), epoch);
        assert!(receiver.history().is_empty());
        assert!(receiver.storage.staged.is_empty());
        assert!(receiver.storage.payloads.is_empty());
    }

    #[test]
    fn failed_parked_placement_does_not_hide_successful_receipts_or_leak_staging() {
        let key = SigningKey::from_bytes(&[1; 32]);
        let format = FormatId::new("test/concatenated-v1").unwrap();
        let mut sender = Document::new(Concatenated::new(format.clone()), Author::from(&key));
        let base = sender.commit(&b"base"[..], None).unwrap();
        sender.sign_drafts(&key).unwrap();
        let base_item = sender.export(&ExportCursor::new()).item(0).unwrap().1;
        // Byte-authenticated but incorrectly placed fragment: it omits its
        // external parent's history without declaring a boundary.
        let (hash, payload) = (0u64..)
            .find_map(|nonce| {
                let bytes = nonce.to_le_bytes().to_vec();
                let mut builder = sender
                    .history()
                    .begin_commit(Author::from(&key), vec![base.hash])
                    .unwrap();
                builder.update(&bytes);
                let hash = builder.finish().hash;
                (crate::meta::depth(&hash) == 1).then_some((hash, Bytes::from(bytes)))
            })
            .unwrap();
        let id = ItemId::Fragment(FragmentRange {
            head: hash,
            boundary: BTreeSet::new(),
        });
        let meta = crate::BundleMeta {
            id: id.clone(),
            members: vec![MemberShape {
                author: Author::from(&key),
                parents: vec![ParentRef::External(base.hash)],
            }],
            evidence: vec![Evidence {
                author: Author::from(&key),
                member: 0,
                signature: Signature::from(ed25519_dalek::Signer::sign(&key, hash.as_bytes())),
            }],
        };
        let mut bad = crate::wire::encode_header(&meta, &format);
        bad.extend(sender.codec().encode(&meta, &[payload]).unwrap());
        let mut receiver = Document::new(Concatenated::new(format), Author::from(&key));
        assert_eq!(
            receiver.receive(&bad).unwrap(),
            Received::Waiting(base.hash)
        );
        assert_eq!(receiver.storage.staged.len(), 1);
        let Received::Admitted {
            items,
            delivered,
            failed,
        } = receiver.receive(&base_item).unwrap()
        else {
            panic!()
        };
        assert_eq!(items.len(), 1);
        assert_eq!(delivered, [base.hash]);
        assert_eq!(failed, [(id, Error::InvalidPlacement)]);
        assert!(receiver.storage.staged.is_empty());
        assert_eq!(receiver.storage.payloads.len(), 1);
        assert!(!receiver.ledger().contains(&hash));
    }

    #[test]
    fn an_evictable_duplicate_uses_one_staging_entry_and_one_stored_payload() {
        let key = SigningKey::from_bytes(&[1; 32]);
        let format = FormatId::new("test/duplicate-v1").unwrap();
        let mut sender = Document::new(Concatenated::new(format.clone()), Author::from(&key));
        let mut items = Vec::new();
        let mut cursor = ExportCursor::new();
        for payload in [b"base".as_slice(), b"child".as_slice()] {
            sender.commit(payload, None).unwrap();
            sender.sign_drafts(&key).unwrap();
            let mut export = sender.export(&cursor);
            assert_eq!(export.len(), 1);
            items.push(export.item(0).unwrap().1);
            export.acknowledge(0).unwrap();
            cursor = export.cursor();
        }
        let mut receiver =
            Document::new(Concatenated::new(format), Author::from(&key)).with_max_parked(1);
        for _ in 0..10 {
            receiver.receive(&items[1]).unwrap();
        }
        assert_eq!(receiver.storage.staged.len(), 1);
        assert_eq!(
            receiver.storage.staged.values().next().unwrap().references,
            1
        );
        assert!(receiver.storage.payloads.is_empty());
        receiver.receive(&items[0]).unwrap();
        assert!(receiver.storage.staged.is_empty());
        assert_eq!(receiver.storage.payloads.len(), 2);
        let weak: Vec<_> = receiver
            .storage
            .payloads
            .iter()
            .map(Arc::downgrade)
            .collect();
        drop(receiver);
        assert!(weak.iter().all(|w| w.upgrade().is_none()));
    }

    #[test]
    fn signing_releases_all_copies_sharing_a_parked_stage() {
        let key = SigningKey::from_bytes(&[1; 32]);
        let author = Author::from(&key);
        let format = FormatId::new("test/signing-shared-stage").unwrap();
        let mut sender = Document::new(Concatenated::new(format.clone()), author);
        let base = sender.commit(&b"base"[..], None).unwrap();
        sender.sign_drafts(&key).unwrap();
        let cursor = {
            let mut export = sender.export(&ExportCursor::new());
            export.acknowledge(0).unwrap();
            export.cursor()
        };
        let child = sender.commit(&b"child"[..], None).unwrap();
        sender.sign_drafts(&key).unwrap();
        let item = sender.export(&cursor).item(0).unwrap().1;

        for bulk in [false, true] {
            let mut receiver = Document::new(Concatenated::new(format.clone()), author);
            let draft = receiver.commit(&b"base"[..], None).unwrap();
            assert_eq!(draft.hash, base.hash);
            let base_handle = receiver.ledger().payload_id(&base.hash).unwrap();
            for _ in 0..2 {
                assert_eq!(
                    receiver.receive(&item).unwrap(),
                    Received::Waiting(base.hash)
                );
            }
            assert_eq!(receiver.ledger().parked(), 2);
            assert_eq!(receiver.storage.staged.len(), 1);
            assert_eq!(
                receiver.storage.staged.values().next().unwrap().references,
                2
            );
            assert_eq!(receiver.storage.payloads.len(), 1);

            let signed = if bulk {
                receiver.sign_drafts(&key).unwrap()
            } else {
                let signature = ed25519_dalek::Signer::sign(&key, draft.signing_bytes());
                receiver
                    .attach_signature(&draft, Signature::from(signature))
                    .unwrap()
            };
            assert_eq!(signed.admitted, [base.hash]);
            assert_eq!(signed.released.len(), 2);
            assert!(signed.failed.is_empty());
            assert_eq!(receiver.ledger().parked(), 0);
            assert!(receiver.storage.staged.is_empty());
            assert_eq!(receiver.ledger().payload_id(&base.hash), Some(base_handle));
            assert_eq!(receiver.storage.payloads.len(), 2);
            assert_eq!(receiver.payload(&child.hash).unwrap().as_ref(), b"child");
        }
    }

    fn commit_at_depth(
        doc: &mut Document<Concatenated>,
        parents: Vec<CommitHash>,
        prefix: &[u8],
        target_depth: usize,
    ) -> (CommitHash, Bytes) {
        for nonce in 0u64.. {
            let mut bytes = prefix.to_vec();
            bytes.extend_from_slice(&nonce.to_le_bytes());
            let mut builder = doc
                .history()
                .begin_commit(doc.author(), parents.clone())
                .unwrap();
            builder.update(&bytes);
            let prepared = builder.finish();
            if crate::meta::depth(&prepared.hash) == target_depth {
                let draft = doc.commit(bytes.clone(), Some(parents)).unwrap();
                assert_eq!(draft.hash, prepared.hash);
                return (draft.hash, Bytes::from(bytes));
            }
        }
        unreachable!()
    }

    #[test]
    fn misplaced_parked_fragments_sharing_an_item_id_cannot_corrupt_or_evict_valid_payloads() {
        let key = SigningKey::from_bytes(&[7; 32]);
        let author = Author::from(&key);
        let format = FormatId::new("test/same-id-staging-v1").unwrap();
        let mut sender = Document::new(Concatenated::new(format.clone()), author);

        let (m_left, left_bytes) = commit_at_depth(&mut sender, vec![], b"LEFT:", 0);
        let (b0, b0_bytes) = commit_at_depth(&mut sender, vec![m_left], b"B0:", 1);
        let (m_right, right_bytes) = commit_at_depth(&mut sender, vec![b0], b"RIGHT:", 0);
        let (head, head_bytes) = commit_at_depth(&mut sender, vec![m_left, m_right], b"HEAD:", 1);
        sender.sign_drafts(&key).unwrap();

        let export = sender.export(&ExportCursor::new());
        assert_eq!(export.len(), 2);
        let (base_info, base_item) = export.item(0).unwrap();
        let (real_info, real_item) = export.item(1).unwrap();
        assert_eq!(
            base_info.id,
            ItemId::Fragment(FragmentRange {
                head: b0,
                boundary: BTreeSet::new(),
            })
        );
        let id = ItemId::Fragment(FragmentRange {
            head,
            boundary: BTreeSet::from([b0]),
        });
        assert_eq!(real_info.id, id);

        let head_sig = Signature::from(ed25519_dalek::Signer::sign(&key, head.as_bytes()));

        // Byte-verified 2-member item with the exact same ItemId, substituting
        // M_left (an ancestor of B0) for M_right while B0 is not yet admitted.
        let fake_two_meta = crate::BundleMeta {
            id: id.clone(),
            members: vec![
                MemberShape {
                    author,
                    parents: vec![],
                },
                MemberShape {
                    author,
                    parents: vec![ParentRef::Member(0), ParentRef::External(m_right)],
                },
            ],
            evidence: vec![Evidence {
                author,
                member: 1,
                signature: head_sig,
            }],
        };
        let mut fake_two = crate::wire::encode_header(&fake_two_meta, &format);
        fake_two.extend(
            sender
                .codec()
                .encode(&fake_two_meta, &[left_bytes.clone(), head_bytes.clone()])
                .unwrap(),
        );

        // Byte-verified 1-member item with the exact same ItemId.
        let fake_one_meta = crate::BundleMeta {
            id: id.clone(),
            members: vec![MemberShape {
                author,
                parents: vec![ParentRef::External(m_left), ParentRef::External(m_right)],
            }],
            evidence: vec![Evidence {
                author,
                member: 0,
                signature: head_sig,
            }],
        };
        let mut fake_one = crate::wire::encode_header(&fake_one_meta, &format);
        fake_one.extend(
            sender
                .codec()
                .encode(&fake_one_meta, std::slice::from_ref(&head_bytes))
                .unwrap(),
        );

        // Case 1 & 2: both fake items and the real fragment parked together.
        let mut receiver = Document::new(Concatenated::new(format.clone()), author);
        assert!(matches!(
            receiver.receive(&fake_two).unwrap(),
            Received::Waiting(_)
        ));
        assert!(matches!(
            receiver.receive(&fake_one).unwrap(),
            Received::Waiting(_)
        ));
        assert!(matches!(
            receiver.receive(&real_item).unwrap(),
            Received::Waiting(_)
        ));
        assert_eq!(receiver.storage.staged.len(), 3);

        let Received::Admitted { failed, .. } = receiver.receive(&base_item).unwrap() else {
            panic!("expected admission");
        };
        assert_eq!(
            failed,
            vec![
                (id.clone(), Error::InvalidPlacement),
                (id.clone(), Error::InvalidPlacement),
            ]
        );
        assert!(receiver.storage.staged.is_empty());
        assert_eq!(receiver.payload(&m_left).unwrap(), left_bytes);
        assert_eq!(receiver.payload(&b0).unwrap(), b0_bytes);
        assert_eq!(receiver.payload(&m_right).unwrap(), right_bytes);
        assert_eq!(receiver.payload(&head).unwrap(), head_bytes);

        // Case 3: max_parked(1) evicts the misplaced item while keeping the real one's payloads.
        let mut bounded = Document::new(Concatenated::new(format), author).with_max_parked(1);
        assert!(matches!(
            bounded.receive(&fake_two).unwrap(),
            Received::Waiting(_)
        ));
        assert!(matches!(
            bounded.receive(&real_item).unwrap(),
            Received::Evicted { evicted, .. } if evicted == id
        ));
        assert_eq!(bounded.storage.staged.len(), 1);
        let Received::Admitted { failed, .. } = bounded.receive(&base_item).unwrap() else {
            panic!("expected admission");
        };
        assert!(failed.is_empty());
        assert!(bounded.storage.staged.is_empty());
        assert_eq!(bounded.payload(&m_right).unwrap(), right_bytes);
        assert_eq!(bounded.payload(&head).unwrap(), head_bytes);
    }
}
