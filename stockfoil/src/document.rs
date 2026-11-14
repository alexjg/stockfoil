use crate::{
    Author, Bytes, Codec, CommitHash, DecodeStatus, Draft, Error, ExportCursor, ExportPlan,
    ExportedItem, Heads, History, ItemId, Ledger, Limits, Next, PayloadId, Received, Reply,
    Request, Signature, Signed, Signer, WritePermissions,
};
use std::collections::HashMap;

struct Staged {
    id: ItemId,
    hashes: Vec<CommitHash>,
    members: Vec<Bytes>,
    references: usize,
}

/// A ledger with canonical payloads in memory and a pure bundle codec.
///
/// Nothing does I/O or awaits: this is the small-document path. For storage
/// elsewhere use [`Ledger`] directly, assigning payload IDs as bytes stream
/// through caller-controlled buffers. Graph queries and advanced operations
/// remain available through [`ledger`](Self::ledger).
pub struct Document<C: Codec> {
    ledger: Ledger,
    codec: C,
    payloads: Vec<Bytes>,
    index: HashMap<CommitHash, PayloadId>,
    staged: HashMap<u64, Staged>,
}
impl<C: Codec> Document<C> {
    pub fn new(codec: C, author: Author) -> Self {
        Self {
            ledger: Ledger::new(codec.format().clone(), author),
            codec,
            payloads: Vec::new(),
            index: HashMap::new(),
            staged: HashMap::new(),
        }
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
    pub fn ledger(&self) -> &Ledger {
        &self.ledger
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
    pub fn history(&self) -> &History {
        self.ledger.history()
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
    pub fn commit(
        &mut self,
        canonical: impl Into<Bytes>,
        parents: Option<Vec<CommitHash>>,
    ) -> Result<Draft, Error> {
        let bytes = canonical.into();
        let mut builder = self.ledger.begin_commit(parents)?;
        builder.update(&bytes);
        let prepared = builder.finish();
        let id = *self.index.entry(prepared.hash).or_insert_with(|| {
            let id = self.payloads.len() as PayloadId;
            self.payloads.push(bytes);
            id
        });
        self.ledger.commit(prepared, id)
    }
    pub fn payload(&self, hash: &CommitHash) -> Result<Bytes, Error> {
        let id = self
            .ledger
            .payload_id(hash)
            .ok_or(Error::UnknownCommit(*hash))?;
        self.payload_by_id(id)
    }
    pub(crate) fn payload_by_id(&self, id: PayloadId) -> Result<Bytes, Error> {
        self.payloads
            .get(id as usize)
            .cloned()
            .ok_or_else(|| Error::Storage("unknown in-memory payload ID".into()))
    }
    pub fn sign_drafts(&mut self, signer: &impl Signer) -> Result<Signed, Error> {
        let mut stager = DocumentStager {
            payloads: &mut self.payloads,
            index: &mut self.index,
            staged: &mut self.staged,
        };
        self.ledger.sign_drafts_staged(signer, &mut stager)
    }
    pub fn attach_signature(
        &mut self,
        draft: &Draft,
        signature: Signature,
    ) -> Result<Signed, Error> {
        let mut stager = DocumentStager {
            payloads: &mut self.payloads,
            index: &mut self.index,
            staged: &mut self.staged,
        };
        self.ledger
            .attach_signature_staged(draft, signature, &mut stager)
    }
    /// Verify, admit or park one item. Staging is shared for identical duplicate
    /// parked copies; admission, failure and eviction release their staging references.
    pub fn receive(&mut self, item: &[u8]) -> Result<Received, Error> {
        let mut op = self.ledger.begin_memory_receive(item.len());
        let mut members: Option<Vec<Bytes>> = None;
        let (mut member, mut offset) = (0usize, 0usize);
        loop {
            match op.next() {
                Next::Continue => continue,
                Next::NeedHistory => break,
                Next::Failed(e) => return Err(e.clone()),
                Next::Request(..) | Next::AwaitReply => {}
                _ => return Err(Error::Protocol("unexpected in-memory verification state")),
            }
            let (ticket, request) = op
                .request()
                .ok_or(Error::Protocol("missing admission request"))?;
            match request {
                Request::Read { offset, max } => {
                    let start = usize::try_from(offset)
                        .unwrap_or(usize::MAX)
                        .min(item.len());
                    let end = start.saturating_add(max).min(item.len());
                    op.reply(
                        ticket,
                        Reply::Read {
                            bytes: &item[start..end],
                            eof: end == item.len(),
                        },
                    )
                    .map_err(crate::ledger::reply_error)?;
                }
                Request::Decode {
                    meta,
                    input,
                    capacity,
                    ..
                } => {
                    let input_len = input.len();
                    let first = members.is_none();
                    if first {
                        let decoded = self
                            .codec
                            .decode(meta, input)
                            .map_err(|e| Error::Codec(e.to_string()))?;
                        if decoded.len() != meta.len() {
                            return Err(Error::Codec("wrong number of decoded members".into()));
                        }
                        members = Some(decoded);
                    }
                    let decoded = members.as_ref().unwrap();
                    let consumed = if first { input_len } else { 0 };
                    let (output, status) = if member < decoded.len() {
                        let end = offset.saturating_add(capacity).min(decoded[member].len());
                        let output = &decoded[member][offset..end];
                        let status = if end == decoded[member].len() {
                            DecodeStatus::EndMember
                        } else {
                            DecodeStatus::Working
                        };
                        if status == DecodeStatus::EndMember {
                            member += 1;
                            offset = 0;
                        } else {
                            offset = end;
                        }
                        (output, status)
                    } else {
                        (&[][..], DecodeStatus::Finished)
                    };
                    op.reply(
                        ticket,
                        Reply::Decoded {
                            consumed,
                            output,
                            status,
                        },
                    )
                    .map_err(crate::ledger::reply_error)?;
                }
                Request::Bind { .. } => {
                    return Err(Error::Protocol("verification attempted to bind"));
                }
            }
        }
        let id = op.meta().unwrap().id.clone();
        let token = self.stage(id, op.members().unwrap(), members.unwrap_or_default())?;
        let mut stager = DocumentStager {
            payloads: &mut self.payloads,
            index: &mut self.index,
            staged: &mut self.staged,
        };
        self.ledger.admit_staged(op, Some(token), &mut stager)
    }
    fn stage(
        &mut self,
        id: ItemId,
        hashes: &[CommitHash],
        members: Vec<Bytes>,
    ) -> Result<u64, Error> {
        if let Some((&token, entry)) = self.staged.iter_mut().find(|(_, entry)| {
            entry.id == id && entry.hashes.as_slice() == hashes && entry.members == members
        }) {
            entry.references += 1;
            return Ok(token);
        }
        let token = crate::admission::next_ticket().ok_or(Error::Exhausted("request tickets"))?;
        self.staged.insert(
            token,
            Staged {
                id,
                hashes: hashes.to_vec(),
                members,
                references: 1,
            },
        );
        Ok(token)
    }
    /// Encode from an owned plan with only a short borrow of the document.
    /// The caller can then await storage/network I/O and keep editing before
    /// acknowledging the plan; no document borrow has to cross that await.
    pub fn export_item(
        &self,
        plan: &ExportPlan,
        index: usize,
    ) -> Result<(ExportedItem, Vec<u8>), Error> {
        let item = self.ledger.export_item(plan, index)?;
        let members = item
            .members
            .iter()
            .map(|(_, id)| self.payload_by_id(*id))
            .collect::<Result<Vec<_>, _>>()?;
        let mut bytes = item.header.clone();
        bytes.extend(
            self.codec
                .encode(&item.meta, &members)
                .map_err(|e| Error::Codec(e.to_string()))?,
        );
        Ok((item, bytes))
    }

    pub fn export(&self, cursor: &ExportCursor) -> Export<'_, C> {
        Export {
            document: self,
            plan: self.ledger.export(cursor),
        }
    }
}
struct DocumentStager<'a> {
    payloads: &'a mut Vec<Bytes>,
    index: &'a mut HashMap<CommitHash, PayloadId>,
    staged: &'a mut HashMap<u64, Staged>,
}
impl crate::ledger::StagedBind for DocumentStager<'_> {
    fn bind(
        &mut self,
        token: Option<u64>,
        _item: &ItemId,
        hashes: &[CommitHash],
    ) -> Vec<PayloadId> {
        let staged = self
            .staged
            .get(&token.expect("verified member staging"))
            .expect("verified member staging");
        debug_assert_eq!(staged.hashes.as_slice(), hashes);
        debug_assert_eq!(staged.members.len(), hashes.len());
        hashes
            .iter()
            .zip(&staged.members)
            .map(|(hash, bytes)| {
                *self.index.entry(*hash).or_insert_with(|| {
                    let id = self.payloads.len() as PayloadId;
                    self.payloads.push(bytes.clone());
                    id
                })
            })
            .collect()
    }
    fn release(&mut self, token: Option<u64>) {
        let Some(token) = token else {
            return;
        };
        if let Some(staged) = self.staged.get_mut(&token) {
            staged.references -= 1;
            if staged.references == 0 {
                self.staged.remove(&token);
            }
        }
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
    use crate::{Concatenated, FormatId, FragmentRange, MemberShape, ParentRef};
    use ed25519_dalek::SigningKey;
    use std::collections::BTreeSet;
    use std::sync::Arc;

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
        assert_eq!(receiver.staged.len(), 1);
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
        assert!(receiver.staged.is_empty());
        assert_eq!(receiver.payloads.len(), 1);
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
        assert_eq!(receiver.staged.len(), 1);
        assert_eq!(receiver.staged.values().next().unwrap().references, 1);
        assert!(receiver.payloads.is_empty());
        receiver.receive(&items[0]).unwrap();
        assert!(receiver.staged.is_empty());
        assert_eq!(receiver.payloads.len(), 2);
        let weak: Vec<_> = receiver.payloads.iter().map(Arc::downgrade).collect();
        drop(receiver);
        assert!(weak.iter().all(|w| w.upgrade().is_none()));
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
        assert_eq!(receiver.staged.len(), 3);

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
        assert!(receiver.staged.is_empty());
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
        assert_eq!(bounded.staged.len(), 1);
        let Received::Admitted { failed, .. } = bounded.receive(&base_item).unwrap() else {
            panic!("expected admission");
        };
        assert!(failed.is_empty());
        assert!(bounded.staged.is_empty());
        assert_eq!(bounded.payload(&m_right).unwrap(), right_bytes);
        assert_eq!(bounded.payload(&head).unwrap(), head_bytes);
    }
}
