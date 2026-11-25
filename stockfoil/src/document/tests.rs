use super::*;
use crate::admission::signature_rows::Evidence;
use crate::{
    Author, Bytes, Codec, CommitHash, Document, Error, ExportCursor, Signature, Signer,
    WritePermission, WritePermissions,
};
use crate::{Concatenated, FormatId, FragmentRange, ItemId, MemberShape, ParentRef};
use ed25519_dalek::SigningKey;
use std::collections::BTreeSet;
use std::sync::Arc;

#[test]
fn codec_bytes_must_authenticate_before_staging() {
    struct WrongBytes(FormatId);
    struct WrongBlock;
    impl crate::BlockEncoder for WrongBlock {
        type Error = &'static str;
        fn encode_block(&mut self, _: &[Bytes]) -> Result<Vec<u8>, Self::Error> {
            Err("decode-only test codec")
        }
    }
    impl crate::BlockDecoder for WrongBlock {
        type Error = &'static str;
        fn decode_block(&mut self, _: &[u8]) -> Result<Vec<Bytes>, Self::Error> {
            // The correct member count, but not the bytes that were signed.
            Ok(vec![Bytes::from(&b"wrong canonical bytes"[..])])
        }
    }
    impl Codec for WrongBytes {
        type Error = &'static str;
        type Encoder = crate::BufferedEncoder<WrongBlock>;
        type Decoder = crate::BufferedDecoder<WrongBlock>;
        fn format(&self) -> &FormatId {
            &self.0
        }
        fn encoder(&self, meta: &crate::BundleMeta) -> Self::Encoder {
            crate::BufferedEncoder::new(WrongBlock, meta.len())
        }
        fn decoder(&self, _: &crate::BundleMeta) -> Self::Decoder {
            crate::BufferedDecoder::new(WrongBlock)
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
    bad.extend(crate::encode_body(sender.codec(), &meta, &[payload]).unwrap());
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
        crate::encode_body(
            sender.codec(),
            &fake_two_meta,
            &[left_bytes.clone(), head_bytes.clone()],
        )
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
        crate::encode_body(
            sender.codec(),
            &fake_one_meta,
            std::slice::from_ref(&head_bytes),
        )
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
