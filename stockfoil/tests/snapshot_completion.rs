//! Finite snapshot completion is stronger than certificate coverage.
mod support;
use ed25519_dalek::SigningKey;
use std::collections::{BTreeMap, BTreeSet};
use stockfoil::{
    Author, Bytes, Codec, CommitHash, Concatenated, Document, ExportCursor, FormatId,
    FragmentRange, History, ItemId, ParentRef, Received,
};
use support::{author, commit_hash, key, sign};

fn deliver_at_depth(
    history: &mut History,
    payloads: &mut Vec<Bytes>,
    author: Author,
    parents: Vec<CommitHash>,
    label: &[u8],
    depth: usize,
) -> CommitHash {
    let payload = (0u64..)
        .find_map(|nonce| {
            let mut payload = label.to_vec();
            payload.extend(nonce.to_le_bytes());
            let hash = commit_hash(&parents, &author, &payload);
            (hash.as_bytes().iter().take_while(|&&b| b == 0).count() == depth).then_some(payload)
        })
        .unwrap();
    let mut builder = history.begin_commit(author, parents).unwrap();
    builder.update(&payload);
    let prepared = builder.finish();
    let hash = prepared.hash;
    let handle = payloads.len() as u64;
    payloads.push(Bytes::from(payload));
    assert!(
        history
            .publish_commit(prepared, handle)
            .unwrap()
            .newly_delivered
    );
    hash
}

// The tail is shared by two bootstrap regressions: one root and one with
// a retained boundary. It compacts away the certificate for `low`.
fn compact_cyclic_tail(
    source: &mut History,
    payloads: &mut Vec<Bytes>,
    alice: &SigningKey,
    bob: &SigningKey,
    low: CommitHash,
) -> [CommitHash; 4] {
    let aa = author(alice);
    let ba = author(bob);
    let p = deliver_at_depth(source, payloads, ba, vec![], b"bob's root", 0);
    let bob_head = deliver_at_depth(source, payloads, ba, vec![p, low], b"bob's head", 1);
    source.sign(ba, bob_head, sign(bob, &bob_head)).unwrap();
    assert!(source.is_admitted(&p));

    // The high stop cannot cover Bob's root in its own fragment (the only
    // Bob signature is at a different head). It falls back to standalone.
    let high = deliver_at_depth(source, payloads, aa, vec![p], b"high stop", 2);
    assert_eq!(
        source.sign(aa, high, sign(alice, &high)).unwrap(),
        [ItemId::Commit(high)]
    );

    // Alice's new fragment covers the low stop and retires its old certificate.
    let alice_head = deliver_at_depth(source, payloads, aa, vec![high, low], b"alice's head", 2);
    source
        .sign(aa, alice_head, sign(alice, &alice_head))
        .unwrap();
    [p, bob_head, high, alice_head]
}

#[test]
fn ordinary_export_supplies_bootstrap_missing_from_the_compact_inventory() {
    let alice = key(1);
    let bob = key(2);
    let aa = author(&alice);
    let mut source = History::new();
    let mut payloads = Vec::new();

    // The low stop has its own certificate initially, making Bob's fragment
    // ready. Bob signs only the head, so p retains no standalone signature.
    let low = deliver_at_depth(&mut source, &mut payloads, aa, vec![], b"low stop", 1);
    source.sign(aa, low, sign(&alice, &low)).unwrap();
    let [p, bob_head, high, alice_head] =
        compact_cyclic_tail(&mut source, &mut payloads, &alice, &bob, low);
    // Capture only after compaction: no caller kept the old plan alive.
    // The ordinary export retains the original certificate and orders it first.
    let replay = source.export(&ExportCursor::new());
    assert_eq!(replay.len(), 4);
    assert!(
        matches!(replay.id(0), Some(ItemId::Fragment(r)) if r.head == low && r.boundary.is_empty())
    );
    assert!(matches!(replay.id(1), Some(ItemId::Fragment(r)) if r.head == bob_head));
    assert_eq!(replay.id(2), Some(&ItemId::Commit(high)));
    assert!(matches!(replay.id(3), Some(ItemId::Fragment(r)) if r.head == alice_head));

    let format = FormatId::new("test/cyclic-snapshot").unwrap();
    let codec = Concatenated::new(format.clone());
    let items: Vec<_> = (1..replay.len())
        .map(|i| {
            let exported = source.export_item(&replay, i).unwrap();
            let members: BTreeSet<_> = exported.members.iter().map(|(h, _)| *h).collect();
            let missing = match &exported.meta.id {
                ItemId::Commit(h) => {
                    assert_eq!(*h, high);
                    assert_eq!(members, BTreeSet::from([high]));
                    p
                }
                ItemId::Fragment(range) if range.head == bob_head => {
                    assert_eq!(range.boundary, BTreeSet::from([low]));
                    assert_eq!(members, BTreeSet::from([p, bob_head]));
                    low
                }
                ItemId::Fragment(range) => {
                    assert_eq!(range.head, alice_head);
                    assert_eq!(range.boundary, BTreeSet::from([high]));
                    assert_eq!(members, BTreeSet::from([low, alice_head]));
                    high
                }
            };
            let contents: Vec<_> = exported
                .members
                .iter()
                .map(|(_, id)| payloads[*id as usize].clone())
                .collect();
            let mut bytes = exported.encode_header(&format);
            bytes.extend(codec.encode(&exported.meta, &contents).unwrap());
            (bytes, missing)
        })
        .collect();

    let earlier = source.export_item(&replay, 0).unwrap();
    assert_eq!(earlier.members.len(), 1);
    assert_eq!(earlier.members[0].0, low);
    let mut bootstrap = earlier.encode_header(&format);
    bootstrap.extend(
        codec
            .encode(
                &earlier.meta,
                &[payloads[earlier.members[0].1 as usize].clone()],
            )
            .unwrap(),
    );

    // A receiver need not park anything or hold the complete export. Each
    // slot can be encoded, sent, and admitted before requesting the next.
    let mut incremental = Document::new(Concatenated::new(format.clone()), aa).with_max_parked(0);
    for i in 0..replay.len() {
        let item = source.export_item(&replay, i).unwrap();
        let contents: Vec<_> = item
            .members
            .iter()
            .map(|(_, id)| payloads[*id as usize].clone())
            .collect();
        let mut bytes = item.encode_header(&format);
        bytes.extend(codec.encode(&item.meta, &contents).unwrap());
        let Received::Admitted {
            items: receipts,
            failed,
            ..
        } = incremental.receive(&bytes).unwrap()
        else {
            panic!("replay slot {i} must be independently ready");
        };
        assert_eq!(receipts.len(), 1);
        assert!(failed.is_empty());
    }
    for hash in [p, low, high, bob_head, alice_head] {
        assert!(incremental.history().is_admitted(&hash));
    }

    // The in-memory facade can also encode a full replay from a receiver
    // that learned the same snapshot via the ordinary admission path.
    let replay_again = incremental.export(&ExportCursor::new());
    assert_eq!(replay_again.len(), 4);
    for i in 0..replay_again.len() {
        let (item, _) = replay_again.item(i).unwrap();
        assert_eq!(Some(&item.id), replay.id(i));
    }

    // A cursor which genuinely acknowledges the bootstrap leaves an ordered
    // delta. Its exact ItemId matters: a different boundary at the same head
    // does not suppress the bootstrap or count as kept.
    let wrong_id = ItemId::Fragment(FragmentRange {
        head: low,
        boundary: BTreeSet::from([high]),
    });
    let wrong = source.export(&ExportCursor::from_items([wrong_id.clone()]));
    assert_eq!(wrong.retired(), &[wrong_id]);
    assert_eq!(wrong.id(0), replay.id(0));

    let mut resumed = Document::new(Concatenated::new(format.clone()), aa).with_max_parked(0);
    assert!(matches!(
        resumed.receive(&bootstrap).unwrap(),
        Received::Admitted { .. }
    ));
    let mut acknowledged = source.export(&ExportCursor::new());
    acknowledged.acknowledge(0).unwrap();
    let cursor = ExportCursor::from_bytes(&acknowledged.cursor().to_bytes()).unwrap();
    let mut delta = source.export(&cursor);
    assert!(delta.retired().is_empty());
    assert_eq!(delta.len(), 3);
    for (i, (bytes, _)) in items.iter().enumerate() {
        assert_eq!(delta.id(i), replay.id(i + 1));
        assert!(matches!(
            resumed.receive(bytes).unwrap(),
            Received::Admitted { .. }
        ));
        delta.acknowledge(i).unwrap();
    }
    for hash in [p, low, high, bob_head, alice_head] {
        assert!(resumed.history().is_admitted(&hash));
    }
    let complete = source.export(&delta.cursor());
    assert!(complete.is_empty() && complete.retired().is_empty());

    // A transport that leaves out the bootstrap (the old compact selection)
    // can still hit the cycle, even though each of the three verifies and the
    // queue has room for all of them.
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let mut receiver = Document::new(Concatenated::new(format.clone()), aa).with_max_parked(3);
        for i in order {
            let (bytes, missing) = &items[i];
            assert_eq!(
                receiver.receive(bytes).unwrap(),
                Received::Waiting(*missing)
            );
        }
        assert!(receiver.history().is_empty());
        assert_eq!(receiver.ledger().parked(), 3);
        assert_eq!(
            receiver
                .ledger()
                .missing()
                .into_iter()
                .collect::<BTreeSet<_>>(),
            BTreeSet::from([p, low, high])
        );
        let Received::Admitted {
            items: receipts,
            failed,
            ..
        } = receiver.receive(&bootstrap).unwrap()
        else {
            panic!("the previous low-stop certificate has no dependencies")
        };
        assert_eq!(receipts.len(), 4);
        assert!(failed.is_empty());
        assert_eq!(receiver.ledger().parked(), 0);
        for hash in [p, low, high, bob_head, alice_head] {
            assert!(receiver.ledger().is_admitted(&hash));
        }
    }
}

#[test]
fn archived_bootstrap_round_trips_with_its_original_boundary_and_parent_slots() {
    let alice = key(1);
    let bob = key(2);
    let aa = author(&alice);
    let mut source = History::new();
    let mut payloads = Vec::new();

    // At depth 1 the bootstrap cuts at base. At depth 2 the replacement
    // also cuts there (base has depth 2), so it covers low but not base.
    let base = deliver_at_depth(&mut source, &mut payloads, aa, vec![], b"base stop", 2);
    source.sign(aa, base, sign(&alice, &base)).unwrap();
    let low = deliver_at_depth(
        &mut source,
        &mut payloads,
        aa,
        vec![base, base],
        b"low with duplicate parents",
        1,
    );
    let bootstrap = ItemId::Fragment(FragmentRange {
        head: low,
        boundary: BTreeSet::from([base]),
    });
    assert_eq!(
        source.sign(aa, low, sign(&alice, &low)).unwrap(),
        [bootstrap.clone()]
    );
    let [p, bob_head, high, alice_head] =
        compact_cyclic_tail(&mut source, &mut payloads, &alice, &bob, low);

    // Extend the history after compaction, then reconstruct the retired
    // fragment from a fresh public plan without keeping an older plan alive.
    let later = deliver_at_depth(
        &mut source,
        &mut payloads,
        aa,
        vec![alice_head],
        b"post-compaction append",
        0,
    );
    source.sign(aa, later, sign(&alice, &later)).unwrap();
    let replay = source.export(&ExportCursor::new());
    assert_eq!(replay.len(), 6);
    let at = (0..replay.len())
        .find(|&i| replay.id(i) == Some(&bootstrap))
        .unwrap();
    assert_eq!(at, 1);
    let old = source.export_item(&replay, at).unwrap();
    assert_eq!(
        old.members.iter().map(|&(h, _)| h).collect::<Vec<_>>(),
        [low]
    );
    assert_eq!(
        old.meta.members[0].parents,
        [ParentRef::External(base), ParentRef::External(base)]
    );

    let format = FormatId::new("test/archived-boundary").unwrap();
    let codec = Concatenated::new(format.clone());
    let mut receiver = Document::new(Concatenated::new(format.clone()), aa).with_max_parked(0);
    for i in 0..replay.len() {
        let item = source.export_item(&replay, i).unwrap();
        let contents: Vec<_> = item
            .members
            .iter()
            .map(|&(_, id)| payloads[id as usize].clone())
            .collect();
        let mut bytes = item.encode_header(&format);
        bytes.extend(codec.encode(&item.meta, &contents).unwrap());
        let Received::Admitted {
            items: receipts,
            failed,
            ..
        } = receiver.receive(&bytes).unwrap()
        else {
            panic!("replay slot {i} must admit immediately");
        };
        assert!(failed.is_empty());
        assert_eq!(receipts.len(), 1);
        assert_eq!(receipts[0].id, item.meta.id);
    }
    for h in [base, low, p, bob_head, high, alice_head, later] {
        let received = receiver.history().lookup(&h).unwrap();
        assert!(received.admitted);
        assert_eq!(received.author, source.lookup(&h).unwrap().author);
        assert_eq!(
            receiver.history().parents(&h).unwrap().collect::<Vec<_>>(),
            source.parents(&h).unwrap().collect::<Vec<_>>()
        );
    }
    assert_eq!(receiver.ledger().parked(), 0);

    #[cfg(feature = "sedimentree")]
    {
        use sedimentree_core::{blob::Blob, id::SedimentreeId, loose_commit::id::CommitId};
        use stockfoil::sedimentree::{self, Metadata};

        // Re-export through the in-memory Ledger envelope. The retained
        // bootstrap must use its old fragment boundary, and the high stop
        // must remain a standalone Commit despite its nonzero depth.
        let export = receiver.export(&ExportCursor::new());
        let convert = |id: &ItemId| {
            let index = (0..export.len())
                .find(|&i| export.plan().id(i) == Some(id))
                .unwrap();
            let (item, bytes) = export.item(index).unwrap();
            sedimentree::describe(SedimentreeId::new([7; 32]), &item, Blob::new(bytes).meta())
                .unwrap()
        };
        let Metadata::Fragment(fragment) = convert(&bootstrap) else {
            panic!("bootstrap remains a fragment")
        };
        assert_eq!(fragment.head(), CommitId::new(*low.as_bytes()));
        assert_eq!(
            fragment.boundary(),
            &BTreeSet::from([CommitId::new(*base.as_bytes())])
        );
        let Metadata::Commit(commit) = convert(&ItemId::Commit(high)) else {
            panic!("depth does not turn a standalone into a fragment")
        };
        assert_eq!(commit.head(), CommitId::new(*high.as_bytes()));
        assert_eq!(
            commit.parents(),
            &BTreeSet::from([CommitId::new(*p.as_bytes())])
        );
    }
}

#[test]
fn finishing_a_batch_reindexes_its_waiter_and_leaves_unrelated_work_parked() {
    let signer = key(1);
    let writer = author(&signer);
    let mut source = History::new();
    let mut payloads = Vec::new();
    let a = deliver_at_depth(
        &mut source,
        &mut payloads,
        writer,
        vec![],
        b"batch root a",
        0,
    );
    let b = deliver_at_depth(
        &mut source,
        &mut payloads,
        writer,
        vec![],
        b"batch root b",
        0,
    );
    let join = deliver_at_depth(
        &mut source,
        &mut payloads,
        writer,
        vec![a, b],
        b"batch join",
        0,
    );
    let outside_root =
        deliver_at_depth(&mut source, &mut payloads, writer, vec![], b"other root", 0);
    let outside = deliver_at_depth(
        &mut source,
        &mut payloads,
        writer,
        vec![outside_root],
        b"other child",
        0,
    );
    for hash in [a, b, join, outside_root, outside] {
        assert_eq!(
            source.sign(writer, hash, sign(&signer, &hash)).unwrap(),
            [ItemId::Commit(hash)]
        );
    }
    let format = FormatId::new("test/finite-batch-accounting").unwrap();
    let codec = Concatenated::new(format.clone());
    let plan = source.export(&ExportCursor::new());
    let mut files = BTreeMap::new();
    for i in 0..plan.len() {
        let item = source.export_item(&plan, i).unwrap();
        let ItemId::Commit(hash) = item.meta.id else {
            panic!("fixture uses standalone certificates")
        };
        let mut bytes = item.encode_header(&format);
        bytes.extend(
            codec
                .encode(&item.meta, &[payloads[item.members[0].1 as usize].clone()])
                .unwrap(),
        );
        files.insert(hash, bytes);
    }

    let mut receiver = Document::new(codec, writer).with_max_parked(4);
    assert_eq!(
        receiver.receive(&files[&outside]).unwrap(),
        Received::Waiting(outside_root)
    );
    let (first, second) = if a < b { (a, b) } else { (b, a) };
    assert_eq!(
        receiver.receive(&files[&join]).unwrap(),
        Received::Waiting(first)
    );

    // First publication reindexes the join, rather than losing it or
    // reporting a receipt for it. The unrelated age stays queued as well.
    let Received::Admitted { items, failed, .. } = receiver.receive(&files[&first]).unwrap() else {
        panic!("first root must admit");
    };
    assert!(failed.is_empty());
    assert_eq!(items.len(), 1);
    assert_eq!(items[0].id, ItemId::Commit(first));
    assert_eq!(receiver.ledger().parked(), 2);
    assert_eq!(
        receiver
            .ledger()
            .missing()
            .into_iter()
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([second, outside_root])
    );

    let Received::Admitted { items, failed, .. } = receiver.receive(&files[&second]).unwrap()
    else {
        panic!("second root must release the join");
    };
    assert!(failed.is_empty());
    assert_eq!(
        items
            .into_iter()
            .map(|receipt| receipt.id)
            .collect::<Vec<_>>(),
        [ItemId::Commit(second), ItemId::Commit(join)]
    );
    for hash in [a, b, join] {
        assert!(receiver.history().is_admitted(&hash));
    }
    assert_eq!(receiver.ledger().parked(), 1);
    assert_eq!(receiver.ledger().missing(), [outside_root]);
    assert!(!receiver.history().is_admitted(&outside));
}

#[test]
fn ordinary_export_omits_retired_certificates_when_compact_inventory_is_ready() {
    let signer = key(1);
    let a = author(&signer);
    let mut source = History::new();
    let mut payloads = Vec::new();
    assert!(source.export(&ExportCursor::new()).is_empty());

    let root = deliver_at_depth(&mut source, &mut payloads, a, vec![], b"root", 0);
    source.sign(a, root, sign(&signer, &root)).unwrap();
    let head = deliver_at_depth(&mut source, &mut payloads, a, vec![root], b"head", 1);
    source.sign(a, head, sign(&signer, &head)).unwrap();
    let replay = source.export(&ExportCursor::new());
    assert_eq!(replay.len(), 1);
    assert!(matches!(replay.id(0), Some(ItemId::Fragment(r)) if r.head == head));
    let item = source.export_item(&replay, 0).unwrap();
    assert_eq!(
        item.members.iter().map(|(h, _)| *h).collect::<Vec<_>>(),
        [root, head]
    );
}
