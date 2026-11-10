//! Known hashes must agree with the verified member before binding/publication.
mod support;
use std::sync::Arc;
use stockfoil::*;
use support::*;

const CONFLICT: Error = Error::InvalidItem("conflicting existing commit metadata");

fn depth_zero(parents: &[CommitHash], tag: &str) -> Vec<u8> {
    for n in 0u64.. {
        let bytes = format!("{tag}-{n}").into_bytes();
        if commit_hash(parents, &author(&key(1)), &bytes).as_bytes()[0] != 0 {
            return bytes;
        }
    }
    unreachable!()
}

fn wire_for(doc: &TestDocument, hash: CommitHash) -> Vec<u8> {
    let export = doc.export(&ExportCursor::new());
    (0..export.len())
        .find_map(|i| {
            let (item, bytes) = export.item(i).unwrap();
            (item.id.head() == hash).then_some(bytes)
        })
        .unwrap()
}

fn root_item() -> (CommitHash, Vec<u8>) {
    let signer = key(1);
    let mut sender = document_for(&signer);
    let hash = signed(&mut sender, &signer, vec![], &depth_zero(&[], "root"));
    (hash, wire_for(&sender, hash))
}

fn verify(history: &History, wire: &[u8]) -> Admission {
    let mut op = history.receive(ReceiveOptions::new(format()));
    let mut decoder = None;
    loop {
        match op.next() {
            Next::Continue => {}
            Next::NeedHistory => return op,
            Next::Request(ticket, Request::Read { offset, max }) => {
                let start = offset as usize;
                let end = start.saturating_add(max).min(wire.len());
                op.reply(
                    ticket,
                    Reply::Read {
                        bytes: &wire[start..end],
                        eof: end == wire.len(),
                    },
                )
                .unwrap();
            }
            Next::Request(
                ticket,
                Request::Decode {
                    meta,
                    input,
                    eof,
                    capacity,
                },
            ) => {
                let decoder = decoder.get_or_insert_with(|| ChunkDecoder::new(meta.len()));
                let mut output = vec![0; capacity];
                let decoded = decoder.step(input, eof, &mut output).unwrap();
                op.reply(
                    ticket,
                    Reply::Decoded {
                        consumed: decoded.consumed,
                        output: &output[..decoded.produced],
                        status: decoded.status,
                    },
                )
                .unwrap();
            }
            other => panic!("unexpected byte-verification result: {other:?}"),
        }
    }
}

fn admit(ledger: &mut Ledger, wire: &[u8], payload: PayloadId) -> Result<Received, Error> {
    let op = verify(ledger.history(), wire);
    ledger.admit(op, &mut |_: &ItemId, members: &[CommitHash]| {
        vec![payload; members.len()]
    })
}

fn local(
    ledger: &mut Ledger,
    parents: Vec<CommitHash>,
    hash: CommitHash,
    payload: PayloadId,
) -> Draft {
    let mut builder = ledger.begin_commit(Some(parents)).unwrap();
    builder.update(b"local bytes");
    let mut prepared = builder.finish();
    // Deliberately exercise the public mutable hash field; no collision needed.
    prepared.hash = hash;
    ledger.commit(prepared, payload).unwrap()
}

type NodeState = (CommitHash, Author, Vec<CommitHash>, PayloadId, bool);
type CertificateState = (Arc<BundleMeta>, Vec<(CommitHash, PayloadId)>);
#[derive(Debug, PartialEq, Eq)]
struct Snapshot {
    epoch: u64,
    nodes: Vec<NodeState>,
    delivered: Vec<CommitHash>,
    admitted: Vec<CommitHash>,
    drafts: Vec<CommitHash>,
    certificates: Vec<CertificateState>,
}
fn snapshot(history: &History) -> Snapshot {
    let plan = history.export(&ExportCursor::new());
    Snapshot {
        epoch: history.epoch(),
        nodes: history
            .traverse()
            .map(|hash| {
                let info = history.lookup(&hash).unwrap();
                (
                    hash,
                    info.author,
                    history.parents(&hash).unwrap().collect(),
                    info.payload,
                    info.admitted,
                )
            })
            .collect(),
        delivered: history.heads(Heads::Delivered).collect(),
        admitted: history.heads(Heads::Admitted).collect(),
        drafts: history.drafts().collect(),
        certificates: (0..plan.len())
            .map(|i| {
                let item = history.export_item(&plan, i).unwrap();
                (item.meta, item.members)
            })
            .collect(),
    }
}

fn rejects_without_binding(ledger: &mut Ledger, wire: &[u8]) {
    let before = snapshot(ledger.history());
    let parked = ledger.parked();
    let missing = ledger.missing();
    let op = verify(ledger.history(), wire);
    let mut binds = 0;
    let result = ledger.admit(op, &mut |_: &ItemId, members: &[CommitHash]| {
        binds += 1;
        vec![999; members.len()]
    });
    assert_eq!(result, Err(CONFLICT));
    assert_eq!(binds, 0);
    assert_eq!(snapshot(ledger.history()), before);
    assert_eq!(ledger.parked(), parked);
    assert_eq!(ledger.missing(), missing);
}

#[test]
fn conflicting_original_author_is_rejected_for_drafts_and_admitted_nodes() {
    let (hash, wire) = root_item();
    for already_admitted in [false, true] {
        let signer = key(2);
        let mut ledger = Ledger::new(format(), author(&signer));
        let draft = local(&mut ledger, vec![], hash, 77);
        if already_admitted {
            ledger
                .attach_signature(
                    &draft,
                    sign(&signer, &hash),
                    &mut |_: &ItemId, _: &[CommitHash]| -> Vec<PayloadId> {
                        panic!("already delivered")
                    },
                )
                .unwrap();
            assert!(ledger.is_admitted(&hash));
        }
        rejects_without_binding(&mut ledger, &wire);
        assert_eq!(ledger.author_of(&hash), Some(author(&signer)));
    }
}

#[test]
fn conflicting_unsigned_parent_is_rejected_without_admitting_the_child() {
    let (hash, wire) = root_item();
    let mut ledger = Ledger::new(format(), author(&key(1)));
    let mut builder = ledger.begin_commit(Some(vec![])).unwrap();
    builder.update(b"unsigned parent");
    let parent = ledger.commit(builder.finish(), 11).unwrap().hash;
    local(&mut ledger, vec![parent], hash, 77);
    rejects_without_binding(&mut ledger, &wire);
    assert!(!ledger.is_admitted(&hash) && !ledger.is_admitted(&parent));
}

#[test]
fn ordered_parent_vectors_must_match_including_multiplicity_and_length() {
    let signer = key(1);
    let mut sender = document_for(&signer);
    let p = signed(&mut sender, &signer, vec![], &depth_zero(&[], "p"));
    let q = signed(&mut sender, &signer, vec![], &depth_zero(&[], "q"));
    let hash = signed(
        &mut sender,
        &signer,
        vec![p, q],
        &depth_zero(&[p, q], "child"),
    );
    for parents in [vec![q, p], vec![p, q, p], vec![p], vec![]] {
        let mut ledger = Ledger::new(format(), author(&signer));
        admit(&mut ledger, &wire_for(&sender, p), 10).unwrap();
        admit(&mut ledger, &wire_for(&sender, q), 20).unwrap();
        local(&mut ledger, parents, hash, 77);
        rejects_without_binding(&mut ledger, &wire_for(&sender, hash));
    }
}

#[test]
fn a_late_fragment_member_conflict_rejects_the_whole_item_before_binding() {
    let signer = key(1);
    let mut sender = document_for(&signer);
    let root = signed(
        &mut sender,
        &signer,
        vec![],
        &depth_zero(&[], "fragment-root"),
    );
    let head = signed(
        &mut sender,
        &signer,
        vec![root],
        &payload_at_depth(&signer, &[root], 1, "fragment-head"),
    );
    let wire = wire_for(&sender, head);
    let mut ledger = Ledger::new(format(), author(&key(2)));
    local(&mut ledger, vec![], head, 77);
    rejects_without_binding(&mut ledger, &wire);
    assert!(!ledger.contains(&root));
}

#[test]
fn conflicts_are_rejected_instead_of_parked_for_missing_dependencies() {
    let signer = key(1);
    let mut sender = document_for(&signer);
    let parent = signed(
        &mut sender,
        &signer,
        vec![],
        &depth_zero(&[], "missing-parent"),
    );
    let hash = signed(
        &mut sender,
        &signer,
        vec![parent],
        &depth_zero(&[parent], "waiting-child"),
    );
    let mut ledger = Ledger::new(format(), author(&key(2)));
    local(&mut ledger, vec![], hash, 77);
    rejects_without_binding(&mut ledger, &wire_for(&sender, hash));
    assert!(!ledger.contains(&parent));
}

#[test]
fn a_conflict_introduced_during_host_binding_is_rechecked_before_publication() {
    let (hash, wire) = root_item();
    let mut history = History::new();
    let mut op = verify(&history, &wire);
    let ticket = match history.advance(&mut op) {
        Next::Request(ticket, Request::Bind { .. }) => ticket,
        other => panic!("expected binding: {other:?}"),
    };
    let mut builder = history.begin_commit(author(&key(2)), vec![]).unwrap();
    builder.update(b"arrived during binding");
    let mut prepared = builder.finish();
    prepared.hash = hash;
    history.publish_commit(prepared, 77).unwrap();
    let before = snapshot(&history);
    op.reply(ticket, Reply::Bound(&[999])).unwrap();
    assert!(matches!(history.advance(&mut op), Next::Failed(e) if *e == CONFLICT));
    assert_eq!(snapshot(&history), before);
    assert!(matches!(op.next(), Next::Failed(e) if *e == CONFLICT));
}

#[test]
fn compatible_duplicates_keep_first_payload_ids_without_binding() {
    let signer = key(1);
    let mut sender = document_for(&signer);
    let p = signed(
        &mut sender,
        &signer,
        vec![],
        &depth_zero(&[], "duplicate-p"),
    );
    let q = signed(
        &mut sender,
        &signer,
        vec![],
        &depth_zero(&[], "duplicate-q"),
    );
    let hash = signed(
        &mut sender,
        &signer,
        vec![p, q, p],
        &depth_zero(&[p, q, p], "duplicate-child"),
    );
    let mut ledger = Ledger::new(format(), author(&signer));
    admit(&mut ledger, &wire_for(&sender, p), 10).unwrap();
    admit(&mut ledger, &wire_for(&sender, q), 20).unwrap();
    local(&mut ledger, vec![p, q, p], hash, 77);
    for _ in 0..2 {
        let op = verify(ledger.history(), &wire_for(&sender, hash));
        let received = ledger
            .admit(op, &mut |_: &ItemId, _: &[CommitHash]| -> Vec<PayloadId> {
                panic!("compatible delivered duplicate must not bind")
            })
            .unwrap();
        let Received::Admitted { items, .. } = received else {
            panic!("must admit")
        };
        assert_eq!(items[0].members.len(), 1);
        assert_eq!(items[0].members[0].payload, 77);
        assert!(!items[0].members[0].newly_delivered);
        assert_eq!(ledger.parents(&hash).unwrap(), vec![p, q, p]);
        assert_eq!(ledger.payload_id(&hash), Some(77));
        assert!(ledger.is_admitted(&hash));
    }
}
