mod support;
use stockfoil::{CommitHash, Error, ExportCursor, FragmentRange, ItemId};
use support::{document, key, signed};

fn hash(n: u8) -> CommitHash {
    CommitHash::from([n; 32])
}

fn header(count: u64) -> Vec<u8> {
    let mut bytes = b"SFXC\x01".to_vec();
    bytes.extend(count.to_le_bytes());
    bytes
}

fn commit(bytes: &mut Vec<u8>, h: CommitHash) {
    bytes.push(0);
    bytes.extend(h.as_bytes());
}

fn fragment(bytes: &mut Vec<u8>, h: CommitHash, boundary: &[CommitHash]) {
    bytes.push(1);
    bytes.extend(h.as_bytes());
    bytes.extend((boundary.len() as u64).to_le_bytes());
    for b in boundary {
        bytes.extend(b.as_bytes());
    }
}

#[test]
fn cursor_roundtrip_keeps_v1_bytes_and_full_item_identity() {
    let empty = ExportCursor::new();
    assert_eq!(empty.to_bytes(), header(0));
    assert_eq!(ExportCursor::from_bytes(&header(0)).unwrap(), empty);

    let cursor = ExportCursor::from_items([
        ItemId::Fragment(FragmentRange {
            head: hash(3),
            boundary: [hash(2), hash(1)].into(),
        }),
        ItemId::Commit(hash(3)),
        ItemId::Fragment(FragmentRange {
            head: hash(3),
            boundary: Default::default(),
        }),
    ]);
    let mut bytes = header(3);
    commit(&mut bytes, hash(3));
    fragment(&mut bytes, hash(3), &[]);
    fragment(&mut bytes, hash(3), &[hash(1), hash(2)]);
    assert_eq!(cursor.to_bytes(), bytes);
    assert_eq!(ExportCursor::from_bytes(&bytes).unwrap(), cursor);
}

#[test]
fn cursor_reader_accepts_reordered_and_repeated_records_and_boundary_hashes() {
    let mut bytes = header(4);
    fragment(&mut bytes, hash(3), &[hash(2), hash(1), hash(1)]);
    commit(&mut bytes, hash(3));
    commit(&mut bytes, hash(3));
    fragment(&mut bytes, hash(3), &[hash(1), hash(2)]);
    let cursor = ExportCursor::from_bytes(&bytes).unwrap();
    assert_eq!(cursor.len(), 2);
    let mut canonical = header(2);
    commit(&mut canonical, hash(3));
    fragment(&mut canonical, hash(3), &[hash(1), hash(2)]);
    assert_eq!(cursor.to_bytes(), canonical);
}

#[test]
fn malformed_cursor_rejects_every_truncation_and_invalid_layout() {
    let mut full = header(2);
    commit(&mut full, hash(1));
    fragment(&mut full, hash(3), &[hash(2), hash(1)]);
    let bad = Err(Error::Malformed("export cursor"));
    for prefix in 0..full.len() {
        assert_eq!(ExportCursor::from_bytes(&full[..prefix]), bad);
    }
    let mut trailing = full.clone();
    trailing.push(0);
    assert_eq!(ExportCursor::from_bytes(&trailing), bad);
    let mut version = full.clone();
    version[4] = 2;
    assert_eq!(ExportCursor::from_bytes(&version), bad);
    let mut tag = full.clone();
    tag[13] = 2;
    assert_eq!(ExportCursor::from_bytes(&tag), bad);
    assert_eq!(ExportCursor::from_bytes(&header(u64::MAX)), bad);
    let boundary_count_at = 13 + 33 + 33;
    full[boundary_count_at..boundary_count_at + 8].copy_from_slice(&u64::MAX.to_le_bytes());
    assert_eq!(ExportCursor::from_bytes(&full), bad);
}

#[test]
fn acknowledgements_keep_snapshot_progress_and_leave_other_items_pending() {
    let key = key(1);
    let mut doc = document();
    signed(&mut doc, &key, vec![], b"one root");
    signed(&mut doc, &key, vec![], b"a different root");
    signed(&mut doc, &key, vec![], b"a third root");
    let initial = doc.ledger().export(&ExportCursor::new());
    assert_eq!(initial.len(), 3);
    let kept = initial.id(0).unwrap().clone();
    let retired = ItemId::Commit(hash(255));
    let mut plan = doc
        .ledger()
        .export(&ExportCursor::from_items([kept.clone(), retired.clone()]));
    assert_eq!(plan.len(), 2);
    assert_eq!(plan.retired(), &[retired]);
    let remaining = plan.id(0).unwrap().clone();
    let accepted = plan.id(1).unwrap().clone();
    let kept_only = ExportCursor::from_items([kept.clone()]);
    assert_eq!(plan.cursor(), kept_only);
    assert_eq!(
        plan.acknowledge(plan.len()),
        Err(Error::OutOfRange("export item"))
    );
    assert_eq!(plan.cursor(), kept_only);

    plan.acknowledge(1).unwrap();
    plan.acknowledge(1).unwrap(); // Idempotent, not an acknowledgement of slot 0.
    let cursor = ExportCursor::from_bytes(&plan.cursor().to_bytes()).unwrap();
    assert_eq!(
        cursor,
        ExportCursor::from_items([kept.clone(), accepted.clone()])
    );
    let next = doc.ledger().export(&cursor);
    assert_eq!(next.len(), 1);
    assert_eq!(next.id(0), Some(&remaining));

    signed(&mut doc, &key, vec![], b"a later root");
    assert_eq!(plan.len(), 2);
    assert_eq!(plan.cursor(), cursor);
    plan.acknowledge(0).unwrap();
    assert_eq!(
        plan.cursor(),
        ExportCursor::from_items([kept, accepted, remaining])
    );
    assert_eq!(doc.ledger().export(&plan.cursor()).len(), 1);
}
