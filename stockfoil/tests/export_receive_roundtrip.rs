//! Public API regression for the composed compaction round trip.
mod support;
use stockfoil::{
    Author, CommitHash, Concatenated, Document, ExportCursor, FormatId, ItemId, Received,
};
use support::{author, commit_hash, key};

fn payload_at_depth(
    author: &Author,
    parents: &[CommitHash],
    label: &[u8],
    depth: usize,
) -> Vec<u8> {
    (0u64..)
        .find_map(|nonce| {
            let mut payload = label.to_vec();
            payload.extend(nonce.to_le_bytes());
            let hash = commit_hash(parents, author, &payload);
            (hash
                .as_bytes()
                .iter()
                .take_while(|&&byte| byte == 0)
                .count()
                == depth)
                .then_some(payload)
        })
        .unwrap()
}

#[test]
fn compacted_fork_round_trips_over_an_admitted_boundary_and_a_known_member() {
    let key = key(1);
    let author = author(&key);
    let format = FormatId::new("roundtrip/concatenated").unwrap();
    let mut source = Document::new(Concatenated::new(format.clone()), author);
    let mut destination = Document::new(Concatenated::new(format), author);

    let base_bytes = payload_at_depth(&author, &[], b"boundary", 1);
    let base = source
        .commit(base_bytes.clone(), Some(vec![]))
        .unwrap()
        .hash;
    source.sign_drafts(&key).unwrap();
    let mut initial = source.export(&ExportCursor::new()).into_plan();
    assert_eq!(initial.len(), 1);
    let (_, bytes) = source.export_item(&initial, 0).unwrap();
    assert!(matches!(
        destination.receive(&bytes).unwrap(),
        Received::Admitted { .. }
    ));
    initial.acknowledge(0).unwrap();

    let parents = vec![base];
    let left_bytes = payload_at_depth(&author, &parents, b"left", 0);
    let right_bytes = payload_at_depth(&author, &parents, b"right", 0);
    let left = source
        .commit(left_bytes.clone(), Some(parents.clone()))
        .unwrap()
        .hash;
    let right = source
        .commit(right_bytes.clone(), Some(parents.clone()))
        .unwrap()
        .hash;
    assert_eq!(
        destination
            .commit(left_bytes.clone(), Some(parents))
            .unwrap()
            .hash,
        left
    );
    assert!(!destination.ledger().is_admitted(&left));
    let retained = destination.ledger().payload_id(&left).unwrap();

    let join_parents = vec![right, left, right, base];
    let join_bytes = payload_at_depth(&author, &join_parents, b"join", 1);
    let join = source
        .commit(join_bytes.clone(), Some(join_parents.clone()))
        .unwrap()
        .hash;
    source.sign_drafts(&key).unwrap();

    let plan = source.export(&initial.cursor()).into_plan();
    assert_eq!(plan.len(), 1);
    assert!(
        matches!(plan.id(0), Some(ItemId::Fragment(range)) if range.head == join && range.boundary.contains(&base))
    );
    let (item, bytes) = source.export_item(&plan, 0).unwrap();
    let mut expected = [left, right];
    expected.sort();
    let expected_order = [expected[0], expected[1], join];
    let Received::Admitted { items, failed, .. } = destination.receive(&bytes).unwrap() else {
        panic!("the destination already has the admitted boundary")
    };
    assert!(failed.is_empty());
    let receipt = &items[0];
    assert_eq!(receipt.id, item.id);
    assert_eq!(
        receipt
            .members
            .iter()
            .map(|member| member.hash)
            .collect::<Vec<_>>(),
        expected_order
    );
    assert_eq!(destination.ledger().payload_id(&left), Some(retained));
    for (hash, payload) in [
        (base, base_bytes),
        (left, left_bytes),
        (right, right_bytes),
        (join, join_bytes),
    ] {
        assert!(destination.ledger().is_admitted(&hash));
        assert_eq!(
            destination.ledger().author_of(&hash),
            source.ledger().author_of(&hash)
        );
        assert_eq!(
            destination.ledger().parents(&hash),
            source.ledger().parents(&hash)
        );
        assert_eq!(destination.payload(&hash).unwrap().as_ref(), payload);
    }
    assert_eq!(destination.ledger().parents(&join), Some(join_parents));
}
