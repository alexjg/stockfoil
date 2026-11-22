//! Independent A1/frontier oracle across ordinary public mutations.
mod support;
use std::collections::BTreeSet;
use stockfoil::*;
use support::*;

fn depth_zero(parents: &[CommitHash], tag: &str) -> Vec<u8> {
    for n in 0u64.. {
        let bytes = format!("{tag}-{n}").into_bytes();
        if commit_hash(parents, &author(&key(1)), &bytes).as_bytes()[0] != 0 {
            return bytes;
        }
    }
    unreachable!()
}

fn check(ledger: &Ledger) {
    let history = ledger.history();
    let admitted: BTreeSet<_> = history
        .traverse()
        .filter(|hash| history.lookup(hash).unwrap().admitted)
        .collect();
    let mut frontier = admitted.clone();
    for hash in history.traverse() {
        assert_eq!(history.is_admitted(&hash), admitted.contains(&hash));
        if admitted.contains(&hash) {
            for parent in history.parents(&hash).unwrap() {
                assert!(admitted.contains(&parent), "admitted parent closure");
                frontier.remove(&parent);
            }
        }
    }
    assert_eq!(
        history.heads(Heads::Admitted).collect::<BTreeSet<_>>(),
        frontier
    );
    let target = ledger.view(&Follow::Signed);
    assert_eq!(
        target.heads().iter().copied().collect::<BTreeSet<_>>(),
        frontier
    );
    let saved = ledger.ancestry(target.heads()).unwrap();
    for hash in history.traverse() {
        assert_eq!(
            saved.contains(history, &hash).unwrap(),
            admitted.contains(&hash)
        );
    }
}

#[test]
fn deferred_signing_forks_repeated_parent_joins_and_duplicates_keep_exact_frontier() {
    let signer = key(1);
    let mut doc = document_for(&signer);
    check(doc.ledger());
    let root = doc.commit(depth_zero(&[], "root"), Some(vec![])).unwrap();
    check(doc.ledger());
    let child = doc
        .commit(depth_zero(&[root.hash], "child"), Some(vec![root.hash]))
        .unwrap();
    check(doc.ledger());
    doc.attach_signature(&child, sign(&signer, &child.hash))
        .unwrap();
    assert!(!doc.ledger().is_admitted(&child.hash));
    check(doc.ledger());
    doc.attach_signature(&root, sign(&signer, &root.hash))
        .unwrap();
    assert!(doc.ledger().is_admitted(&child.hash));
    check(doc.ledger());

    let fork = doc
        .commit(depth_zero(&[root.hash], "fork"), Some(vec![root.hash]))
        .unwrap();
    check(doc.ledger());
    doc.attach_signature(&fork, sign(&signer, &fork.hash))
        .unwrap();
    check(doc.ledger());
    let parents = vec![child.hash, fork.hash, child.hash];
    let join = doc
        .commit(depth_zero(&parents, "join"), Some(parents.clone()))
        .unwrap();
    check(doc.ledger());
    doc.attach_signature(&join, sign(&signer, &join.hash))
        .unwrap();
    check(doc.ledger());
    assert_eq!(
        doc.ledger()
            .history()
            .heads(Heads::Admitted)
            .collect::<Vec<_>>(),
        vec![join.hash]
    );

    let payload = doc.ledger().payload_id(&join.hash);
    let mut builder = doc.ledger().begin_commit(Some(vec![])).unwrap();
    builder.update(b"duplicate with different supplied metadata");
    let mut prepared = builder.finish();
    prepared.hash = join.hash;
    doc.ledger_mut().commit(prepared, 999).unwrap();
    check(doc.ledger());
    assert_eq!(doc.ledger().payload_id(&join.hash), payload);
    assert_eq!(doc.ledger().parents(&join.hash), Some(parents));

    let export = doc.export(&ExportCursor::new());
    let items: Vec<_> = (0..export.len())
        .map(|i| export.item(i).unwrap().1)
        .collect();
    let mut receiver = document_for(&key(2));
    // Reverse delivery exercises waiting, admission and queue release as well.
    for wire in items.iter().rev() {
        receiver.receive(wire).unwrap();
        check(receiver.ledger());
    }
    for wire in &items {
        receiver.receive(wire).unwrap();
        check(receiver.ledger());
    }
    assert!(receiver.ledger().is_admitted(&join.hash));
}
