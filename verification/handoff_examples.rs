//! Actual sealed-hash/binding/data-publication consumers. No signature gate assumed.
use vstd::prelude::*;
use crate::{author::Author, commit_hash::CommitHash, history::History, history::data::ItemId,
    admission::member_hashes::{MemberHashes,DistinctHashes}, meta::{MemberShape,ParentRef},
    history::received_handoff::bind_payloads, history::received_dependencies};

verus! {
pub(crate) fn total_data_entry(history: &mut History, hashes: &DistinctHashes, shapes: &[MemberShape], ids: &[u64])
    requires old(history).admission_safe(),
{
    let ghost before = *history;
    let result = crate::history::received_handoff::publish_reconstructed_members(history, hashes,shapes,ids);
    match result {
        Err(_) => { assert(*history == before); },
        Ok(published) => {
            assert(history.member_phase_result(&before,hashes.contents(),shapes@,ids@,published));
            assert(history.admission_safe());
            assert(published.0.len() == hashes.contents().len() && published.1@.no_duplicates());
            assert(history.inventory == before.inventory && history.signatures == before.signatures && history.epoch == before.epoch);
        },
    }
}

pub(crate) fn owned_hashes_are_checked_not_injective() {
    let h0=CommitHash([1u8;32]); let h1=CommitHash([2u8;32]);
    assert(h0.0@[0] == 1 && h1.0@[0] == 2); assert(h0 != h1);
    let mut builder=MemberHashes::new();
    let first=builder.record_member(h0,&ItemId::Commit(h0)); assert(first is Ok);
    let second=builder.record_member(h1,&ItemId::Commit(h1)); assert(second is Ok);
    assert(builder.contents() =~= seq![h0,h1]);
    assert(builder.contents().contains(h0));
    let ghost before=builder;
    let duplicate=builder.record_member(h0,&ItemId::Commit(h0)); assert(duplicate is Err && builder == before);
    let old_position=builder.position(&h0); assert(old_position == Some(0));
    let unique=builder.take(); let values=unique.as_slice();
    assert(values@ =~= seq![h0,h1]); assert(values@.no_duplicates());
    let size=builder.len(); assert(size == 0);
    let gone=builder.position(&h0); assert(gone is None);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(crate) fn checked_binding_and_new_member_handoff() {
    let author=Author([1u8;32]); let h0=CommitHash([1u8;32]); let h1=CommitHash([2u8;32]);
    assert(h0.0@[0] == 1 && h1.0@[0] == 2); assert(h0 != h1);
    let mut builder=MemberHashes::new();
    let a=builder.record_member(h0,&ItemId::Commit(h0)); assert(a is Ok);
    let b=builder.record_member(h1,&ItemId::Commit(h1)); assert(b is Ok);
    let hashes=builder.take();
    let shapes=vec![MemberShape {author,parents:vec![]},MemberShape {author,parents:vec![ParentRef::Member(0),ParentRef::Member(0)]}];
    let ids=bind_payloads(&vec![11,12],2).unwrap();
    let bad=bind_payloads(&vec![11],2); assert(bad is Err);
    let mut history=History::new();
    proof { history.empty_facts(); history.representation(); history.topology.established(); history.empty_admission_safe(); }
    assert(history.received_matches(hashes.contents(),shapes@));
    proof { reveal_with_fuel(received_dependencies::external_prefix,3); reveal_with_fuel(received_dependencies::row_external,3); }
    assert(received_dependencies::external_refs(shapes@) =~= Set::<CommitHash>::empty());
    assert(history.handoff_ready(hashes.contents(),shapes@,ids@));
    let (members,indices)=crate::history::received_handoff::publish_reconstructed_members(&mut history, &hashes,&shapes,&ids).unwrap();
    assert(members.len() == 2 && indices@.no_duplicates());
    assert(members@[0].payload == 11 && members@[1].payload == 12);
    assert(members@[0].newly_delivered && members@[1].newly_delivered);
    let values=hashes.as_slice(); let needs_bind=crate::history::received_handoff::has_undelivered(&history, values); assert(!needs_bind);
    assert(history.handoff_ready(hashes.contents(),shapes@,Seq::empty()));
    let (again,_)=crate::history::received_handoff::publish_reconstructed_members(&mut history, &hashes,&shapes,&[]).unwrap();
    assert(!again@[0].newly_delivered && !again@[1].newly_delivered);
    assert(again@[0].payload == 11 && again@[1].payload == 12);
}
} // verus!
