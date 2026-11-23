//! # Stockfoil Top-Level Formal Specification (`AbstractHistory`)
//!
//! This module is the **human-auditable, implementation-decoupled Verus
//! specification** for Stockfoil.
//!
//! Instead of stating properties over `History`'s internal storage tables, this
//! file defines a standalone, half-page mathematical model—[`AbstractHistory`]
//! (a map from `CommitHash` to `CommitRecord { author, parents }` plus the set
//! of `admitted` hashes)—and writes every domain rule (`contains_records`,
//! `parent_closed`, `reaches_in`, `canonical_fragment_boundary`,
//! `authorized_past_of`, etc.) **purely over `AbstractHistory` and public Rust
//! value types**.
//!
//! A single closed abstraction function [`history_model`] (bridged in
//! [`spec_refinement`], which contains ordinary Verus proofs and zero trusted
//! escapes) projects `&History` onto `AbstractHistory`. Furthermore,
//! `verification/check_trusted.py` enforces that `spec.rs` never calls internal
//! `History` storage or invariant helpers directly, so:
//!
//! 1. **You never need to read another file to know what a spec means:** commit
//!    authorship, ordered parents, admission, causal paths, fragment boundaries,
//!    and write-frontier permissions are defined openly right here on
//!    `AbstractHistory`.
//! 2. **Internal refactors cannot silently shift the spec:** `history_model` is
//!    pinned on *both* the write side (`publish_local_commit`,
//!    `commit_in_document`, `offer_to_ledger` prove exact `CommitRecord`
//!    insertions and immutability of existing commits) and the read side
//!    (`observe_commit`, `observe_strict_ancestor`, `query_ancestry` prove
//!    runtime getters read directly from `history_model`).
//!
//! For the companion walkthrough—mapping these chapters to application
//! guarantees, the public Rust API, the 65-contract Trusted Computing Base, and
//! hands-on checks to test the prover yourself—read **`verification/GUIDE.md`**.
//!
//! ---
//!
//! ## How to Read This File
//!
//! - **`open spec fn`**: Pure, transparent mathematical definition over
//!   `AbstractHistory` and public value types.
//! - **`fn` (executable contract)**: Real Rust code calling the verified
//!   production implementation in `stockfoil/src/verified/`. Any `proof { ... }`
//!   block inside is erased in `cargo` builds and cannot alter runtime behavior.
//! - **`proof fn` (theorem)**: Mathematical implication checked by Verus and
//!   erased at compile time.
//! - **`old(x)` / `final(x)`**: State of `&mut T` before and after a call.
//! - **`x@` (view)**: Mathematical `Seq`, `Set`, or `Map` view of a Rust
//!   collection (`Vec`, `&[T]`, `BTreeSet`, `BTreeMap`, `[u8; N]`).
//! - **Inductive carry-forward invariants (`valid_history`,
//!   `draft_signing_ready`) vs. external premises:** Constructors
//!   ([`empty_history`], [`new_ledger`], [`new_document`]) establish
//!   `valid_history` with **empty `requires`**, mutations preserve it, and
//!   theorems derive open `AbstractHistory` properties from it. External host
//!   and caller obligations (`codec_pair`, `kept_installed`, finite integer
//!   headroom) are stated explicitly at each boundary.

use crate::{
    admission_session::Receipt,
    admission_value::{Admission, ReceiveOptions},
    api_error::Error,
    author::Author,
    blake3_boundary,
    bundle_meta::{BundleMeta, Limits},
    checkpoint::{Checkpoint, Follow},
    codec::{Codec, Concatenated, canonical_payloads},
    commit_builder::CommitBuilder,
    commit_encoding,
    commit_hash::CommitHash,
    document_export::{DocumentExportError, all_payloads_available, selected_payloads},
    document_export_roundtrip::export_document_round_trip_with_codecs,
    document_ingress::MemoryDocument,
    document_receive::{self, MemoryDecoder, MemoryOffer},
    draft::Draft,
    drive_error::DriveError,
    ed25519_boundary,
    export_cursor::{ExportCursor, item_view},
    export_item::ExportItem,
    export_metadata::{self, Description},
    export_plan::ExportPlan,
    export_receive_roundtrip::{self, offered_by},
    format_id::FormatId,
    graph,
    history::{Ancestry, History},
    history_data::{Certificate, ItemId, PayloadId, Signature},
    ledger::Ledger,
    ledger_admit::Received,
    ledger_drain::{self, DrainBudget},
    ledger_export::{PreparedExport, reconstructed_item},
    ledger_ingress::Bind,
    ledger_sign::{Signed, Signer},
    ledger_staging::{StagedBind, staging_ready},
    materialization_driver::Materialization,
    materializer::Materializer,
    member_shape::{MemberShape, ParentRef},
    progress::Progress,
    publication::{Delivered, Prepared},
    queue::{Queue, same_operation},
    received_dependencies::{dependency_set, external_refs},
    received_publish::same_item,
    received_readiness::{self, Readiness},
    replay_delta_refinement,
    roundtrip_export::attested_plan,
    roundtrip_file::{self, WireItem},
    spec_refinement, sync_delivery, sync_snapshot,
    verifier_evidence::Verified,
    view::ViewPoint,
    wire_header, wire_header_encode,
    write_permission::WritePermission,
    write_permissions::WritePermissions,
};
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// ============================================================================
// Chapter 1: AbstractHistory Model, Causal Closure, and Public Query Bridge
// ============================================================================
//
// Application guarantee:
//   1. A replica's observable commit graph is an `AbstractHistory`: a map
//      `commits` from `CommitHash` to `CommitRecord { author, parents }`
//      (preserving parent order and repeated parent slots, because both affect
//      `CommitHash`), plus the subset `admitted` of cryptographically admitted
//      commits. Internal storage indices, chain tables, AVL clocks, and caller
//      `PayloadId`s are completely absent from the abstract state.
//   2. Every valid `History` is causally closed on admitted commits
//      (`parent_closed`): an admitted commit never has a missing or unsigned
//      draft parent.
//   3. `observe_commit` and `observe_strict_ancestor` prove that public runtime
//      getters (`History::is_admitted`, `Ledger::author_of`, `Ledger::parents`,
//      `History::is_ancestor`) return values directly from `history_model`.

/// Observable metadata of one delivered commit.
pub struct CommitRecord {
    pub author: Author,
    /// Ordered parent hashes, preserving order and duplicates.
    pub parents: Seq<CommitHash>,
}

/// Implementation-independent mathematical state of a Stockfoil `History`.
pub struct AbstractHistory {
    /// All delivered commits (admitted commits plus unsigned local drafts).
    pub commits: Map<CommitHash, CommitRecord>,
    /// Commits admitted via verified local or remote certificates.
    pub admitted: Set<CommitHash>,
}

/// Initial empty abstract state (`commits = ∅`, `admitted = ∅`).
pub(crate) open spec fn empty_abstract_history() -> AbstractHistory {
    AbstractHistory {
        commits: Map::empty(),
        admitted: Set::empty(),
    }
}

/// Closed abstraction function projecting a concrete `&History` onto
/// [`AbstractHistory`]. Defined in `spec_refinement` so `spec.rs` never depends
/// on `History`'s internal fields.
pub(crate) open spec fn history_model(history: &History) -> AbstractHistory {
    spec_refinement::model(history)
}

/// Every commit in `commits` is admitted in `receiver` with the exact same
/// `CommitRecord { author, parents }` as in `source`.
pub(crate) open spec fn contains_records(
    source: AbstractHistory,
    receiver: AbstractHistory,
    commits: Set<CommitHash>,
) -> bool {
    forall|h: CommitHash| #[trigger] commits.contains(h) ==>
        source.commits.contains_key(h)
            && receiver.commits.contains_key(h)
            && receiver.admitted.contains(h)
            && receiver.commits[h] == source.commits[h]
}

/// `receiver` has admitted every commit admitted in `source`, with identical
/// `CommitRecord`s.
pub(crate) open spec fn includes_admitted(
    source: AbstractHistory,
    receiver: AbstractHistory,
) -> bool {
    contains_records(source, receiver, source.admitted)
}

/// Causal completeness of admitted history: every parent slot of every admitted
/// commit is itself in `m.admitted`.
pub(crate) open spec fn parent_closed(m: AbstractHistory) -> bool {
    forall|child: CommitHash, i: int|
        m.admitted.contains(child)
            && m.commits.contains_key(child)
            && 0 <= i < m.commits[child].parents.len()
            ==> m.admitted.contains(#[trigger] m.commits[child].parents[i])
}

/// Monotonic graph growth: delivered commits never disappear or change their
/// `CommitRecord { author, parents }`, and `admitted` only grows.
pub(crate) open spec fn history_extends(
    before: AbstractHistory,
    after: AbstractHistory,
) -> bool {
    &&& forall|h: CommitHash| #[trigger] before.commits.contains_key(h) ==>
        after.commits.contains_key(h) && after.commits[h] == before.commits[h]
    &&& before.admitted.subset_of(after.admitted)
}

/// A non-empty chain `path[0] -> path[1] -> ... -> path.last()` of delivered
/// commits in `m`, where each `path[k]` is a recorded parent of `path[k + 1]`.
pub(crate) open spec fn valid_causal_path(m: AbstractHistory, path: Seq<CommitHash>) -> bool {
    &&& path.len() >= 1
    &&& forall|k: int| 0 <= k < path.len() ==> #[trigger] m.commits.contains_key(path[k])
    &&& forall|k: int| 0 <= k < path.len() - 1 ==>
        #[trigger] m.commits[path[k + 1]].parents.contains(path[k])
}

/// Reflexive causal reachability in `m`: `ancestor` reaches `descendant` along
/// zero or more parent links (a length-1 path `[h]` witnesses `h` reaching `h`).
pub(crate) open spec fn reaches_in(
    m: AbstractHistory,
    ancestor: CommitHash,
    descendant: CommitHash,
) -> bool {
    exists|path: Seq<CommitHash>|
        valid_causal_path(m, path) && path[0] == ancestor && path.last() == descendant
}

/// Inductive representation invariant carried across `History` states.
/// Established from *empty `requires`* by [`empty_history`], [`new_ledger`], and
/// [`new_document`], and preserved across verified mutations.
pub(crate) open spec fn valid_history(history: &History) -> bool {
    spec_refinement::history_valid(history)
}

/// `valid_history` plus finite machine-word headroom for the local draft-signing
/// pass (`History::sign`).
pub(crate) open spec fn draft_signing_ready(history: &History) -> bool {
    spec_refinement::signing_ready(history)
}

/// `draft_signing_ready` always includes `valid_history`.
pub(crate) proof fn draft_signing_ready_implies_valid(history: &History)
    requires draft_signing_ready(history),
    ensures valid_history(history),
{
    spec_refinement::signing_ready_implies_valid(history);
}

/// Read-side public API bridge (`History::is_admitted`, `Ledger::author_of`,
/// `Ledger::parents`).
///
/// Requires **zero preconditions**: proves that `is_admitted`, `author_of`, and
/// `parents` return the exact `admitted` membership and `CommitRecord` fields
/// of `history_model(&ledger.history_view())`.
pub(crate) fn observe_commit<O, Q>(
    ledger: &Ledger<O, Q>,
    hash: &CommitHash,
) -> (out: (bool, Option<Author>, Option<Vec<CommitHash>>))
    ensures ({
        let m = history_model(&ledger.history_view());
        &&& out.0 == m.admitted.contains(*hash)
        &&& out.1 == if m.commits.contains_key(*hash) {
            Some(m.commits[*hash].author)
        } else {
            None
        }
        &&& match out.2 {
            Some(parents) => m.commits.contains_key(*hash) && parents@ == m.commits[*hash].parents,
            None => !m.commits.contains_key(*hash),
        }
    }),
{
    let history = ledger.history();
    let out = (history.is_admitted(hash), ledger.author_of(hash), ledger.parents(hash));
    proof { spec_refinement::observe_commit_matches_model(ledger, *hash, out.0, out.1, &out.2); }
    out
}

/// Read-side causal-ancestry bridge (`History::is_ancestor`).
/// Proves that `history.is_ancestor(a, d)` equals strict path reachability
/// (`*a != *d && reaches_in(history_model(history), *a, *d)`).
pub(crate) fn observe_strict_ancestor(
    history: &History,
    ancestor: &CommitHash,
    descendant: &CommitHash,
) -> (out: bool)
    requires valid_history(history),
    ensures out == (*ancestor != *descendant
        && reaches_in(history_model(history), *ancestor, *descendant)),
{
    let out = history.is_ancestor(ancestor, descendant);
    proof { spec_refinement::strict_ancestor_matches_reaches(history, *ancestor, *descendant, out); }
    out
}

/// Public constructor `History::new()`.
///
/// Base case of the inductive invariant: with **zero preconditions**, produces
/// `empty_abstract_history()` satisfying `parent_closed`, `valid_history`, and
/// `draft_signing_ready`.
pub(crate) fn empty_history() -> (history: History)
    ensures
        history_model(&history) == empty_abstract_history(),
        parent_closed(history_model(&history)),
        valid_history(&history),
        draft_signing_ready(&history),
{
    let history = History::new();
    proof { spec_refinement::empty_history_model(&history); }
    history
}

/// Public constructor `Ledger::new(format, author)` (also called inside
/// `Document::new` and `Replica::new`).
///
/// With **zero preconditions**, initializes an empty `AbstractHistory` for
/// `author` and `format` with an empty parking queue.
pub(crate) fn new_ledger(
    format: FormatId,
    author: Author,
) -> (ledger: Ledger<ReceiveOptions, Queue<ItemId>>)
    ensures
        history_model(&ledger.history_view()) == empty_abstract_history(),
        valid_history(&ledger.history_view()),
        draft_signing_ready(&ledger.history_view()),
        parent_closed(history_model(&ledger.history_view())),
        ledger.author_view() == author,
        ledger.receive_options_view().format == format,
        ledger.queue.valid(),
        ledger.queue.len_view() == 0,
{
    let ledger = Ledger::new(format, author);
    proof { spec_refinement::new_ledger_model(&ledger, format, author); }
    ledger
}

/// Theorem: every `valid_history` state has `admitted ⊆ commits.dom()` and
/// satisfies [`parent_closed`].
pub(crate) proof fn admitted_history_is_parent_closed(history: &History)
    requires valid_history(history),
    ensures
        history_model(history).admitted.subset_of(history_model(history).commits.dom()),
        parent_closed(history_model(history)),
{
    spec_refinement::admitted_parents(history);
}

// ============================================================================
// Chapter 2: Commit Identity, Local Commits (Write-Side Pinning), and Signing
// ============================================================================
//
// Application guarantee:
//   1. Wire v1 commit identity (`v1_commit_hash`) is deterministic BLAKE3 over
//      the bijou64 parent count, ordered 32-byte parent hashes (preserving
//      duplicates), 32-byte `Author` key, and 32-byte BLAKE3 payload digest.
//   2. Publishing a local commit (`publish_local_commit` = `History::publish_commit`,
//      `commit_in_document` = `Document::commit`) pins the **write side** of
//      `AbstractHistory`: if the hash is new, it inserts the exact
//      `CommitRecord { author, parents }` into `commits` without changing
//      `admitted`; if the hash is already known, existing metadata is immutable
//      (`draft_record_inserted`).
//   3. Signing (`sign_local` = `History::sign`) checks strict Ed25519 validity
//      (`ed25519_signature_accepted`) and `epoch < u64::MAX` *before* mutating
//      state. Errors leave `History` unchanged; success leaves `commits`
//      unchanged while promoting all newly certifiable signed drafts into
//      `admitted` and preserving `parent_closed`.

/// Concatenation of ordered 32-byte parent commit hashes (preserving order and
/// repeated entries).
pub(crate) open spec fn parent_hash_bytes(parents: Seq<CommitHash>) -> Seq<u8>
    decreases parents.len(),
{
    if parents.len() == 0 {
        Seq::empty()
    } else {
        parent_hash_bytes(parents.drop_last()) + parents.last().0@
    }
}

/// Wire v1 cryptographic commit identity:
/// `BLAKE3(bijou64(parents.len()) || parent_hashes || author_pubkey || BLAKE3(payload))`.
///
/// Uses `blake3_boundary::digest` from `trusted_blake3.json` (5 contracts). No
/// collision-resistance property is postulated: Stockfoil proves builders and
/// verifiers compute this exact byte formula.
pub(crate) open spec fn v1_commit_hash(
    author: Author,
    parents: Seq<CommitHash>,
    payload: Seq<u8>,
) -> CommitHash {
    CommitHash(blake3_boundary::digest(
        commit_encoding::encoded(parents.len() as u64)
            + parent_hash_bytes(parents)
            + author.0@
            + blake3_boundary::digest(payload)@,
    ))
}

/// Strict Ed25519 signature acceptance over a 32-byte `Author` public key, raw
/// 32-byte `CommitHash` message, and 64-byte `Signature` (`trusted_ed25519.json`).
pub(crate) open spec fn ed25519_signature_accepted(
    author: Author,
    hash: CommitHash,
    signature: Signature,
) -> bool {
    ed25519_boundary::valid_public_key(author.0)
        && ed25519_boundary::valid_signature(author.0, hash.0@, signature.0)
}

/// Exact `AbstractHistory` transition of delivering an unsigned local draft:
/// - If `hash` was already in `before.commits`, `after == before` (existing
///   commit records are immutable).
/// - Otherwise `after.commits == before.commits.insert(hash, record)` and
///   `after.admitted == before.admitted`.
pub(crate) open spec fn draft_record_inserted(
    before: AbstractHistory,
    after: AbstractHistory,
    hash: CommitHash,
    record: CommitRecord,
) -> bool {
    if before.commits.contains_key(hash) {
        after == before
    } else {
        after == AbstractHistory {
            commits: before.commits.insert(hash, record),
            admitted: before.admitted,
        }
    }
}

/// Public local commit preparation (`History::begin_commit` ->
/// `CommitBuilder::update` -> `CommitBuilder::finish`).
///
/// Rejects with `Error::MissingParent` if any parent is absent from
/// `history_model(history).commits`; otherwise computes `v1_commit_hash`.
pub(crate) fn build_local_commit(
    history: &History,
    author: Author,
    parents: Vec<CommitHash>,
    canonical_payload: &[u8],
) -> (out: Result<Prepared, Error>)
    ensures ({
        let m = history_model(history);
        match out {
            Ok(prepared) => {
                &&& forall|i: int| 0 <= i < parents@.len() ==> m.commits.contains_key(parents@[i])
                &&& prepared.hash == v1_commit_hash(author, parents@, canonical_payload@)
                &&& prepared.matches_identity(author, parents@, v1_commit_hash(author, parents@, canonical_payload@))
            },
            Err(Error::MissingParent(missing)) => parents@.contains(missing) && !m.commits.contains_key(missing),
            Err(_) => false,
        }
    }),
{
    let ghost parent_seq = parents@;
    let mut builder: CommitBuilder = match history.begin_commit(author, parents) {
        Ok(builder) => builder,
        Err(error) => {
            proof { spec_refinement::missing_parent_is_unknown(history, parent_seq, error); }
            return Err(error);
        },
    };
    builder.update(canonical_payload);
    let prepared = builder.finish();
    proof {
        assert(Seq::<u8>::empty() + canonical_payload@ =~= canonical_payload@);
        spec_refinement::build_commit_matches_model(history, author, parent_seq, canonical_payload@, &prepared);
    }
    Ok(prepared)
}

/// Write-side local draft delivery (`History::publish_commit`, backing
/// `Ledger::commit`).
///
/// Proves that `history_model(final(history))` transitions by
/// `draft_record_inserted` with `CommitRecord { author: prepared.author,
/// parents: prepared.parents@ }`, preserves `valid_history` and `parent_closed`,
/// and leaves `History` untouched on `Err`.
#[verifier::spinoff_prover]
pub(crate) fn publish_local_commit(
    history: &mut History,
    prepared: Prepared,
    payload: PayloadId,
) -> (out: Result<Delivered, Error>)
    requires valid_history(old(history)),
    ensures
        valid_history(final(history)),
        parent_closed(history_model(final(history))),
        match out {
            Ok(delivered) => {
                &&& delivered.hash == prepared.hash
                &&& delivered.newly_delivered == !history_model(old(history)).commits.contains_key(prepared.hash)
                &&& draft_record_inserted(
                    history_model(old(history)),
                    history_model(final(history)),
                    prepared.hash,
                    CommitRecord { author: prepared.author, parents: prepared.parents@ },
                )
            },
            Err(_) => *final(history) == *old(history),
        },
{
    let ghost before = *history;
    let ghost prep = prepared;
    proof { spec_refinement::prepare_local_publish(&before); }
    let out = history.publish_commit(prepared, payload);
    proof { spec_refinement::local_publish_updates_model(&before, history, &prep, payload, out); }
    out
}

/// Write-side in-memory local commit (`Document::commit`, called by
/// `Replica::commit`).
///
/// Computes `v1_commit_hash` over `canonical` bytes, stores the payload in
/// `document`, and updates `history_model` via `draft_record_inserted` while
/// preserving `valid_history` and `parent_closed`.
#[verifier::spinoff_prover]
pub(crate) fn commit_in_document<C>(
    document: &mut MemoryDocument<C>,
    canonical: Arc<[u8]>,
    parents: Option<Vec<CommitHash>>,
) -> (out: Result<Draft, Error>)
    requires valid_history(&old(document).ledger_view().history_view()),
    ensures ({
        let before_m = history_model(&old(document).ledger_view().history_view());
        let after_m = history_model(&final(document).ledger_view().history_view());
        &&& valid_history(&final(document).ledger_view().history_view())
        &&& parent_closed(after_m)
        &&& match out {
            Ok(draft) => {
                &&& draft.author == old(document).ledger_view().author_view()
                &&& old(document).ledger_view().selected_parents(parents, draft.parents@)
                &&& forall|i: int| 0 <= i < draft.parents@.len() ==> before_m.commits.contains_key(draft.parents@[i])
                &&& draft.hash == v1_commit_hash(draft.author, draft.parents@, (*canonical)@)
                &&& draft_record_inserted(
                    before_m,
                    after_m,
                    draft.hash,
                    CommitRecord { author: draft.author, parents: draft.parents@ },
                )
            },
            Err(_) => after_m == before_m,
        }
    }),
{
    let ghost before = *document;
    let result = document.commit(canonical, parents);
    proof {
        spec_refinement::document_commit_hash_facts(&before, document, canonical, parents, result);
    }
    result
}

/// Checked Ed25519 signature verifier (`signature_check::verify_signature`),
/// shared by local `History::sign` and streaming bundle verification.
pub(crate) fn check_commit_signature(
    author: &Author,
    hash: &CommitHash,
    signature: &Signature,
) -> (out: Result<(), Error>)
    ensures (out is Ok) == ed25519_signature_accepted(*author, *hash, *signature),
{
    crate::signature_check::verify_signature(author, hash, signature)
}

/// Public local signature attachment (`History::sign`, backing
/// `Ledger::sign_drafts`, `Document::sign_drafts`, and `Replica::sign_drafts`).
///
/// Errors leave `History` unchanged. Success leaves `commits` completely
/// unchanged (`after_m.commits == before_m.commits`), monotonically grows
/// `admitted`, preserves `parent_closed`, and drains every certifiable signed
/// draft to a fixpoint (`no_certifiable_signed_drafts`).
#[verifier::spinoff_prover]
pub(crate) fn sign_local(
    history: &mut History,
    author: Author,
    hash: CommitHash,
    signature: Signature,
) -> (out: Result<Vec<ItemId>, Error>)
    requires draft_signing_ready(old(history)),
    ensures ({
        let before_m = history_model(old(history));
        let after_m = history_model(final(history));
        &&& valid_history(final(history))
        &&& draft_signing_ready(final(history))
        &&& parent_closed(after_m)
        &&& after_m.commits == before_m.commits
        &&& before_m.admitted.subset_of(after_m.admitted)
        &&& (out is Err ==> *final(history) == *old(history))
        &&& (out is Ok ==> spec_refinement::no_certifiable_signed_drafts(final(history)))
    }),
{
    let ghost before = *history;
    proof { spec_refinement::prepare_sign_local(&before); }
    let result = history.sign(author, hash, signature);
    proof { spec_refinement::sign_local_updates_model(&before, history, hash, author, signature, result); }
    result
}

// ============================================================================
// Chapter 3: Untrusted Network Receive — Authentication & Fragment Placement
// ============================================================================
//
// Application guarantee:
//   1. `start_receive` rejects mismatched `FormatId`s (`Error::WrongFormat`).
//   2. `verify_item` runs *before* touching `History`: even with an untrusted
//      `Codec`, every member's `CommitHash` equals `v1_commit_hash` over its
//      author, resolved ordered parents, and canonical payload bytes, and every
//      member has an in-bundle causal path (`in_bundle_reaches`) to a valid
//      Ed25519 signature by *that same author* (`bytes_authenticate`).
//   3. `check_placement` proves bidirectional exactness (`==`) over
//      `AbstractHistory`: an authenticated item is `Ready` **iff** already-known
//      members match their `CommitRecord` in `m.commits`
//      (`existing_members_match`), all external parents and boundaries are in
//      `m.admitted`, and for fragments `boundary` equals
//      `canonical_fragment_boundary`—the exact first ancestors walked from
//      `external` whose `commit_depth` (leading zero bytes) is `>=` the head's
//      depth.

/// Public streaming receive setup (`Ledger::begin_receive_with`).
pub(crate) fn start_receive(
    ledger: &Ledger<ReceiveOptions, Queue<ItemId>>,
    options: ReceiveOptions,
) -> (out: Result<Admission, Error>)
    ensures match out {
        Ok(op) => options.format.bytes_view() == ledger.receive_options_view().format.bytes_view()
            && op.fresh_from(ledger.history_view().history_id(), options),
        Err(error) => error == Error::WrongFormat
            && options.format.bytes_view() != ledger.receive_options_view().format.bytes_view(),
    },
{
    ledger.begin_receive_with(options)
}

/// Resolve one parent slot of a bundle member: either an earlier member's
/// recomputed `CommitHash` inside the same bundle, or an external `CommitHash`.
pub(crate) open spec fn resolve_parent_ref(
    earlier_hashes: Seq<CommitHash>,
    parent: ParentRef,
) -> CommitHash {
    match parent {
        ParentRef::Member(i) => earlier_hashes[i as int],
        ParentRef::External(h) => h,
    }
}

/// Ordered resolved parent hashes of `member` (preserving order and repeats).
pub(crate) open spec fn resolve_member_parents(
    earlier_hashes: Seq<CommitHash>,
    member: MemberShape,
) -> Seq<CommitHash> {
    member.parents@.map(|_j: int, p: ParentRef| resolve_parent_ref(earlier_hashes, p))
}

/// Direct in-bundle parent link: member `child` lists `ParentRef::Member(parent)`.
pub(crate) open spec fn in_bundle_parent(
    members: Seq<MemberShape>,
    child: int,
    parent: int,
) -> bool {
    0 <= child < members.len()
        && 0 <= parent <= usize::MAX
        && exists|j: int| 0 <= j < members[child].parents@.len()
            && members[child].parents@[j] == ParentRef::Member(parent as usize)
}

/// Internal parent-edge graph of a bundle's `members` (ignoring external refs).
pub(crate) open spec fn in_bundle_graph(members: Seq<MemberShape>) -> graph::Graph {
    members.map(|_child: int, s: MemberShape|
        ISet::new(|p: int| 0 <= p <= usize::MAX
            && exists|j: int| 0 <= j < s.parents@.len() && s.parents@[j] == ParentRef::Member(p as usize)))
}

/// Reflexive-transitive in-bundle reachability from `ancestor` up to `descendant`.
pub(crate) open spec fn in_bundle_reaches(
    members: Seq<MemberShape>,
    ancestor: int,
    descendant: int,
) -> bool {
    graph::reaches(in_bundle_graph(members), ancestor, descendant)
}

/// Checked one-step unfolding of [`in_bundle_reaches`].
pub(crate) proof fn in_bundle_reaches_step(
    members: Seq<MemberShape>,
    ancestor: int,
    descendant: int,
)
    requires 0 <= descendant < members.len(),
    ensures in_bundle_reaches(members, ancestor, descendant) == (
        ancestor == descendant
            || exists|p: int| 0 <= p < descendant
                && #[trigger] in_bundle_parent(members, descendant, p)
                && in_bundle_reaches(members, ancestor, p)
    ),
{
    let g = in_bundle_graph(members);
    graph::unfold_reaches(g, ancestor, descendant);
    if in_bundle_reaches(members, ancestor, descendant) && ancestor != descendant {
        let p = choose|p: int| 0 <= p < descendant && g[descendant].contains(p) && graph::reaches(g, ancestor, p);
        assert(in_bundle_parent(members, descendant, p));
    }
    if exists|p: int| 0 <= p < descendant
        && #[trigger] in_bundle_parent(members, descendant, p)
        && in_bundle_reaches(members, ancestor, p)
    {
        let p = choose|p: int| 0 <= p < descendant
            && #[trigger] in_bundle_parent(members, descendant, p)
            && in_bundle_reaches(members, ancestor, p);
        assert(g[descendant].contains(p));
    }
}

/// Transitive author signature coverage over a bundle: every evidence signature
/// verifies, and every member `i` reaches at least one in-bundle signature by
/// `members[i].author`.
pub(crate) open spec fn signatures_cover_members(value: &Verified) -> bool {
    let hashes = value.hashes.contents();
    let members = value.meta.members@;
    let evidence = value.meta.evidence@;
    &&& forall|r: int| #![trigger evidence[r]] 0 <= r < evidence.len() ==>
        evidence[r].member < hashes.len()
            && ed25519_signature_accepted(
                evidence[r].author,
                hashes[evidence[r].member as int],
                evidence[r].signature,
            )
    &&& forall|i: int| #![trigger members[i]] 0 <= i < members.len() ==>
        exists|r: int| 0 <= r < evidence.len()
            && evidence[r].author == members[i].author
            && in_bundle_reaches(members, i, evidence[r].member as int)
}

/// Full byte-level authentication of a decoded bundle.
pub(crate) open spec fn bytes_authenticate(value: &Verified, payloads: Seq<Seq<u8>>) -> bool {
    let hashes = value.hashes.contents();
    let members = value.meta.members@;
    &&& hashes.len() == members.len() == payloads.len()
    &&& hashes.no_duplicates()
    &&& forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() ==>
        hashes[i] == v1_commit_hash(
            members[i].author,
            resolve_member_parents(hashes.take(i), members[i]),
            payloads[i],
        )
    &&& signatures_cover_members(value)
}

/// Byte and signature verification of an untrusted wire buffer with an
/// untrusted `Codec` (`document_receive::verify_memory`), with no `&mut History`
/// access.
#[verifier::spinoff_prover]
pub(crate) fn verify_item<D: MemoryDecoder>(
    fresh: Admission,
    decoder: &D,
    wire: &[u8],
) -> (out: Result<MemoryOffer, Error>)
    requires document_receive::memory_input_ready(fresh),
    ensures out matches Ok(offer) ==> {
        let session = offer.op.driver_view().session_view();
        &&& session.read_bytes() == wire@
        &&& offer.op.driver_view().history_identity() == fresh.driver_view().history_identity()
        &&& session.is_place() && session.verified_view() is Some
        &&& bytes_authenticate(&*session.verified_view().unwrap(), canonical_payloads(offer.members@))
    },
{
    let result = document_receive::verify_memory(fresh, decoder, wire);
    if let Ok(offer) = &result {
        proof { offer.op.transport_facts(); }
        let members = offer.op.members();
        proof { spec_refinement::authenticated_offer(offer, members); }
    }
    result
}

/// Leading-zero byte count (`0..=32`) of a 32-byte `CommitHash`.
pub(crate) open spec fn commit_depth(hash: CommitHash) -> nat {
    if exists|i: int| 0 <= i < 32 && hash.0@[i] != 0 {
        choose|i: nat| i < 32 && hash.0@[i as int] != 0 && forall|j: int| 0 <= j < i ==> hash.0@[j] == 0
    } else {
        32
    }
}

/// Inclusive causal past of `boundary` in `m`: `commit` reaches at least one
/// commit `b` in `boundary` along parent links in `m.commits`.
pub(crate) open spec fn at_or_below_boundary(
    m: AbstractHistory,
    boundary: Set<CommitHash>,
    commit: CommitHash,
) -> bool {
    exists|b: CommitHash| #[trigger] boundary.contains(b) && reaches_in(m, commit, b)
}

/// A causal path `stop = path[0] -> ... -> path.last()` in `m` where `stop` has
/// `commit_depth >= level` and no commit strictly later on the path (`k >= 1`)
/// had `commit_depth >= level` (i.e. the backward walk from `path.last()` did
/// not pass through an earlier depth-`>= level` stop before reaching `stop`).
pub(crate) open spec fn unblocked_path_to_stop(
    m: AbstractHistory,
    level: nat,
    path: Seq<CommitHash>,
) -> bool {
    &&& valid_causal_path(m, path)
    &&& commit_depth(path[0]) >= level
    &&& forall|k: int| 1 <= k < path.len() ==> commit_depth(#[trigger] path[k]) < level
}

/// Canonical §7.2 fragment boundary on `AbstractHistory`: the exact set of
/// commits of depth `>= level` first encountered when walking back from
/// `external` along parent links in `m.commits`.
pub(crate) open spec fn canonical_fragment_boundary(
    m: AbstractHistory,
    external: Set<CommitHash>,
    level: nat,
) -> Set<CommitHash> {
    m.commits.dom().filter(|stop: CommitHash|
        exists|path: Seq<CommitHash>|
            unblocked_path_to_stop(m, level, path)
                && path[0] == stop
                && external.contains(path.last()))
}

/// Canonical §7.2 fragment placement purely on `AbstractHistory`.
pub(crate) open spec fn fragment_fits_history(m: AbstractHistory, value: &Verified) -> bool {
    match value.meta.id {
        ItemId::Commit(_) => true,
        ItemId::Fragment(range) => {
            let boundary = range.boundary@;
            let external = value.external@;
            let members = value.hashes.contents();
            let level = commit_depth(range.head);
            &&& forall|h: CommitHash| boundary.contains(h) ==> m.commits.contains_key(h)
            &&& forall|i: int| 0 <= i < members.len() ==> !at_or_below_boundary(m, boundary, members[i])
            &&& forall|h: CommitHash| external.contains(h) ==> at_or_below_boundary(m, boundary, h)
            &&& canonical_fragment_boundary(m, external, level) == boundary
        },
    }
}

/// Every bundle member `hashes[i]` that is already known in `m.commits` has the
/// exact `CommitRecord { author, parents }` advertised by the bundle, and
/// internal `ParentRef::Member(p)` links point only to earlier members `p < i`.
pub(crate) open spec fn existing_members_match(
    m: AbstractHistory,
    hashes: Seq<CommitHash>,
    members: Seq<MemberShape>,
) -> bool {
    &&& hashes.len() == members.len()
    &&& forall|i: int, j: int| #![trigger members[i].parents[j]]
        0 <= i < members.len() && 0 <= j < members[i].parents.len() ==>
            match members[i].parents[j] { ParentRef::Member(p) => p < i, ParentRef::External(_) => true }
    &&& forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() && m.commits.contains_key(hashes[i]) ==>
        m.commits[hashes[i]] == CommitRecord {
            author: members[i].author,
            parents: resolve_member_parents(hashes.take(i), members[i]),
        }
}

/// Placement & dependency check (`received_readiness::readiness`).
///
/// Proves exact equivalence (`==`) on `history_model(history)`: `Ready` holds
/// **iff** `existing_members_match`, all external parents and boundaries are in
/// `m.admitted`, and `fragment_fits_history(m, value)` holds. `Waiting(h)`
/// always names an external/boundary dependency absent from `m.admitted`.
#[verifier::spinoff_prover]
pub(crate) fn check_placement(
    history: &History,
    value: &Verified,
) -> (out: Result<Readiness, Error>)
    requires
        valid_history(history),
        value.evidence_valid(),
        received_readiness::resource(history, value),
    ensures ({
        let m = history_model(history);
        &&& (out matches Ok(Readiness::Ready { .. })) == (
            existing_members_match(m, value.hashes.contents(), value.meta.members@)
                && received_readiness::dependencies(value).subset_of(m.admitted)
                && fragment_fits_history(m, value)
        )
        &&& (out matches Ok(Readiness::Waiting(h)) ==>
            received_readiness::dependencies(value).contains(h) && !m.admitted.contains(h))
    }),
{
    proof { spec_refinement::prepare_placement(history); }
    let result = received_readiness::readiness(history, value);
    proof { spec_refinement::placement_matches_abstract_model(history, value, &result); }
    result
}

// ============================================================================
// Chapter 4: Admission (Write-Side Pinning), Parking, Eviction & Document
// ============================================================================
//
// Application guarantee:
//   1. Write-side pinning on network admission (`operation_installed`): when an
//      authenticated offer is admitted by `offer_to_ledger`, **every** member
//      `hashes[i]` is added to `m.admitted` *and* its exact verified
//      `CommitRecord { author: members[i].author, parents:
//      resolve_member_parents(...) }` is present in `m.commits`, while all
//      previously delivered commits keep their `CommitRecord`s
//      (`history_extends`).
//   2. Missing dependencies (`Waiting`) park without mutating `History`; full
//      queues (`Evicted`) evict the exact oldest parked entry (or incoming item
//      when capacity is `0`); `Admitted` drains newly satisfied waiters so no
//      remaining waiter awaits an already-admitted commit.
//   3. `new_document`, `receive_into_document`, and `sign_document_drafts`
//      additionally preserve reference-counted payload staging isolation.

/// Write-side installation of a verified `Admission` into `m: AbstractHistory`:
/// every member hash is in `m.admitted` and has its exact verified
/// `CommitRecord { author, parents }` in `m.commits`.
pub(crate) open spec fn operation_installed(m: AbstractHistory, op: Admission) -> bool {
    let v = op.driver_view().session_view().verified_view();
    v is Some && {
        let value = v.unwrap();
        let hashes = value.hashes.contents();
        let members = value.meta.members@;
        &&& hashes.len() == members.len()
        &&& forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() ==>
            m.admitted.contains(hashes[i])
                && m.commits.contains_key(hashes[i])
                && m.commits[hashes[i]] == CommitRecord {
                    author: members[i].author,
                    parents: resolve_member_parents(hashes.take(i), members[i]),
                }
    }
}

/// `receipt` reports the exact `ItemId` and ordered member hashes of `op`.
pub(crate) open spec fn reports_operation(receipt: Receipt, op: Admission) -> bool {
    let value = op.driver_view().session_view().verified_view();
    let hashes = value.unwrap().hashes.contents();
    &&& value is Some && same_item(receipt.id, value.unwrap().meta.id)
    &&& receipt.members.len() == hashes.len()
    &&& forall|i: int| #![trigger receipt.members[i]] 0 <= i < hashes.len() ==>
        receipt.members[i].hash == hashes[i]
}

/// Non-evicting park: all prior queued ages remain untouched and `op` takes a
/// fresh age.
pub(crate) open spec fn parked_without_eviction(
    before: &Queue<ItemId>,
    after: &Queue<ItemId>,
    op: Admission,
) -> bool {
    let old_entries = before.entries_view();
    let entries = after.entries_view();
    let age = before.next_age();
    &&& !old_entries.contains_key(age) && entries.contains_key(age)
    &&& same_operation(op, entries[age].op)
    &&& entries.dom() == old_entries.dom().insert(age)
    &&& forall|a: u64| #![trigger entries[a]] old_entries.contains_key(a) ==> entries[a] == old_entries[a]
}

/// Full-queue eviction: capacity `0` discards the incoming item; nonzero
/// capacity removes the oldest age (`least_age`) and reports its `ItemId`.
pub(crate) open spec fn reported_eviction(
    before: &Queue<ItemId>,
    after: &Queue<ItemId>,
    op: Admission,
    waiting: CommitHash,
    evicted: ItemId,
) -> bool {
    &&& before.len_view() == before.capacity_view()
    &&& op.driver_view().session_view().verified_view() is Some
    &&& if before.capacity_view() == 0 {
        *after == *before && same_item(
            evicted,
            op.driver_view().session_view().verified_view().unwrap().meta.id,
        )
    } else {
        let old = before.entries_view();
        let now = after.entries_view();
        let dropped = crate::queue::oldest(old.dom());
        let fresh = before.next_age();
        &&& crate::queue::least_age(old.dom(), dropped)
        &&& now.dom() == old.dom().remove(dropped).insert(fresh)
        &&& same_operation(op, now[fresh].op) && now[fresh].dependency == waiting
        &&& same_item(evicted, old[dropped].op.driver_view().session_view().metadata().unwrap().id)
    }
}

/// Observable transition of `Ledger::admit` over `AbstractHistory` and `Queue`.
pub(crate) open spec fn ledger_outcome(
    before: &Ledger<ReceiveOptions, Queue<ItemId>>,
    after: &Ledger<ReceiveOptions, Queue<ItemId>>,
    input: Admission,
    result: Result<Received, Error>,
) -> bool {
    let before_m = history_model(&before.history_view());
    let after_m = history_model(&after.history_view());
    &&& history_extends(before_m, after_m)
    &&& after.permissions_view() == before.permissions_view()
    &&& after.receive_options_view() == before.receive_options_view()
    &&& match result {
        Ok(Received::Waiting(dependency)) =>
            after.history_view() == before.history_view()
                && parked_without_eviction(&before.queue, &after.queue, input)
                && after.queue.entries_view()[before.queue.next_age()].dependency == dependency
                && !after_m.admitted.contains(dependency),
        Ok(Received::Evicted { waiting, evicted }) =>
            after.history_view() == before.history_view()
                && !after_m.admitted.contains(waiting)
                && reported_eviction(&before.queue, &after.queue, input, waiting, evicted),
        Ok(Received::Admitted { items, .. }) =>
            items.len() > 0
                && after.queue.missing_view().disjoint(after_m.admitted)
                && (input.driver_view().session_view().is_place()
                    || input.driver_view().session_view().is_publish()
                    ==> reports_operation(items[0], input)
                        && operation_installed(after_m, input)),
        Err(_) => true,
    }
}

/// Public out-of-core admission (`Ledger::admit_checked`, forwarded by
/// `Ledger::admit`).
#[verifier::spinoff_prover]
pub(crate) fn offer_to_ledger(
    ledger: &mut Ledger<ReceiveOptions, Queue<ItemId>>,
    op: Admission,
    bind: &mut dyn Bind,
    Ghost(budget): Ghost<DrainBudget>,
) -> (out: Result<Received, Error>)
    requires old(ledger).public_ingress_ready(&op, budget),
    ensures
        final(ledger).public_admit_outcome(old(ledger), op, out, budget),
        ledger_outcome(old(ledger), final(ledger), op, out),
        valid_history(&final(ledger).history_view()),
        draft_signing_ready(&final(ledger).history_view()),
        parent_closed(history_model(&final(ledger).history_view())),
{
    let ghost before = *ledger;
    let ghost input = op;
    let result = ledger.admit_checked(op, bind, Ghost(budget));
    proof { spec_refinement::ledger_observations(&before, ledger, input, result, budget); }
    result
}

/// Public in-memory constructor (`Document::empty_with_format`, called by
/// `Document::new` and `Replica::new`).
pub(crate) fn new_document<C>(
    codec: C,
    format: FormatId,
    author: Author,
) -> (doc: MemoryDocument<C>)
    ensures
        history_model(&doc.ledger_view().history_view()) == empty_abstract_history(),
        valid_history(&doc.ledger_view().history_view()),
        draft_signing_ready(&doc.ledger_view().history_view()),
        parent_closed(history_model(&doc.ledger_view().history_view())),
        doc.ledger_view().author_view() == author,
        doc.ledger_view().receive_options_view().format == format,
        doc.stages_ready(),
        doc.payloads_view().len() == 0,
{
    let doc = MemoryDocument::empty_with_format(codec, format, author);
    proof { spec_refinement::new_document_model(&doc, format, author); }
    doc
}

/// Public in-memory wire receive (`Document::receive_checked`, forwarded by
/// `Document::receive` and called inside `Replica::receive`).
#[verifier::spinoff_prover]
pub(crate) fn receive_into_document<C: MemoryDecoder>(
    document: &mut MemoryDocument<C>,
    wire: &[u8],
    Ghost(budget): Ghost<DrainBudget>,
) -> (out: Result<Received, Error>)
    requires old(document).memory_ingress_ready(budget),
    ensures ({
        let before_m = history_model(&old(document).ledger_view().history_view());
        let after_m = history_model(&final(document).ledger_view().history_view());
        &&& final(document).memory_receive_outcome(old(document), out, budget)
        &&& history_extends(before_m, after_m)
        &&& valid_history(&final(document).ledger_view().history_view())
        &&& draft_signing_ready(&final(document).ledger_view().history_view())
        &&& parent_closed(after_m)
    }),
{
    let ghost before = *document;
    let out = document.receive_checked(wire, Ghost(budget));
    proof { spec_refinement::document_receive_observations(&before, document, out, budget); }
    out
}

/// Public in-memory draft signing (`Document::sign_drafts_checked`, forwarded
/// by `Document::sign_drafts` and called inside `Replica::sign_drafts`).
#[verifier::spinoff_prover]
pub(crate) fn sign_document_drafts<C>(
    document: &mut MemoryDocument<C>,
    signer: &impl Signer,
    Ghost(budget): Ghost<DrainBudget>,
) -> (out: Result<Signed, Error>)
    requires old(document).memory_sign_ready(budget),
    ensures ({
        let before_m = history_model(&old(document).ledger_view().history_view());
        let after_m = history_model(&final(document).ledger_view().history_view());
        &&& final(document).memory_sign_outcome(old(document), budget)
        &&& history_extends(before_m, after_m)
        &&& valid_history(&final(document).ledger_view().history_view())
        &&& draft_signing_ready(&final(document).ledger_view().history_view())
        &&& parent_closed(after_m)
    }),
{
    let ghost before = *document;
    let out = document.sign_drafts_checked(signer, Ghost(budget));
    proof { spec_refinement::document_sign_observations(&before, document, budget); }
    out
}

// ============================================================================
// Chapter 5: Compaction-Safe Incremental Export, Round-Trip & Convergence
// ============================================================================
//
// Application guarantee:
//   1. `retained_replay_order` proves purely in `CommitHash` terms over
//      `AbstractHistory` that compact + archived certificates cover *exactly*
//      `m.admitted` and admit a dependency-first order from empty where every
//      external parent or fragment boundary of `order[i]` belongs to an earlier
//      `order[j]` (`j < i`).
//   2. `capture_export` (`History::export`) filters out `cursor` items
//      (`export_filters_cursor`) and orders the delta so every dependency is
//      either already admitted at `initial` or supplied earlier in the plan
//      (`replayable_in_plan_order`).
//   3. `assemble_document_export`, `receive_complete_export`, and
//      `export_then_receive` prove wire round-trips under any lossless
//      `codec_pair` (`Concatenated` is proved compatible unconditionally),
//      installing exact `CommitRecord`s (`contains_records`).
//   4. `deliver_export_delta`, `installed_delta_covers_snapshot`, and
//      `fixed_union_agrees` prove snapshot coverage and replica convergence to
//      identical `AbstractHistory` admitted sets and `CommitRecord`s.

/// Ordered member `CommitHash`es of an `ExportItem`.
pub(crate) open spec fn hashes(item: &ExportItem) -> Seq<CommitHash> {
    item.members@.map(|_i: int, pair: (CommitHash, u64)| pair.0)
}

/// Prerequisites an `ExportItem` requires at a receiver: external parent hashes
/// plus (for fragments) declared `boundary` hashes.
pub(crate) open spec fn item_dependencies(item: &ExportItem) -> Set<CommitHash> {
    dependency_set(external_refs(item.meta.members@), item.meta.id)
}

/// Commits covered by certificate `id` in `source` (bridged in `spec_refinement`).
pub(crate) open spec fn certificate_members_of(source: &History, id: ItemId) -> Set<CommitHash> {
    spec_refinement::concrete_certificate_members(source, id)
}

/// Prerequisites of a certificate covering `members` in `m: AbstractHistory`:
/// every parent outside `members` of any commit in `members`, plus (for
/// fragments) every declared `boundary` hash.
pub(crate) open spec fn certificate_prerequisites(
    m: AbstractHistory,
    members: Set<CommitHash>,
    id: ItemId,
) -> Set<CommitHash> {
    let external = m.commits.dom().filter(|p: CommitHash|
        !members.contains(p)
            && exists|c: CommitHash| #[trigger] members.contains(c)
                && m.commits.contains_key(c)
                && m.commits[c].parents.contains(p));
    match id {
        ItemId::Commit(_) => external,
        ItemId::Fragment(range) => external.union(range.boundary@),
    }
}

/// Theorem: retained certificates (compact inventory + archived bootstraps)
/// cover *exactly* `history_model(history).admitted` in a dependency-first
/// sequence `order` over `CommitHash` prerequisites.
#[verifier::spinoff_prover]
pub(crate) proof fn retained_replay_order(history: &History) -> (order: Seq<Arc<Certificate>>)
    requires valid_history(history),
    ensures ({
        let m = history_model(history);
        &&& order.to_set().to_iset() == history.replay_certificates()
        &&& forall|h: CommitHash| #[trigger] m.admitted.contains(h) ==>
            exists|i: int| 0 <= i < order.len() && certificate_members_of(history, order[i].id).contains(h)
        &&& forall|i: int| #![trigger order[i]] 0 <= i < order.len() ==>
            certificate_members_of(history, order[i].id).subset_of(m.admitted)
        &&& forall|i: int, p: CommitHash|
            0 <= i < order.len()
                && #[trigger] certificate_prerequisites(m, certificate_members_of(history, order[i].id), order[i].id).contains(p)
                ==> exists|j: int| 0 <= j < i && certificate_members_of(history, order[j].id).contains(p)
    }),
{
    spec_refinement::retained_replay_in_abstract_model(history)
}

/// Open cursor-filtering contract of `History::export(cursor)`.
pub(crate) open spec fn export_filters_cursor(cursor: &ExportCursor, plan: &ExportPlan) -> bool {
    &&& forall|i: int| #![trigger plan.added_ids()[i]] 0 <= i < plan.added_ids().len() ==>
        !cursor.items_view().contains(plan.added_ids()[i])
    &&& plan.kept_ids().subset_of(cursor.items_view())
    &&& forall|i: int| #![trigger plan.retired_ids()[i]] 0 <= i < plan.retired_ids().len() ==>
        cursor.items_view().contains(plan.retired_ids()[i])
            && !plan.kept_ids().contains(plan.retired_ids()[i])
    &&& plan.cursor_view() == plan.kept_ids()
}

/// Dependency-first replayability of `items` on top of `initial: AbstractHistory`.
pub(crate) open spec fn replayable_in_plan_order(
    initial: AbstractHistory,
    items: Seq<ExportItem>,
) -> bool {
    forall|i: int, h: CommitHash| #[trigger] item_dependencies(&items[i]).contains(h)
        && 0 <= i < items.len() ==> initial.admitted.contains(h)
            || exists|j: int| 0 <= j < i && hashes(&items[j]).contains(h)
}

/// `items` is the exact sequence of `ExportItem`s reconstructed from `plan`.
pub(crate) open spec fn exact_items(
    source: &History,
    plan: &ExportPlan,
    items: Seq<ExportItem>,
) -> bool {
    &&& items.len() == plan.added_ids().len()
    &&& forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
        source.export_item_outcome(plan, i as usize, Ok(items[i]))
}

/// Cursor-soundness premise on `initial: AbstractHistory`: every certificate
/// kept from `cursor` (`plan.kept_ids()`) has its member `CommitRecord`s
/// admitted in `initial`. (Trivially true for `ExportCursor::new()`!)
pub(crate) open spec fn kept_installed(
    source: &History,
    initial: AbstractHistory,
    plan: &ExportPlan,
) -> bool {
    forall|id: ItemId| #[trigger] plan.kept_ids().contains(item_view(id)) ==>
        contains_records(history_model(source), initial, certificate_members_of(source, id))
}

/// Public incremental export planner (`History::export`, backing
/// `Ledger::export`, `Document::export`, and `Replica::export`).
#[verifier::spinoff_prover]
pub(crate) fn capture_export(source: &History, cursor: &ExportCursor) -> (plan: ExportPlan)
    requires valid_history(source),
    ensures
        source.export_delta(cursor, &plan),
        source.export_plan_ready(&plan),
        export_filters_cursor(cursor, &plan),
        forall|initial: History, items: Seq<ExportItem>|
            #![trigger kept_installed(source, history_model(&initial), &plan), exact_items(source, &plan, items)]
            kept_installed(source, history_model(&initial), &plan) && exact_items(source, &plan, items) ==>
                replayable_in_plan_order(history_model(&initial), items),
{
    proof { spec_refinement::prepare_export(source); }
    let plan = source.export(cursor);
    proof {
        spec_refinement::export_delta_filters_cursor(source, cursor, &plan);
        assert forall|initial: History, items: Seq<ExportItem>|
            #![trigger kept_installed(source, history_model(&initial), &plan), exact_items(source, &plan, items)]
            kept_installed(source, history_model(&initial), &plan) && exact_items(source, &plan, items) implies
                replayable_in_plan_order(history_model(&initial), items) by {
            export_has_incremental_order(source, &initial, cursor, &plan, items);
        }
    }
    plan
}

/// Theorem underlying [`capture_export`].
#[verifier::spinoff_prover]
pub(crate) proof fn export_has_incremental_order(
    source: &History,
    initial: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
    items: Seq<ExportItem>,
)
    requires
        valid_history(source),
        source.export_delta(cursor, plan),
        kept_installed(source, history_model(initial), plan),
        exact_items(source, plan, items),
    ensures replayable_in_plan_order(history_model(initial), items),
{
    spec_refinement::prepare_export(source);
    spec_refinement::kept_installed_matches_concrete(source, initial, plan);
    replay_delta_refinement::export_delta_supplies_schedule(source, initial, cursor, plan, items);
    spec_refinement::identity_order(initial, items);
}

/// Public slot acknowledgement & cursor update (`ExportPlan::acknowledge` ->
/// `ExportPlan::cursor`).
pub(crate) fn acknowledge_export_slot(
    plan: &mut ExportPlan,
    index: usize,
) -> (out: Result<ExportCursor, Error>)
    requires old(plan).acknowledgement_flags().len() == old(plan).added_ids().len(),
    ensures match out {
        Ok(next_cursor) => {
            &&& index < old(plan).added_ids().len()
            &&& final(plan).same_snapshot(old(plan))
            &&& next_cursor.items_view().contains(old(plan).added_ids()[index as int])
            &&& old(plan).cursor_view().subset_of(next_cursor.items_view())
        },
        Err(Error::OutOfRange(_)) => index >= old(plan).added_ids().len() && *final(plan) == *old(plan),
        Err(_) => false,
    },
{
    plan.acknowledge(index)?;
    let next_cursor = plan.cursor();
    proof { spec_refinement::acknowledged_slot_in_cursor(old(plan), plan, index, &next_cursor); }
    Ok(next_cursor)
}

/// Public cursor serialization round-trip (`ExportCursor::to_bytes` ->
/// `ExportCursor::from_bytes`).
pub(crate) fn persist_and_restore_cursor(cursor: &ExportCursor) -> (restored: ExportCursor)
    ensures restored.items_view() == cursor.items_view(),
{
    crate::export_cursor_examples::restore(cursor)
}

/// Public in-memory wire item encoder (`Document::export_item_checked`,
/// forwarded by `Document::export_item` and `Export::item`).
#[verifier::spinoff_prover]
pub(crate) fn assemble_document_export<C: Codec>(
    source: &MemoryDocument<C>,
    plan: &ExportPlan,
    i: usize,
) -> (out: Result<(PreparedExport, Vec<u8>), DocumentExportError<C::Error>>)
    requires source.ledger_view().export_slot_ready(plan, i),
    ensures match out {
        Ok((export, file)) => {
            let item = &export.item;
            let members = canonical_payloads(selected_payloads(source.payloads_view(), item.members@));
            &&& source.ledger_view().history_view().export_item_outcome(plan, i, Ok(reconstructed_item(item)))
            &&& same_item(item.id, item.meta.id)
            &&& all_payloads_available(source.payloads_view(), item.members@)
            &&& wire_header_encode::header_contents(
                &*item.meta,
                source.ledger_view().receive_options_view().format.bytes_view(),
                item.header@,
                export.header_payload_length,
            )
            &&& item.header@.is_prefix_of(file@)
            &&& source.codec.lossless() ==>
                source.codec.encodes(&*item.meta, members, file@.skip(item.header.len() as int))
        },
        Err(DocumentExportError::Payload(error)) => error is Storage,
        Err(_) => true,
    },
{
    let result = source.export_item_checked(plan, i);
    proof {
        if let Ok((ref export, _)) = result {
            source.representation();
            source.ledger.prepared_export_facts(plan, i, export);
        }
    }
    result
}

/// Directional compatibility between a sending `Codec` and a receiving `Codec`.
pub(crate) open spec fn codec_pair<S: Codec, R: Codec>(sender: &S, receiver: &R) -> bool {
    &&& sender.lossless() && receiver.lossless()
    &&& forall|original: &BundleMeta, parsed: &BundleMeta, members: Seq<Seq<u8>>, bytes: Seq<u8>|
        #![trigger sender.encodes(original, members, bytes), wire_header::metadata_agrees(original, parsed)]
        members.len() == original.member_count()
            && sender.encodes(original, members, bytes)
            && wire_header::metadata_agrees(original, parsed)
            ==> receiver.encodes(parsed, members, bytes)
}

/// Theorem: [`Concatenated`] satisfies [`codec_pair`] with zero preconditions.
pub(crate) proof fn concatenated_codecs_compatible(
    sender: &Concatenated,
    receiver: &Concatenated,
)
    ensures codec_pair(sender, receiver),
{
    roundtrip_file::concatenated_pair(sender, receiver);
}

/// Two `AbstractHistory` states agree on the distinct parent set of `child`.
pub(crate) open spec fn same_parent_set_in(
    a: AbstractHistory,
    b: AbstractHistory,
    child: CommitHash,
) -> bool {
    forall|parent: CommitHash|
        a.commits[child].parents.contains(parent) == b.commits[child].parents.contains(parent)
}

/// External sync premise on `AbstractHistory`: `a` and `b` agree on the causal
/// parent graph at and below `dependencies` (unrelated concurrent branches may
/// differ).
pub(crate) open spec fn dependency_pasts_agree(
    a: AbstractHistory,
    b: AbstractHistory,
    dependencies: Set<CommitHash>,
) -> bool {
    &&& forall|h: CommitHash| #[trigger] dependencies.contains(h) ==>
        a.commits.contains_key(h) && b.commits.contains_key(h)
    &&& forall|child: CommitHash|
        a.commits.contains_key(child)
            && b.commits.contains_key(child)
            && (at_or_below_boundary(a, dependencies, child)
                || at_or_below_boundary(b, dependencies, child))
            ==> same_parent_set_in(a, b, child)
}

/// Any member of `hashes` already present in `receiver.commits` has the same
/// `CommitRecord` as in `source.commits`.
pub(crate) open spec fn matching_existing_records(
    source: AbstractHistory,
    receiver: AbstractHistory,
    hashes: Seq<CommitHash>,
) -> bool {
    forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len()
        && source.commits.contains_key(hashes[i])
        && receiver.commits.contains_key(hashes[i])
        ==> receiver.commits[hashes[i]] == source.commits[hashes[i]]
}

/// `receipt` reports the exact `ItemId` and ordered member hashes of `item`.
pub(crate) open spec fn receipt_matches_export(receipt: Receipt, item: &ExportItem) -> bool {
    &&& same_item(receipt.id, item.meta.id)
    &&& receipt.members.len() == item.members.len()
    &&& forall|i: int| 0 <= i < item.members.len() ==> #[trigger] receipt.members[i].hash == item.members[i].0
}

/// Wire receive of an exported `WireItem`: under `dependency_pasts_agree`,
/// `matching_existing_records`, and admitted dependencies on `AbstractHistory`,
/// admits the file and establishes `contains_records` on `AbstractHistory`.
#[verifier::spinoff_prover]
pub(crate) fn receive_complete_export<R: Codec>(
    source: &History,
    receiver: &mut History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    index: usize,
    item: &ExportItem,
    file: &WireItem,
    expected: &FormatId,
    codec: &R,
    limits: &Limits,
    handles: &[u64],
    Ghost(body): Ghost<Seq<Seq<u8>>>,
) -> (receipt: Receipt)
    requires
        valid_history(source),
        draft_signing_ready(old(receiver)),
        offered_by(source, plan, cursor, index, item, body, *limits),
        dependency_pasts_agree(
            history_model(source),
            history_model(old(receiver)),
            item_dependencies(item),
        ),
        matching_existing_records(
            history_model(source),
            history_model(old(receiver)),
            hashes(item),
        ),
        item_dependencies(item).subset_of(history_model(old(receiver)).admitted),
        spec_refinement::receiver_publication_headroom(old(receiver), item, handles@),
        roundtrip_file::codec_file_contents(file, &*item.meta, body, expected.bytes_view(), codec),
        wire_header_encode::readable(&*item.meta, expected.bytes_view(), file.header_payload_length, *limits),
        file.bytes.len() <= limits.max_item_bytes,
        roundtrip_file::header_arithmetic(*limits),
    ensures
        receipt_matches_export(receipt, item),
        history_extends(history_model(old(receiver)), history_model(final(receiver))),
        contains_records(
            history_model(source),
            history_model(final(receiver)),
            hashes(item).to_set(),
        ),
        valid_history(final(receiver)),
        draft_signing_ready(final(receiver)),
        parent_closed(history_model(final(receiver))),
{
    let ghost before = *receiver;
    proof {
        spec_refinement::establish_concrete_destination_ready(
            source, &before, plan, cursor, index, item, body, *limits, handles@,
        );
    }
    let receipt = export_receive_roundtrip::admit_codec_exported(
        source,
        receiver,
        plan,
        cursor,
        index,
        item,
        file,
        codec,
        expected,
        limits,
        handles,
        Ghost(body),
    );
    proof {
        spec_refinement::complete_export_updates_model(source, &before, receiver, item, receipt);
    }
    receipt
}

/// End-to-end single-item round-trip (`Document::export_item_checked` ->
/// `receive_complete_export`) across any compatible `codec_pair`.
#[verifier::spinoff_prover]
pub(crate) fn export_then_receive<S: Codec, R: Codec>(
    source: &MemoryDocument<S>,
    receiver: &mut History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    index: usize,
    expected: &FormatId,
    codec: &R,
    limits: &Limits,
    handles: &[u64],
) -> (out: Option<Receipt>)
    requires
        spec_refinement::concrete_document_round_trip_ready(
            source, old(receiver), plan, cursor, index, expected, *limits, handles@,
        ),
        codec_pair(&source.codec, codec),
    ensures match out {
        Some(receipt) =>
            history_extends(history_model(old(receiver)), history_model(final(receiver)))
                && exists|item: ExportItem|
                    source.ledger_view().history_view().export_item_outcome(plan, index, Ok(item))
                        && receipt_matches_export(receipt, &item)
                        && contains_records(
                            history_model(&source.ledger_view().history_view()),
                            history_model(final(receiver)),
                            hashes(&item).to_set(),
                        ),
        None => *final(receiver) == *old(receiver),
    },
{
    let ghost before = *receiver;
    let result = export_document_round_trip_with_codecs(
        source, receiver, plan, cursor, index, expected, codec, limits, handles,
    );
    proof {
        if let Some(ref receipt) = result {
            spec_refinement::document_receipt(source, &before, receiver, plan, index, *receipt);
        }
    }
    result
}

/// Finite multi-item delta delivery across `Ledger`'s queue & drain.
#[verifier::spinoff_prover]
pub(crate) fn deliver_export_delta<B: StagedBind>(
    source: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
    receiver: &mut History,
    queue: &mut Queue<ItemId>,
    expected: &FormatId,
    offers: Vec<Admission>,
    bind: &mut B,
    Ghost(budget): Ghost<DrainBudget>,
    Ghost(items): Ghost<Seq<ExportItem>>,
) -> (out: Result<(), Error>)
    requires
        valid_history(source),
        source.export_delta(cursor, plan),
        exact_items(source, plan, items),
        kept_installed(source, history_model(old(receiver)), plan),
        ledger_drain::drain_ready(old(queue), old(receiver), budget),
        staging_ready(old(queue), old(bind), None),
        old(bind).storage() is None,
        offers.len() == items.len(),
        forall|i: int| #![trigger offers[i]] 0 <= i < offers.len() ==>
            sync_delivery::verified_offer_for(offers[i], &items[i], old(receiver))
                && ledger_drain::item_fits(&*offers[i].driver_view().session_view().verified_view().unwrap(), budget),
        old(queue).len_view() + offers.len() <= old(queue).capacity_view(),
        ledger_drain::headroom_for_offers(old(receiver), old(queue).len_view() + offers.len() as nat, budget),
    ensures out is Ok ==> {
        &&& forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
            hashes(&items[i]).to_set().subset_of(history_model(final(receiver)).admitted)
        &&& sync_snapshot::only_batch_entries(old(queue), items) ==> final(queue).len_view() == 0
    },
{
    let ghost before = *receiver;
    proof {
        spec_refinement::prepare_export(source);
        spec_refinement::kept_installed_matches_concrete(source, &before, plan);
    }
    let out = sync_delivery::deliver_replay_delta(
        source, cursor, plan, receiver, queue, expected, offers, bind, Ghost(budget), Ghost(items),
    );
    proof {
        if out is Ok {
            spec_refinement::delivered_delta_in_model(receiver, items);
        }
    }
    out
}

/// Theorem: installing every delta slot of `plan` (plus `kept_installed`)
/// yields `includes_admitted(history_model(source), history_model(receiver))`.
#[verifier::spinoff_prover]
pub(crate) proof fn installed_delta_covers_snapshot(
    source: &History,
    receiver: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
    items: Seq<ExportItem>,
)
    requires
        valid_history(source),
        source.export_delta(cursor, plan),
        kept_installed(source, history_model(receiver), plan),
        exact_items(source, plan, items),
        forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
            contains_records(history_model(source), history_model(receiver), hashes(&items[i]).to_set()),
    ensures includes_admitted(history_model(source), history_model(receiver)),
{
    spec_refinement::installed_delta_in_abstract_model(source, receiver, cursor, plan, items);
}

/// Pure `AbstractHistory` convergence theorem: two replicas `left` and `right`
/// that have both installed fixed snapshots `a` and `b` (and no extra commits)
/// converge to identical admitted hash sets and identical `CommitRecord`s on
/// every admitted commit.
#[verifier::spinoff_prover]
pub(crate) proof fn fixed_union_agrees(
    a: AbstractHistory,
    b: AbstractHistory,
    left: AbstractHistory,
    right: AbstractHistory,
)
    requires
        includes_admitted(a, left),
        includes_admitted(a, right),
        includes_admitted(b, left),
        includes_admitted(b, right),
        left.admitted.subset_of(a.admitted.union(b.admitted)),
        right.admitted.subset_of(a.admitted.union(b.admitted)),
    ensures
        left.admitted == a.admitted.union(b.admitted),
        right.admitted == left.admitted,
        includes_admitted(left, right),
        includes_admitted(right, left),
{
    assert forall|h: CommitHash| a.admitted.union(b.admitted).contains(h) implies
        left.admitted.contains(h) && right.admitted.contains(h) by {}
    assert(left.admitted =~= a.admitted.union(b.admitted));
    assert(right.admitted =~= a.admitted.union(b.admitted));
    assert forall|h: CommitHash| #[trigger] left.admitted.contains(h) implies
        left.commits.contains_key(h)
            && right.commits.contains_key(h)
            && right.admitted.contains(h)
            && right.commits[h] == left.commits[h] by {
        assert(a.admitted.contains(h) || b.admitted.contains(h));
    }
    assert forall|h: CommitHash| #[trigger] right.admitted.contains(h) implies
        right.commits.contains_key(h)
            && left.commits.contains_key(h)
            && left.admitted.contains(h)
            && left.commits[h] == right.commits[h] by {
        assert(a.admitted.contains(h) || b.admitted.contains(h));
    }
}

// ============================================================================
// Chapter 6: Views, Write Frontiers, Checkpoints, Materialization & Sedimentree
// ============================================================================
//
// Application guarantee:
//   1. `Follow::Signed` selects *exactly* `m.admitted` (`signed_view`).
//   2. Write-frontier authorization (`authorized_past_of`) is defined purely
//      over `AbstractHistory`: `Denied` excludes all commits by that author,
//      `Unbounded` includes all commits in `causal_past_of(m, heads)`, and
//      `Bounded(frontier)` includes commits reaching at least one `frontier`
//      commit *inside* `causal_past_of(m, heads)`.
//   3. `query_ancestry` proves `Ledger::ancestry`, `Ancestry::contains`, and
//      `Ancestry::participates` return `causal_past_of` and
//      `authorized_past_of` on `history_model`.
//   4. `selected_view_agrees` proves directly on `AbstractHistory` that any two
//      causally equivalent graphs compute identical `authorized_past_of` sets.
//   5. `persist_and_restore_checkpoint`, `update_materialization`, and
//      `describe_export` verify crash-recovery checkpoints, `Replica` state
//      updates, and `sedimentree::describe` metadata projection.

/// Inclusive causal past of `heads` in `m: AbstractHistory`.
pub(crate) open spec fn causal_past_of(
    m: AbstractHistory,
    heads: Seq<CommitHash>,
) -> Set<CommitHash> {
    m.commits.dom().filter(|h: CommitHash|
        exists|i: int| 0 <= i < heads.len() && reaches_in(m, h, heads[i]))
}

/// Write-frontier participation rule for one commit inside `selected` on
/// `m: AbstractHistory`.
pub(crate) open spec fn write_permission_allows(
    m: AbstractHistory,
    selected: Set<CommitHash>,
    permission: WritePermission,
    commit: CommitHash,
) -> bool {
    match permission {
        WritePermission::Denied => false,
        WritePermission::Unbounded => true,
        WritePermission::Bounded(frontier) => exists|i: int|
            0 <= i < frontier@.len()
                && selected.contains(frontier@[i])
                && reaches_in(m, commit, frontier@[i]),
    }
}

/// Exact set of commits in `m: AbstractHistory` participating at `heads` under
/// `permissions` (listed authors use their own rule; unlisted authors use
/// `permissions.unlisted()`).
pub(crate) open spec fn authorized_past_of(
    m: AbstractHistory,
    heads: Seq<CommitHash>,
    permissions: &WritePermissions,
) -> Set<CommitHash> {
    let selected = causal_past_of(m, heads);
    selected.filter(|h: CommitHash|
        write_permission_allows(m, selected, permissions.rule(m.commits[h].author), h))
}

/// Two `AbstractHistory` states have the same known commits, authors, and
/// parent sets (even if arrived or compacted in different orders).
pub(crate) open spec fn causally_equivalent(
    a: AbstractHistory,
    b: AbstractHistory,
) -> bool {
    &&& a.commits.dom() == b.commits.dom()
    &&& forall|h: CommitHash| #[trigger] a.commits.contains_key(h) ==>
        a.commits[h].author == b.commits[h].author && same_parent_set_in(a, b, h)
}

/// Public signed-view selection (`Ledger::view(&Follow::Signed)`).
/// Proves `Follow::Signed` selects *exactly* `history_model.admitted`.
pub(crate) fn signed_view<O, Q>(ledger: &Ledger<O, Q>) -> (view: ViewPoint)
    requires valid_history(&ledger.history_view()),
    ensures
        causal_past_of(history_model(&ledger.history_view()), view.heads_view())
            == history_model(&ledger.history_view()).admitted,
{
    proof { spec_refinement::prepare_signed_view(&ledger.history_view()); }
    let view = ledger.view(&Follow::Signed);
    proof {
        spec_refinement::signed_view_matches_causal_past(&ledger.history_view(), view.heads_view());
    }
    view
}

/// Read-side ancestry & permission query (`Ledger::ancestry` ->
/// `Ancestry::contains` & `Ancestry::participates`).
///
/// Proves runtime `contains` and `participates` return exact membership in
/// `causal_past_of` and `authorized_past_of` over `history_model`.
#[verifier::spinoff_prover]
pub(crate) fn query_ancestry<O, Q>(
    ledger: &Ledger<O, Q>,
    heads: &[CommitHash],
    query: &CommitHash,
) -> (out: Result<(Ancestry, bool, bool), Error>)
    requires valid_history(&ledger.history_view()),
    ensures ({
        let m = history_model(&ledger.history_view());
        match out {
            Ok((saved, in_causal, in_authorized)) => {
                &&& forall|i: int| 0 <= i < heads@.len() ==> m.commits.contains_key(heads@[i])
                &&& in_causal == causal_past_of(m, heads@).contains(*query)
                &&& in_authorized
                    == authorized_past_of(m, heads@, &ledger.permissions_view()).contains(*query)
                &&& saved.causal() == causal_past_of(m, heads@)
                &&& saved.authorized() == authorized_past_of(m, heads@, &ledger.permissions_view())
            },
            Err(Error::UnknownCommit(h)) => heads@.contains(h) && !m.commits.contains_key(h),
            Err(_) => false,
        }
    }),
{
    let saved = match ledger.ancestry(heads) {
        Ok(saved) => saved,
        Err(error) => {
            proof { spec_refinement::ancestry_error_not_in_model(&ledger.history_view(), heads@, error); }
            return Err(error);
        },
    };
    let history = ledger.history();
    let in_causal = saved.contains(history, query).unwrap();
    let in_authorized = saved.participates(history, query).unwrap();
    proof {
        spec_refinement::ancestry_query_matches_model(
            &ledger.history_view(),
            heads@,
            &ledger.permissions_view(),
        );
    }
    Ok((saved, in_causal, in_authorized))
}

/// Pure `AbstractHistory` theorem: replica-independent authorization. Any two
/// `causally_equivalent` commit graphs compute identical `causal_past_of` and
/// `authorized_past_of` sets for every `heads` and `WritePermissions`.
#[verifier::spinoff_prover]
pub(crate) proof fn selected_view_agrees(
    a: AbstractHistory,
    b: AbstractHistory,
    heads: Seq<CommitHash>,
    permissions: &WritePermissions,
)
    requires causally_equivalent(a, b),
    ensures
        causal_past_of(a, heads) == causal_past_of(b, heads),
        authorized_past_of(a, heads, permissions) == authorized_past_of(b, heads, permissions),
{
    assert forall|path: Seq<CommitHash>|
        valid_causal_path(a, path) == valid_causal_path(b, path) by {
        if valid_causal_path(a, path) {
            assert forall|k: int| 0 <= k < path.len() implies #[trigger] b.commits.contains_key(path[k]) by {
                assert(a.commits.contains_key(path[k]));
                assert(a.commits.dom().contains(path[k]));
            }
            assert forall|k: int| 0 <= k < path.len() - 1 implies
                #[trigger] b.commits[path[k + 1]].parents.contains(path[k]) by {
                assert(a.commits.contains_key(path[k + 1]));
                assert(a.commits[path[k + 1]].parents.contains(path[k]));
            }
        }
        if valid_causal_path(b, path) {
            assert forall|k: int| 0 <= k < path.len() implies #[trigger] a.commits.contains_key(path[k]) by {
                assert(b.commits.contains_key(path[k]));
                assert(b.commits.dom().contains(path[k]));
            }
            assert forall|k: int| 0 <= k < path.len() - 1 implies
                #[trigger] a.commits[path[k + 1]].parents.contains(path[k]) by {
                assert(b.commits.contains_key(path[k + 1]));
                assert(b.commits[path[k + 1]].parents.contains(path[k]));
                assert(a.commits.contains_key(path[k + 1]));
            }
        }
    }
    assert forall|x: CommitHash, y: CommitHash| reaches_in(a, x, y) == reaches_in(b, x, y) by {
        if reaches_in(a, x, y) {
            let path = choose|path: Seq<CommitHash>|
                valid_causal_path(a, path) && path[0] == x && path.last() == y;
            assert(valid_causal_path(b, path));
        }
        if reaches_in(b, x, y) {
            let path = choose|path: Seq<CommitHash>|
                valid_causal_path(b, path) && path[0] == x && path.last() == y;
            assert(valid_causal_path(a, path));
        }
    }
    assert forall|h: CommitHash|
        causal_past_of(a, heads).contains(h) == causal_past_of(b, heads).contains(h) by {
        if causal_past_of(a, heads).contains(h) {
            let i = choose|i: int| 0 <= i < heads.len() && reaches_in(a, h, heads[i]);
            assert(reaches_in(b, h, heads[i]));
        }
        if causal_past_of(b, heads).contains(h) {
            let i = choose|i: int| 0 <= i < heads.len() && reaches_in(b, h, heads[i]);
            assert(reaches_in(a, h, heads[i]));
        }
    }
    assert(causal_past_of(a, heads) =~= causal_past_of(b, heads));
    let sel = causal_past_of(a, heads);
    assert forall|h: CommitHash|
        authorized_past_of(a, heads, permissions).contains(h)
            == authorized_past_of(b, heads, permissions).contains(h) by {
        if sel.contains(h) {
            assert(a.commits.contains_key(h));
            assert(a.commits[h].author == b.commits[h].author);
            let perm = permissions.rule(a.commits[h].author);
            if let WritePermission::Bounded(frontier) = perm {
                if write_permission_allows(a, sel, perm, h) {
                    let i = choose|i: int| 0 <= i < frontier@.len()
                        && sel.contains(frontier@[i])
                        && reaches_in(a, h, frontier@[i]);
                    assert(reaches_in(b, h, frontier@[i]));
                }
                if write_permission_allows(b, sel, perm, h) {
                    let i = choose|i: int| 0 <= i < frontier@.len()
                        && sel.contains(frontier@[i])
                        && reaches_in(b, h, frontier@[i]);
                    assert(reaches_in(a, h, frontier@[i]));
                }
            }
        }
    }
    assert(authorized_past_of(a, heads, permissions) =~= authorized_past_of(b, heads, permissions));
}

/// Public crash-recovery checkpoint round-trip (`Checkpoint::to_bytes` ->
/// `Checkpoint::from_bytes`).
pub(crate) fn persist_and_restore_checkpoint(checkpoint: &Checkpoint) -> (restored: Checkpoint)
    ensures restored.same(checkpoint),
{
    let bytes = checkpoint.to_bytes();
    let restored = Checkpoint::from_bytes(&bytes).unwrap();
    proof { restored.same_codec_data(checkpoint); }
    restored
}

/// Public in-memory view driver (`Materialization::update`, called by
/// `Replica::update` and after every `Replica` mutation).
pub(crate) fn update_materialization<C, M: Materializer>(
    working: &mut Materialization,
    document: &MemoryDocument<C>,
    state: &mut M,
) -> (out: Result<Progress, DriveError<M::Error>>)
    ensures
        out is Ok ==> {
            &&& final(working).current(&document.ledger_view())
            &&& !final(working).dirty_view()
            &&& final(working).checkpoint_view().follow_view().same(&old(working).checkpoint_view().follow_view())
            &&& out->Ok_0.heads_before@ == old(working).checkpoint_view().cursor_view().target_view().heads_view()
            &&& out->Ok_0.heads_after@ == final(working).checkpoint_view().cursor_view().target_view().heads_view()
        },
        final(working).update_outcome(old(working), document, *old(state), *final(state), out),
{
    working.update(document, state)
}

/// Public Sedimentree metadata projection (`export_metadata::describe`, wrapped
/// by `stockfoil::sedimentree::describe`).
#[verifier::spinoff_prover]
pub(crate) fn describe_export<'a>(
    source: &History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    index: usize,
    item: &'a ExportItem,
    checkpoints: &'a [CommitHash],
) -> (out: Description<'a>)
    requires
        valid_history(source),
        attested_plan(source, plan, cursor),
        source.export_item_outcome(plan, index, Ok(*item)),
        checkpoints@ == export_metadata::checkpoint_hashes(item.meta.id, item.members@),
    ensures match (item.meta.id, out) {
        (ItemId::Commit(hash), Description::Commit { head, parents }) =>
            head == hash
                && parents@ == crate::received_dependencies::row_external(
                    item.meta.members[0].parents@,
                    item.meta.members[0].parents.len() as nat,
                ),
        (ItemId::Fragment(range), Description::Fragment { head, boundary, checkpoints: out_checkpoints }) =>
            head == range.head && boundary@ == range.boundary@ && out_checkpoints@ == checkpoints@,
        _ => false,
    },
{
    proof { spec_refinement::prepare_export(source); }
    crate::sedimentree_export::project_attested_item(source, plan, cursor, index, item, checkpoints)
}

} // verus!
