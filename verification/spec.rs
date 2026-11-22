//! # Stockfoil Top-Level Formal Specification
//!
//! This module is the **human-auditable, Verus-checked specification surface**
//! for Stockfoil. Every executable function (`fn`) below calls the actual
//! verified Rust implementation in `stockfoil/src/verified/`—the exact code
//! compiled by `cargo build` (with ghost specifications erased at compile time).
//! Running `bash verification/verify.sh` checks every `requires` and `ensures`
//! clause in this file. Bridging lemmas live in [`spec_refinement`], which
//! contains ordinary Verus proofs and zero trusted axioms.
//!
//! For the companion narrative—mapping these specs to application-level
//! guarantees, the public Rust API, the 65-contract Trusted Computing Base
//! (TCB), and red-team checks to test the prover yourself—read
//! **`verification/GUIDE.md`**.
//!
//! ---
//!
//! ## How to Read This File
//!
//! ### 1. Verus syntax in thirty seconds
//!
//! - **`open spec fn`**: A pure, transparent mathematical definition used only
//!   in specifications. Its body is open to both human readers and the prover;
//!   nothing is hidden in another module unless explicitly called out below.
//! - **`fn` (executable contract)**: Real Rust code with `requires`
//!   (preconditions) and `ensures` (postconditions). Each body calls the
//!   production entry point directly; any `proof { ... }` block inside is
//!   erased in normal `cargo` builds and cannot alter runtime behavior or
//!   assume unproved facts.
//! - **`proof fn` (theorem)**: A mathematical implication checked by Verus and
//!   completely erased at compile time.
//! - **`old(x)` and `final(x)`**: On `&mut T` parameters, `old(x)` is the value
//!   at function entry and `final(x)` is the value when the function returns.
//! - **`x@` (view)**: Projects a runtime Rust collection (`Vec`, `&[T]`,
//!   `BTreeSet`, `BTreeMap`, `[u8; N]`) to its mathematical counterpart
//!   (`Seq<T>`, `Set<T>`, `Map<K, V>`). `int` and `nat` are unbounded
//!   mathematical integers (no silent wraparound in specs!).
//! - **`Ghost(x)`**: A proof-only witness argument erased in `cargo` builds.
//!
//! ### 2. Inductive state invariants vs. external caller premises
//!
//! A crucial question when auditing any formal spec is: *"Does a `requires`
//! clause hide an assumption I have to check at the call site?"*
//!
//! Preconditions in this file fall into two distinct categories:
//!
//! 1. **Inductive data-structure invariants (`valid_history`,
//!    `draft_signing_ready`):** `History` has private internal tables (append-only
//!    DAG nodes, chain-prefix AVL clocks, compact and archived certificates).
//!    Notice the closed loop inside this file:
//!    - Constructors ([`empty_history`], [`new_ledger`], [`new_document`])
//!      establish `valid_history` and `draft_signing_ready` from **empty
//!      `requires`** (zero preconditions).
//!    - Mutations ([`offer_to_ledger`], [`sign_local`],
//!      [`receive_complete_export`]) require the invariant on `old(...)` and
//!      re-establish it on `final(...)`.
//!    - Theorems ([`admitted_history_is_parent_closed`],
//!      [`retained_replay_order`], [`capture_export`], [`signed_view`],
//!      [`query_ancestry`]) require `valid_history` and prove **open, observable
//!      properties defined right in this file** (such as [`parent_closed`] or
//!      [`authorized_past_of`]).
//!
//!    Because [`empty_history`] constructs a concrete `History` satisfying
//!    `valid_history` with no preconditions, `valid_history` cannot be vacuous
//!    (`false`); and because the theorems derive open postconditions from it,
//!    you **do not need to read internal representation files** just to trust
//!    those observable `ensures` clauses.
//!
//! 2. **External caller, host, and resource premises:** Conditions about inputs
//!    outside `History`—such as finite integer headroom (`epoch < u64::MAX`,
//!    node/parent counts within `u32`/`usize`), lossless codec compatibility
//!    ([`codec_pair`]), or incremental-sync cursor soundness
//!    ([`kept_installed`])—*are* real boundary preconditions. They are written
//!    out and explained at each theorem below.
//!
//! ### 3. Chapter roadmap (application-level guarantees)
//!
//! | Chapter | Application-level guarantee | Main public API entry points |
//! | --- | --- | --- |
//! | **1. Commit Graph & Causal Closure** | Admitted history has no dangling/unadmitted parents; spec queries match runtime getters | `History::new`, `Ledger::new`, `History::is_admitted`, `Ledger::author_of`, `Ledger::parents`, `History::is_ancestor` |
//! | **2. Commit Identity, Local Edits & Signing** | `CommitHash` binds `(author, ordered parents, payload)`; invalid/exhausted `sign` never mutates state | `History::begin_commit`, `CommitBuilder`, `Document::commit`, `History::sign`, `Document::sign_drafts` |
//! | **3. Untrusted Wire Authentication & Placement** | Untrusted bytes & codecs cannot forge authors, skip transitive signatures, rewrite known commits, or fake fragment boundaries | `Ledger::begin_receive_with`, `Admission`, `Document::receive` |
//! | **4. Dependency Parking, Queue Eviction & Staging** | Out-of-order items park safely, evict oldest-first at capacity, emit exact receipts, and drain satisfied waiters | `Ledger::admit`, `Document::new`, `Document::receive` |
//! | **5. Compaction-Safe Export, Round-Trip & Sync** | Compaction never strands peers; cursor deltas replay in order; compatible codecs round-trip; snapshot sync converges | `History::export`, `ExportPlan`, `ExportCursor`, `Document::export_item`, `Concatenated` |
//! | **6. Views, Write Frontiers, Checkpoints & Sedimentree** | Write-frontier permissions depend only on the DAG; `Ancestry` & `Checkpoint` are exact; `Materialization` catches up; Sedimentree inputs match | `Ledger::view`, `Ledger::ancestry`, `Ancestry`, `Checkpoint`, `Materialization::update`, `sedimentree::describe` |
//!
//! **Explicit non-claims:** These proofs establish functional correctness of
//! Stockfoil's Rust logic on normal return relative to its 65 audited library
//! contracts. They do *not* prove mathematical hardness of BLAKE3 or Ed25519,
//! disk durability of host storage, network delivery liveness, or application
//! CRDT convergence above the commit graph.

use crate::{
    admission_session::Receipt,
    admission_value::{Admission, ReceiveOptions},
    api_error::Error,
    assembly::draft_certifiable,
    author::Author,
    blake3_boundary,
    bundle_meta::{BundleMeta, Limits},
    checkpoint::{Checkpoint, Follow},
    clock::NodeIdx,
    codec::{Codec, Concatenated, canonical_payloads},
    commit_builder::CommitBuilder,
    commit_encoding,
    commit_hash::CommitHash,
    document_export::{DocumentExportError, all_payloads_available, selected_payloads},
    document_export_roundtrip::{export_document_round_trip_with_codecs, fits_writer_counts},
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
    history_data::{Certificate, ItemId, Signature},
    history_equivalence::{self, common, edge},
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
    publication::Prepared,
    queue::{Queue, same_operation},
    received_dependencies::{dependency_set, external_refs},
    received_placement_refinement as placement,
    received_publication::handoff_draft_headroom,
    received_publish::same_item,
    received_readiness::{self, Readiness},
    replay_delta_refinement,
    roundtrip_export::{attested_plan, export_fits, source_payloads},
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
// Chapter 1: Observable Commit Graph, Public Queries, and Inductive Validity
// ============================================================================
//
// Application guarantee:
//   1. Two replicas agree on a set of commits (`contains_records`) when both
//      know those commit hashes, the receiver has admitted them, and both
//      report the exact same `Author` and ordered parent `CommitHash` list
//      (including repeated parent edges, because parent multiplicity affects
//      `CommitHash`!). Internal node indices, chain IDs, and `PayloadId`s are
//      strictly local to one `History` and never compared across peers.
//   2. Every valid `History` is causally closed on admitted commits
//      (`parent_closed`): an admitted commit can never point to a missing or
//      merely-draft parent.
//   3. The specification accessors (`known`, `admitted_hashes`, `event_author`,
//      `event_parents`, `strict_ancestor`) are not abstract fictions:
//      `observe_commit` and `observe_strict_ancestor` prove—with zero
//      preconditions—that they equal the exact values returned at runtime by
//      `History::is_admitted`, `Ledger::author_of`, `Ledger::parents`, and
//      `History::is_ancestor`.

/// Every commit in `commits` is admitted in `receiver` with the exact same
/// author and ordered parent list (including duplicates) as in `source`.
pub(crate) open spec fn contains_records(
    source: &History,
    receiver: &History,
    commits: Set<CommitHash>,
) -> bool {
    forall|h: CommitHash| #[trigger] commits.contains(h) ==>
        source.known(h)
            && receiver.known(h)
            && receiver.admitted_hashes().contains(h)
            && receiver.event_author(h) == source.event_author(h)
            && receiver.event_parents(h) == source.event_parents(h)
}

/// `receiver` has admitted every commit admitted in `source`, with identical
/// authorship and ordered parent links.
pub(crate) open spec fn includes_admitted(source: &History, receiver: &History) -> bool {
    contains_records(source, receiver, source.admitted_hashes())
}

/// Causal completeness of admitted history: every parent slot of every admitted
/// commit is itself admitted. (Unsigned local drafts may sit above admitted
/// commits, but never below one.)
pub(crate) open spec fn parent_closed(history: &History) -> bool {
    forall|child: CommitHash, i: int| #![trigger history.event_parents(child)[i]]
        history.admitted_hashes().contains(child) && 0 <= i < history.event_parents(child).len()
            ==> history.admitted_hashes().contains(history.event_parents(child)[i])
}

/// Inductive representation invariant carried across `History` states.
///
/// Established from *no preconditions* by [`empty_history`], [`new_ledger`],
/// and [`new_document`], preserved by verified admissions and signings, and
/// sufficient to derive [`parent_closed`], [`retained_replay_order`],
/// [`capture_export`], [`signed_view`], and [`query_ancestry`].
pub(crate) open spec fn valid_history(history: &History) -> bool {
    &&& history.attested_core()
    &&& history.inventory_boundaries_known()
    &&& history.replay_grounded()
}

/// `valid_history` plus finite machine-word headroom for the local draft-signing
/// pass (`History::sign`). Established at construction and preserved by
/// `offer_to_ledger`, `sign_local`, and `receive_complete_export`.
pub(crate) open spec fn draft_signing_ready(history: &History) -> bool {
    history.draft_admission_ready()
}

/// `draft_signing_ready` always includes `valid_history`.
pub(crate) proof fn draft_signing_ready_implies_valid(history: &History)
    requires draft_signing_ready(history),
    ensures valid_history(history),
{
    history.draft_admission_ready_facts();
}

/// Public API observation bridge (`History::is_admitted`, `Ledger::author_of`,
/// `Ledger::parents`).
///
/// Requires **no preconditions**: proves that `admitted_hashes()`, `known()`,
/// `event_author()`, and `event_parents()` used throughout this file are the
/// exact values returned by the public Rust query methods at runtime.
pub(crate) fn observe_commit<O, Q>(
    ledger: &Ledger<O, Q>,
    hash: &CommitHash,
) -> (out: (bool, Option<Author>, Option<Vec<CommitHash>>))
    ensures
        out.0 == ledger.history_view().admitted_hashes().contains(*hash),
        out.1 == if ledger.history_view().known(*hash) {
            Some(ledger.history_view().event_author(*hash))
        } else {
            None
        },
        match out.2 {
            Some(parents) => ledger.history_view().known(*hash)
                && parents@ == ledger.history_view().event_parents(*hash),
            None => !ledger.history_view().known(*hash),
        },
{
    proof { ledger.metadata_facts(*hash); }
    let history = ledger.history();
    (history.is_admitted(hash), ledger.author_of(hash), ledger.parents(hash))
}

/// Public API causal-ancestry check (`History::is_ancestor`).
/// Requires no preconditions and returns `history.strict_ancestor(*ancestor, *descendant)`.
pub(crate) fn observe_strict_ancestor(
    history: &History,
    ancestor: &CommitHash,
    descendant: &CommitHash,
) -> (out: bool)
    ensures out == history.strict_ancestor(*ancestor, *descendant),
{
    history.is_ancestor(ancestor, descendant)
}

/// Public constructor `History::new()`.
///
/// Base case of the inductive invariant: with **zero preconditions**, an empty
/// `History` has no admitted commits, is `parent_closed`, and satisfies both
/// `valid_history` and `draft_signing_ready`.
pub(crate) fn empty_history() -> (history: History)
    ensures
        history.admitted_hashes().is_empty(),
        parent_closed(&history),
        valid_history(&history),
        draft_signing_ready(&history),
{
    let history = History::new();
    proof {
        history.topology.established();
        history.empty_admission_safe();
    }
    history
}

/// Public constructor `Ledger::new(format, author)` (also called inside
/// `Document::new` and `Replica::new`).
///
/// With **zero preconditions**, creates a valid `Ledger` for `author` and
/// `format` with an empty parking queue (`len_view() == 0`) and `parent_closed`
/// history.
pub(crate) fn new_ledger(format: FormatId, author: Author) -> (ledger: Ledger<ReceiveOptions, Queue<ItemId>>)
    ensures
        valid_history(&ledger.history_view()),
        draft_signing_ready(&ledger.history_view()),
        parent_closed(&ledger.history_view()),
        ledger.author_view() == author,
        ledger.queue.valid(),
        ledger.queue.len_view() == 0,
{
    let ledger = Ledger::new(format, author);
    proof {
        ledger.representation();
        ledger.author_facts();
        ledger.new_queue_facts(format, author);
        ledger.history.draft_admission_ready_facts();
        spec_refinement::ready_history_is_closed(&ledger.history);
    }
    ledger
}

/// Theorem: any `History` satisfying `valid_history` has a parent-closed
/// admitted graph.
pub(crate) proof fn admitted_history_is_parent_closed(history: &History)
    requires valid_history(history),
    ensures parent_closed(history),
{
    history.attested_core_facts();
    spec_refinement::admitted_parents(history);
}

// ============================================================================
// Chapter 2: Commit Identity, Local Commits, and Signing
// ============================================================================
//
// Application guarantee:
//   1. Wire v1 commit identity (`v1_commit_hash`) is deterministic BLAKE3 over
//      the bijou64-encoded parent count, the concatenated 32-byte parent hashes
//      in exact slot order (preserving duplicates), the 32-byte `Author` key,
//      and the 32-byte BLAKE3 digest of the canonical payload bytes.
//   2. Streaming a local commit (`History::begin_commit` -> `CommitBuilder`) or
//      committing to an in-memory `Document` (`Document::commit`) checks that
//      all parents are already delivered (`Error::MissingParent` otherwise) and
//      produces the exact `v1_commit_hash`.
//   3. Attaching a signature (`History::sign`, backing `Ledger::sign_drafts`,
//      `Document::sign_drafts`, and `Replica::sign_drafts`) checks Ed25519
//      validity over the raw 32-byte `CommitHash` and checks `epoch < u64::MAX`
//      *before* mutating state. Any error leaves `History` bit-for-bit
//      unchanged; success monotonically grows `admitted_hashes()`, preserves
//      `valid_history` and `parent_closed`, and drains every newly certifiable
//      signed draft to a fixpoint.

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
/// Uses `blake3_boundary::digest` from the 5-contract BLAKE3 trust boundary
/// (`trusted_blake3.json`). Notice no collision-resistance property is postulated:
/// Stockfoil proves that builders and verifiers compute this exact byte formula.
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
/// 32-byte `CommitHash` message, and 64-byte `Signature`.
///
/// Uses `valid_public_key` and `valid_signature` from the 3-contract
/// `ed25519-dalek` trust boundary (`trusted_ed25519.json`).
pub(crate) open spec fn ed25519_signature_accepted(
    author: Author,
    hash: CommitHash,
    signature: Signature,
) -> bool {
    ed25519_boundary::valid_public_key(author.0)
        && ed25519_boundary::valid_signature(author.0, hash.0@, signature.0)
}

/// Public local commit preparation (`History::begin_commit` ->
/// `CommitBuilder::update` -> `CommitBuilder::finish`).
///
/// Rejects if any parent hash is not yet delivered (`Error::MissingParent` at
/// an unknown parent); otherwise computes the exact `v1_commit_hash`.
pub(crate) fn build_local_commit(
    history: &History,
    author: Author,
    parents: Vec<CommitHash>,
    canonical_payload: &[u8],
) -> (out: Result<Prepared, Error>)
    ensures match out {
        Ok(prepared) => {
            &&& forall|i: int| 0 <= i < parents@.len() ==> history.known(parents@[i])
            &&& prepared.hash == v1_commit_hash(author, parents@, canonical_payload@)
            &&& prepared.matches_identity(author, parents@, v1_commit_hash(author, parents@, canonical_payload@))
        },
        Err(Error::MissingParent(missing)) => parents@.contains(missing) && !history.known(missing),
        Err(_) => false,
    },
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
        assert( Seq::<u8>::empty() + canonical_payload@ =~= canonical_payload@ );
        spec_refinement::v1_hash_matches_identity(author, parent_seq, canonical_payload@);
        prepared.identity_facts(author, parent_seq, v1_commit_hash(author, parent_seq, canonical_payload@));
    }
    Ok(prepared)
}

/// Public in-memory local commit (`Document::commit`, also called by
/// `Replica::commit`).
///
/// Validates explicit parents (or selects current delivered heads when
/// `parents` is `None`), computes `v1_commit_hash` over `canonical` bytes,
/// stores the payload in the `Document`, and delivers a local `Draft`.
#[verifier::spinoff_prover]
pub(crate) fn commit_in_document<C>(
    document: &mut MemoryDocument<C>,
    canonical: Arc<[u8]>,
    parents: Option<Vec<CommitHash>>,
) -> (out: Result<Draft, Error>)
    ensures
        match out {
            Ok(draft) => {
                &&& draft.author == old(document).ledger_view().author_view()
                &&& old(document).ledger_view().selected_parents(parents, draft.parents@)
                &&& forall|i: int| 0 <= i < draft.parents@.len() ==>
                    old(document).ledger_view().history_view().known(draft.parents@[i])
                &&& draft.hash == v1_commit_hash(draft.author, draft.parents@, (*canonical)@)
            },
            Err(_) => true,
        },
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
///
/// Proves exact equivalence (`==`): returns `Ok(())` **iff**
/// `ed25519_signature_accepted(*author, *hash, *signature)` holds, classifying
/// malformed public keys as `InvalidPublicKey` and bad signatures as
/// `InvalidSignature`.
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
/// `Ledger::sign_drafts`, `Ledger::attach_signature`, `Document::sign_drafts`,
/// and `Replica::sign_drafts`).
///
/// Certifiable drafts either have admitted parents and qualify as an own-author
/// standalone commit, or complete a canonically placed fragment with full
/// transitive author signature coverage. Any error (unknown commit, already
/// admitted commit, bad Ed25519 key/signature, or exhausted `u64::MAX` epoch)
/// leaves `History` completely unchanged. A successful call leaves no
/// unadmitted certifiable signed draft behind.
#[verifier::spinoff_prover]
pub(crate) fn sign_local(
    history: &mut History,
    author: Author,
    hash: CommitHash,
    signature: Signature,
) -> (out: Result<Vec<ItemId>, Error>)
    requires draft_signing_ready(old(history)),
    ensures
        valid_history(final(history)),
        draft_signing_ready(final(history)),
        parent_closed(final(history)),
        old(history).admitted_hashes().subset_of(final(history).admitted_hashes()),
        out is Err ==> *final(history) == *old(history),
        out is Ok ==> forall|d: NodeIdx| #[trigger] final(history).signed_drafts@.contains(d)
            && !final(history).marked().contains(d@ as int) ==> !draft_certifiable(final(history), d),
{
    let ghost before = *history;
    let result = history.sign(author, hash, signature);
    proof {
        history.sign_facts(&before, hash, author, signature, result);
        history.receive_progress_facts(&before);
        history.draft_admission_ready_facts();
        spec_refinement::ready_history_is_closed(history);
    }
    result
}

// ============================================================================
// Chapter 3: Untrusted Network Receive — Authentication & Fragment Placement
// ============================================================================
//
// Application guarantee:
//   Receiving an untrusted wire item splits into two defence-in-depth stages:
//
//   Stage A — Pure byte & signature authentication (`start_receive`,
//   `verify_item`), which runs *without* `&mut History`:
//     1. `FormatId` must match the receiver's configured format (`WrongFormat`
//        otherwise).
//     2. Even though `Codec::decode` is untrusted application code, every
//        decoded canonical payload is hashed with `v1_commit_hash` over its
//        author and resolved parents; no duplicate member hashes are allowed.
//     3. Every signature in `meta.evidence` must pass `ed25519_signature_accepted`
//        on its target member's recomputed `CommitHash`.
//     4. Transitive author coverage (`signatures_cover_members`): every member
//        `i` in the bundle must have an in-bundle causal path (`in_bundle_reaches`)
//        to at least one evidence entry signed by `members[i].author`. An
//        author's signature on a descendant inside a fragment authenticates
//        that author's ancestors in the fragment—and *never* another author's!
//
//   Stage B — History compatibility & canonical fragment placement
//   (`check_placement`), checked against `&History` before binding/publishing:
//     1. If any member hash is already known locally, its `Author` and ordered
//        parent list must match existing history (`received_matches`); a peer
//        cannot equivocate on commit metadata.
//     2. All external parents and declared fragment boundary hashes must
//        already be in `admitted_hashes()` (otherwise the item waits on a
//        genuinely missing dependency).
//     3. If the item is a `Fragment`, its declared `boundary` is not trusted:
//        `fragment_fits_history` requires `boundary` to equal the exact first
//        ancestor stops whose leading-zero hash depth (`commit_depth`) is at
//        least the fragment head's depth, with all members strictly above the
//        boundary and all external parents at or below it.

/// Public streaming receive setup (`Ledger::begin_receive_with`).
///
/// Allows caller-chosen buffer sizes and `Limits` per offer while enforcing
/// that `options.format` matches the `Ledger`'s authoritative `FormatId`.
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
/// See [`in_bundle_reaches_step`] right below for its one-step unfolding.
pub(crate) open spec fn in_bundle_reaches(
    members: Seq<MemberShape>,
    ancestor: int,
    descendant: int,
) -> bool {
    graph::reaches(in_bundle_graph(members), ancestor, descendant)
}

/// Checked unfolding of [`in_bundle_reaches`]: `ancestor` reaches `descendant`
/// inside the bundle iff `ancestor == descendant` or `descendant` has an
/// earlier in-bundle parent `p < descendant` reachable from `ancestor`.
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

/// Transitive author signature coverage over a bundle:
/// 1. Every evidence entry points to a valid member index and passes strict
///    Ed25519 verification (`ed25519_signature_accepted`).
/// 2. Every member `i` reaches—along internal bundle parent edges—at least one
///    signed member `evidence[r].member` signed by `members[i].author`.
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

/// Full byte-level authentication of a decoded bundle: distinct member hashes,
/// each equal to `v1_commit_hash` over its author, resolved ordered parents,
/// and canonical payload bytes, plus [`signatures_cover_members`].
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
/// untrusted `Codec` (`document_receive::verify_memory`, used inside
/// `Document::receive`).
///
/// Notice there is no `&mut History` parameter: unauthenticated or corrupted
/// items are rejected before ever touching the commit graph or staging table.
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

/// Leading-zero byte count (`0..=32`) of a 32-byte `CommitHash`, which defines
/// its Sedimentree/Stockfoil compaction stratum depth.
pub(crate) open spec fn commit_depth(hash: CommitHash) -> nat {
    if exists|i: int| 0 <= i < 32 && hash.0@[i] != 0 {
        choose|i: nat| i < 32 && hash.0@[i as int] != 0 && forall|j: int| 0 <= j < i ==> hash.0@[j] == 0
    } else {
        32
    }
}

/// Whether `commit` is known in `history` and lies in the inclusive causal past
/// of `boundary` (i.e., equals some `b` in `boundary` or is a `strict_ancestor`
/// of `b`).
pub(crate) open spec fn at_or_below_boundary(
    history: &History,
    boundary: Set<CommitHash>,
    commit: CommitHash,
) -> bool {
    history.known(commit)
        && exists|b: CommitHash| #[trigger] boundary.contains(b)
            && history.known(b)
            && (commit == b || history.strict_ancestor(commit, b))
}

/// Canonical §7.2 fragment placement against `history`:
/// - Standalone commits (`ItemId::Commit`) have no boundary constraint beyond
///   parent admission.
/// - Fragments (`ItemId::Fragment(range)`) must have:
///   1. Every declared `boundary` hash known in `history`,
///   2. No fragment member at or below `boundary`,
///   3. Every external parent reference at or below `boundary`, and
///   4. `boundary` equal to `placement::hash_stops`—the first ancestors walked
///      from `external` whose `commit_depth` is `>= commit_depth(range.head)`.
pub(crate) open spec fn fragment_fits_history(history: &History, value: &Verified) -> bool {
    match value.meta.id {
        ItemId::Commit(_) => true,
        ItemId::Fragment(range) => {
            let boundary = range.boundary@;
            let external = value.external@;
            let members = value.hashes.contents();
            let level = commit_depth(range.head) as usize;
            &&& forall|h: CommitHash| boundary.contains(h) ==> history.known(h)
            &&& forall|i: int| 0 <= i < members.len() ==> !at_or_below_boundary(history, boundary, members[i])
            &&& forall|h: CommitHash| external.contains(h) ==> at_or_below_boundary(history, boundary, h)
            &&& placement::hash_stops(history, external, level) == boundary
        },
    }
}

/// Placement & dependency check (`received_readiness::readiness`, invoked
/// during `History::advance` / `Ledger::admit` / `Document::receive`).
///
/// Proves bidirectional exactness (`==`) for `Readiness::Ready`: an authenticated
/// item is ready to publish **iff** already-known members match existing
/// `(author, ordered parents)`, all external parents and boundaries are
/// admitted, and `fragment_fits_history` holds. If it returns `Waiting(h)`, `h`
/// is a genuine dependency not yet in `admitted_hashes()`.
#[verifier::spinoff_prover]
pub(crate) fn check_placement(
    history: &History,
    value: &Verified,
) -> (out: Result<Readiness, Error>)
    requires
        valid_history(history),
        value.evidence_valid(),
        received_readiness::resource(history, value),
    ensures
        (out matches Ok(Readiness::Ready { .. })) == (
            history.received_matches(value.hashes.contents(), value.meta.members@)
                && received_readiness::dependencies(value).subset_of(history.admitted_hashes())
                && fragment_fits_history(history, value)
        ),
        out matches Ok(Readiness::Waiting(h)) ==>
            received_readiness::dependencies(value).contains(h)
                && !history.admitted_hashes().contains(h),
{
    proof {
        history.attested_core_facts();
        history.admission_facts();
    }
    let result = received_readiness::readiness(history, value);
    proof { spec_refinement::placement_means_fragment_fits(history, value); }
    result
}

// ============================================================================
// Chapter 4: Ledger & Document Admission, Dependency Parking, and Eviction
// ============================================================================
//
// Application guarantee:
//   When network items arrive out of causal order:
//   1. Admitted commits only grow monotonically; local permissions and receive
//      options are never altered by receiving an item.
//   2. `Received::Waiting(dep)` leaves `History` unchanged, proves `dep` is not
//      yet admitted, keeps every previously parked entry intact, and parks the
//      new operation (`parked_without_eviction`).
//   3. `Received::Evicted { waiting, evicted }` occurs only when the bounded
//      queue is full, leaves `History` unchanged, and either discards the
//      incoming item (when `max_parked == 0`) or evicts the exact oldest parked
//      entry (`reported_eviction`).
//   4. `Received::Admitted { items, .. }` installs the verified commits into
//      `admitted_hashes()`, returns an exact member-ordered receipt
//      (`reports_operation`), drains any queued waiters whose dependencies just
//      became satisfied, and preserves `valid_history` and `parent_closed`.
//   5. For in-memory `Document<C>`, `new_document`, `receive_into_document`,
//      and `sign_document_drafts` additionally maintain reference-counted
//      staging isolation so parked, admitted, failed, and evicted items never
//      corrupt or lose stored `Bytes`.
//
//   Boundary note: when using `Ledger::admit` with custom disk storage, `Bind`
//   assigns caller `PayloadId`s; Stockfoil validates the reply length without
//   assuming `Bind` made the bytes durable on disk.

/// Every member hash of a verified `Admission` is now in `h.admitted_hashes()`.
pub(crate) open spec fn installed_operation(h: &History, op: Admission) -> bool {
    let v = op.driver_view().session_view().verified_view();
    v is Some && v.unwrap().hashes.contents().to_set().subset_of(h.admitted_hashes())
}

/// `receipt` reports the exact `ItemId` and member hashes (in member order) of
/// the verified `Admission` `op`.
pub(crate) open spec fn reports_operation(receipt: Receipt, op: Admission) -> bool {
    let value = op.driver_view().session_view().verified_view();
    let hashes = value.unwrap().hashes.contents();
    &&& value is Some && same_item(receipt.id, value.unwrap().meta.id)
    &&& receipt.members.len() == hashes.len()
    &&& forall|i: int| #![trigger receipt.members[i]] 0 <= i < hashes.len() ==>
        receipt.members[i].hash == hashes[i]
}

/// Non-evicting park: every prior queued entry stays at its original age, and a
/// fresh age slot stores `op`.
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

/// Full-queue eviction: if queue capacity is `0`, the queue is unchanged and
/// `evicted` names the incoming item; otherwise the oldest age (`least_age`) is
/// removed, `evicted` names that oldest item, and `op` takes the fresh age.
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

/// Observable state transition of `Ledger::admit` across `Waiting`, `Evicted`,
/// and `Admitted` outcomes.
pub(crate) open spec fn ledger_outcome(
    before: &Ledger<ReceiveOptions, Queue<ItemId>>,
    after: &Ledger<ReceiveOptions, Queue<ItemId>>,
    input: Admission,
    result: Result<Received, Error>,
) -> bool {
    &&& before.history_view().admitted_hashes().subset_of(after.history_view().admitted_hashes())
    &&& after.permissions_view() == before.permissions_view()
    &&& after.receive_options_view() == before.receive_options_view()
    &&& match result {
        Ok(Received::Waiting(dependency)) =>
            after.history_view() == before.history_view()
                && parked_without_eviction(&before.queue, &after.queue, input)
                && after.queue.entries_view()[before.queue.next_age()].dependency == dependency
                && !after.history_view().admitted_hashes().contains(dependency),
        Ok(Received::Evicted { waiting, evicted }) =>
            after.history_view() == before.history_view()
                && reported_eviction(&before.queue, &after.queue, input, waiting, evicted),
        Ok(Received::Admitted { items, .. }) =>
            items.len() > 0
                && after.queue.missing_view().disjoint(after.history_view().admitted_hashes())
                && (input.driver_view().session_view().is_place()
                    || input.driver_view().session_view().is_publish()
                    ==> reports_operation(items[0], input)
                        && installed_operation(&after.history_view(), input)),
        Err(_) => true,
    }
}

/// Public out-of-core admission (`Ledger::admit_checked`, forwarded directly by
/// `Ledger::admit`).
///
/// External/resource premise `public_ingress_ready`: receiver state is valid,
/// `op` was created for this history and verified to `NeedHistory`, and graph
/// node/parent counts have finite headroom for the parked queue plus `op`.
/// `bind` is untrusted—bad bind replies return an error rather than breaking
/// safety.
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
        parent_closed(&final(ledger).history_view()),
{
    let ghost before = *ledger;
    let ghost input = op;
    let result = ledger.admit_checked(op, bind, Ghost(budget));
    proof { spec_refinement::ledger_observations(&before, ledger, input, result, budget); }
    result
}

/// Public in-memory constructor (`Document::empty_with_format`, called by
/// `Document::new` and `Replica::new`).
///
/// With **zero preconditions**, initializes an empty `Document` with valid
/// history, empty payload/staging tables, and matched staging reference counts.
pub(crate) fn new_document<C>(
    codec: C,
    format: FormatId,
    author: Author,
) -> (doc: MemoryDocument<C>)
    ensures
        valid_history(&doc.ledger_view().history_view()),
        draft_signing_ready(&doc.ledger_view().history_view()),
        parent_closed(&doc.ledger_view().history_view()),
        doc.ledger_view().author_view() == author,
        doc.stages_ready(),
        doc.payloads_view().len() == 0,
{
    let doc = MemoryDocument::empty_with_format(codec, format, author);
    proof {
        doc.representation();
        doc.ledger.representation();
        doc.ledger.author_facts();
        doc.ledger.new_queue_facts(format, author);
        doc.ledger.history.draft_admission_ready_facts();
        spec_refinement::ready_history_is_closed(&doc.ledger.history);
    }
    doc
}

/// Public in-memory wire receive (`Document::receive_checked`, forwarded
/// directly by `Document::receive` and called inside `Replica::receive`).
///
/// Runs `verify_item` -> reference-counted payload staging -> `Ledger`
/// placement/parking/drain in one step. Preserves staging invariants, grows
/// admitted hashes monotonically, leaves `History` untouched when parking or
/// evicting, and clears satisfied dependencies from the parking queue.
#[verifier::spinoff_prover]
pub(crate) fn receive_into_document<C: MemoryDecoder>(
    document: &mut MemoryDocument<C>,
    wire: &[u8],
    Ghost(budget): Ghost<DrainBudget>,
) -> (out: Result<Received, Error>)
    requires old(document).memory_ingress_ready(budget),
    ensures
        final(document).memory_receive_outcome(old(document), out, budget),
        valid_history(&final(document).ledger_view().history_view()),
        draft_signing_ready(&final(document).ledger_view().history_view()),
        parent_closed(&final(document).ledger_view().history_view()),
        old(document).ledger_view().history_view().admitted_hashes()
            .subset_of(final(document).ledger_view().history_view().admitted_hashes()),
{
    let ghost before = *document;
    let out = document.receive_checked(wire, Ghost(budget));
    proof { spec_refinement::document_receive_observations(&before, document, out, budget); }
    out
}

/// Public in-memory draft signing (`Document::sign_drafts_checked`, forwarded
/// directly by `Document::sign_drafts` and called inside `Replica::sign_drafts`).
///
/// Signs local drafts with `signer`, assembles completed certificates, drains
/// any parked network items that were waiting on those commits, and preserves
/// `valid_history`, `parent_closed`, and staging invariants.
#[verifier::spinoff_prover]
pub(crate) fn sign_document_drafts<C>(
    document: &mut MemoryDocument<C>,
    signer: &impl Signer,
    Ghost(budget): Ghost<DrainBudget>,
) -> (out: Result<Signed, Error>)
    requires old(document).memory_sign_ready(budget),
    ensures
        final(document).memory_sign_outcome(old(document), budget),
        valid_history(&final(document).ledger_view().history_view()),
        draft_signing_ready(&final(document).ledger_view().history_view()),
        parent_closed(&final(document).ledger_view().history_view()),
        old(document).ledger_view().history_view().admitted_hashes()
            .subset_of(final(document).ledger_view().history_view().admitted_hashes()),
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
//   1. Compaction never breaks sync (`retained_replay_order`): even when new
//      fragments supersede older items in the compact inventory, `History`
//      retains archived certificates so the retained set covers *exactly*
//      `admitted_hashes()` in a dependency-first replay order from empty.
//   2. Incremental cursor planning (`capture_export` = `History::export`,
//      `Ledger::export`, `Document::export`, `Replica::export`) is infallible:
//      it omits items already in `cursor` (`export_filters_cursor`), tracks
//      acknowledged slots via `ExportPlan::acknowledge` + `ExportPlan::cursor`
//      (`acknowledge_export_slot`), round-trips `ExportCursor` bytes losslessly
//      (`persist_and_restore_cursor`), and orders the emitted items so every
//      parent and fragment boundary is either already at the peer or emitted
//      earlier in the plan (`replayable_in_plan_order`).
//   3. Wire encoding & decoding (`assemble_document_export`,
//      `receive_complete_export`, `export_then_receive`): encoding a plan slot
//      via `Document::export_item` and receiving the resulting file under a
//      compatible lossless `codec_pair` (`Concatenated` is proved compatible in
//      `concatenated_codecs_compatible`) admits the exact exported commits with
//      identical authors and ordered parent lists (`contains_records`).
//   4. Multi-item delta delivery & peer convergence (`deliver_export_delta`,
//      `installed_delta_covers_snapshot`, `fixed_union_agrees`): delivering the
//      planned delta across a `Ledger` installs the sender's entire admitted
//      snapshot (`includes_admitted`), and two peers that exchange fixed
//      snapshots converge to the exact same admitted commit graph.

/// Ordered member `CommitHash`es of an `ExportItem`.
pub(crate) open spec fn hashes(item: &ExportItem) -> Seq<CommitHash> {
    item.members@.map(|_i: int, pair: (CommitHash, u64)| pair.0)
}

/// Prerequisites an `ExportItem` requires at a receiver before publication:
/// external parent hashes (for standalone commits) plus every declared
/// `boundary` hash (for fragments).
pub(crate) open spec fn item_dependencies(item: &ExportItem) -> Set<CommitHash> {
    dependency_set(external_refs(item.meta.members@), item.meta.id)
}

/// Set of commits covered by certificate `id` in `source`.
pub(crate) open spec fn certificate_members(source: &History, id: ItemId) -> Set<CommitHash> {
    source.read_state().hashes.dom().filter(|h: CommitHash|
        source.certificate_member(id, source.read_state().hashes[h]@ as int))
}

/// Theorem: compact inventory + archived bootstrap certificates cover *exactly*
/// `history.admitted_hashes()`, and admit a dependency-first sequence `order`
/// where every prerequisite of `order[i]` belongs to some earlier `order[j]`
/// (`j < i`).
#[verifier::spinoff_prover]
pub(crate) proof fn retained_replay_order(history: &History) -> (order: Seq<Arc<Certificate>>)
    requires valid_history(history),
    ensures
        order.to_set().to_iset() == history.replay_certificates(),
        forall|h: CommitHash| #[trigger] history.admitted_hashes().contains(h) ==>
            exists|i: int| 0 <= i < order.len() && certificate_members(history, order[i].id).contains(h),
        forall|i: int| #![trigger order[i]] 0 <= i < order.len() ==>
            certificate_members(history, order[i].id).subset_of(history.admitted_hashes()),
        forall|i: int, n: int| #[trigger] crate::replay_invariant::prerequisites(history, order[i].id).contains(n)
            && 0 <= i < order.len() ==> exists|j: int| 0 <= j < i && history.certificate_member(order[j].id, n),
{
    let order = history.retained_order();
    spec_refinement::retained_coverage(history, order);
    order
}

/// Open cursor-filtering contract of `History::export(cursor)`:
/// - No planned slot (`plan.added_ids()[i]`) was already in `cursor`.
/// - `plan.kept_ids()` (the already-acknowledged baseline) is a subset of `cursor`.
/// - `plan.retired_ids()` reports only `cursor` entries no longer in the
///   selected replay set.
/// - Initially zero planned slots are acknowledged, so `plan.cursor_view()`
///   starts at `plan.kept_ids()`.
pub(crate) open spec fn export_filters_cursor(cursor: &ExportCursor, plan: &ExportPlan) -> bool {
    &&& forall|i: int| #![trigger plan.added_ids()[i]] 0 <= i < plan.added_ids().len() ==>
        !cursor.items_view().contains(plan.added_ids()[i])
    &&& plan.kept_ids().subset_of(cursor.items_view())
    &&& forall|i: int| #![trigger plan.retired_ids()[i]] 0 <= i < plan.retired_ids().len() ==>
        cursor.items_view().contains(plan.retired_ids()[i])
            && !plan.kept_ids().contains(plan.retired_ids()[i])
    &&& plan.cursor_view() == plan.kept_ids()
}

/// Every dependency (external parent or fragment boundary) of `items[i]` is
/// either already admitted in `initial` or supplied by an earlier `items[j]`
/// (`0 <= j < i`).
pub(crate) open spec fn replayable_in_plan_order(initial: &History, items: Seq<ExportItem>) -> bool {
    forall|i: int, h: CommitHash| #[trigger] item_dependencies(&items[i]).contains(h)
        && 0 <= i < items.len() ==> initial.admitted_hashes().contains(h)
            || exists|j: int| 0 <= j < i && hashes(&items[j]).contains(h)
}

/// `items` is the exact sequence of `ExportItem`s reconstructed from `plan`
/// (`History::export_item(&plan, i)` for `0 <= i < plan.len()`).
pub(crate) open spec fn exact_items(
    source: &History,
    plan: &ExportPlan,
    items: Seq<ExportItem>,
) -> bool {
    &&& items.len() == plan.added_ids().len()
    &&& forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
        source.export_item_outcome(plan, i as usize, Ok(items[i]))
}

/// External cursor-soundness premise: every certificate kept from `cursor`
/// (`plan.kept_ids()`) actually has its member records admitted in `initial`.
/// (Note: for `ExportCursor::new()`, `kept_ids()` is empty, so `kept_installed`
/// holds trivially for *any* `initial`—including an empty receiver!)
pub(crate) open spec fn kept_installed(
    source: &History,
    initial: &History,
    plan: &ExportPlan,
) -> bool {
    forall|id: ItemId| #[trigger] plan.kept_ids().contains(item_view(id)) ==>
        contains_records(source, initial, certificate_members(source, id))
}

/// Public incremental export planner (`History::export`, backing
/// `Ledger::export`, `Document::export`, and `Replica::export`).
///
/// Infallibly captures a cursor-filtered `ExportPlan` whose reconstructed items
/// satisfy `replayable_in_plan_order` on top of any receiver with
/// `kept_installed`.
#[verifier::spinoff_prover]
pub(crate) fn capture_export(source: &History, cursor: &ExportCursor) -> (plan: ExportPlan)
    requires valid_history(source),
    ensures
        source.export_delta(cursor, &plan),
        source.export_plan_ready(&plan),
        export_filters_cursor(cursor, &plan),
        forall|initial: History, items: Seq<ExportItem>|
            #![trigger kept_installed(source, &initial, &plan), exact_items(source, &plan, items)]
            kept_installed(source, &initial, &plan) && exact_items(source, &plan, items) ==>
                replayable_in_plan_order(&initial, items),
{
    proof { source.attested_core_facts(); }
    let plan = source.export(cursor);
    proof {
        source.topology.established();
        spec_refinement::export_delta_filters_cursor(source, cursor, &plan);
        assert forall|initial: History, items: Seq<ExportItem>|
            #![trigger kept_installed(source, &initial, &plan), exact_items(source, &plan, items)]
            kept_installed(source, &initial, &plan) && exact_items(source, &plan, items) implies
                replayable_in_plan_order(&initial, items) by {
            export_has_incremental_order(source, &initial, cursor, &plan, items);
        }
    }
    plan
}

/// Theorem underlying [`capture_export`]: any delta plan whose kept cursor
/// certificates are installed at `initial` emits items in dependency-first
/// replay order.
#[verifier::spinoff_prover]
pub(crate) proof fn export_has_incremental_order(
    source: &History,
    initial: &History,
    cursor: &ExportCursor,
    plan: &ExportPlan,
    items: Seq<ExportItem>,
)
    requires
        source.topology.valid(),
        source.export_delta(cursor, plan),
        kept_installed(source, initial, plan),
        exact_items(source, plan, items),
    ensures replayable_in_plan_order(initial, items),
{
    replay_delta_refinement::export_delta_supplies_schedule(source, initial, cursor, plan, items);
    spec_refinement::identity_order(initial, items);
}

/// Public slot acknowledgement & cursor update (`ExportPlan::acknowledge` ->
/// `ExportPlan::cursor`, also exposed on `Document`'s `Export` wrapper).
///
/// Acknowledging `index` adds `plan.added_ids()[index]` to the next
/// `ExportCursor` without disturbing the plan's items or adding unacknowledged
/// slots. Out-of-range indices return `Error::OutOfRange` and leave `plan`
/// unchanged.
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
/// `ExportCursor::from_bytes`). Preserves the exact acknowledged `ItemId` set.
pub(crate) fn persist_and_restore_cursor(cursor: &ExportCursor) -> (restored: ExportCursor)
    ensures restored.items_view() == cursor.items_view(),
{
    crate::export_cursor_examples::restore(cursor)
}

/// Public in-memory wire item encoder (`Document::export_item_checked`,
/// forwarded by `Document::export_item` and `Export::item`).
///
/// Resolves each member's canonical payload `Bytes` in member order, encodes
/// the wire v1 header for the document's `FormatId`, and appends the body
/// produced by `source.codec.encode(...)` as the suffix after `item.header`.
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

/// Directional compatibility between a sending `Codec` and a receiving `Codec`:
/// both opt in to the lossless contract, and any body encoded by `sender` for
/// `original` metadata is recognized by `receiver` as encoding the exact same
/// canonical payloads under wire-parsed `parsed` metadata.
/// (Matching `FormatId` strings alone do *not* prove codec compatibility.)
pub(crate) open spec fn codec_pair<S: Codec, R: Codec>(sender: &S, receiver: &R) -> bool {
    &&& sender.lossless() && receiver.lossless()
    &&& forall|original: &BundleMeta, parsed: &BundleMeta, members: Seq<Seq<u8>>, bytes: Seq<u8>|
        #![trigger sender.encodes(original, members, bytes), wire_header::metadata_agrees(original, parsed)]
        members.len() == original.member_count()
            && sender.encodes(original, members, bytes)
            && wire_header::metadata_agrees(original, parsed)
            ==> receiver.encodes(parsed, members, bytes)
}

/// Theorem: Stockfoil's built-in [`Concatenated`] codec satisfies [`codec_pair`]
/// unconditionally (zero preconditions).
pub(crate) proof fn concatenated_codecs_compatible(
    sender: &Concatenated,
    receiver: &Concatenated,
)
    ensures codec_pair(sender, receiver),
{
    roundtrip_file::concatenated_pair(sender, receiver);
}

/// External sync premise: `a` and `b` agree on the causal history at and below
/// `dependencies` (unrelated concurrent branches in `a` and `b` may differ).
pub(crate) open spec fn dependency_graphs_match(
    a: &History,
    b: &History,
    dependencies: Set<CommitHash>,
) -> bool {
    &&& a.topology.valid() && b.topology.valid()
    &&& forall|h: CommitHash| #[trigger] dependencies.contains(h) ==> common(a, b, h)
    &&& forall|parent: CommitHash, child: CommitHash|
        #![trigger edge(a, parent, child)]
        #![trigger edge(b, parent, child)]
        common(a, b, child) && (placement::below(a, dependencies, child) || placement::below(b, dependencies, child))
            ==> edge(a, parent, child) == edge(b, parent, child)
}

/// Any member of `hashes` already known at `receiver` has the same author and
/// ordered parent slots as in `source` (no member needs to be known yet).
pub(crate) open spec fn matching_existing(
    source: &History,
    receiver: &History,
    hashes: Seq<CommitHash>,
) -> bool {
    forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len() && receiver.known(hashes[i]) ==>
        receiver.event_author(hashes[i]) == source.event_author(hashes[i])
            && receiver.event_parents(hashes[i]) == source.event_parents(hashes[i])
}

/// Receiver readiness to immediately admit one exported `item` (dependencies
/// already admitted with matching causal past, epoch `< u64::MAX`, finite node
/// headroom, and one bound `PayloadId` per member).
pub(crate) open spec fn destination_ready(
    source: &History,
    receiver: &History,
    item: &ExportItem,
    handles: Seq<u64>,
) -> bool {
    &&& receiver.draft_admission_ready() && receiver.epoch < u64::MAX
    &&& dependency_graphs_match(source, receiver, dependency_set(external_refs(item.meta.members@), item.meta.id))
    &&& matching_existing(source, receiver, hashes(item))
    &&& dependency_set(external_refs(item.meta.members@), item.meta.id).subset_of(receiver.admitted_hashes())
    &&& handoff_draft_headroom(receiver, item.meta.members@) && handles.len() == item.members.len()
}

/// Premise bundle for [`export_then_receive`]: valid attested plan slot,
/// canonical payloads available in `source`, matching `FormatId`, wire/reader
/// limits, and [`destination_ready`].
pub(crate) open spec fn document_round_trip_ready<S: Codec>(
    source: &MemoryDocument<S>,
    receiver: &History,
    plan: &ExportPlan,
    cursor: &ExportCursor,
    i: usize,
    expected: &FormatId,
    limits: Limits,
    handles: Seq<u64>,
) -> bool {
    &&& attested_plan(&source.ledger_view().history_view(), plan, cursor)
    &&& source.ledger_view().history_view().export_item_ready(plan, i)
    &&& source.ledger_view().receive_options_view().format.bytes_view() == expected.bytes_view()
    &&& roundtrip_file::header_arithmetic(limits)
    &&& forall|item: ExportItem| #[trigger] source.ledger_view().history_view().export_item_outcome(plan, i, Ok(item)) ==> {
        let body = canonical_payloads(selected_payloads(source.payloads_view(), item.members@));
        &&& fits_writer_counts(&item)
        &&& all_payloads_available(source.payloads_view(), item.members@)
        &&& source_payloads(&source.ledger_view().history_view(), hashes(&item), body)
        &&& export_fits(&*item.meta, limits, body)
        &&& destination_ready(&source.ledger_view().history_view(), receiver, &item, handles)
        &&& wire_header_encode::readable(&*item.meta, expected.bytes_view(), 0, limits)
    }
}

/// `receipt` reports the exact `ItemId` and ordered member hashes of `item`.
pub(crate) open spec fn receipt_matches_export(receipt: Receipt, item: &ExportItem) -> bool {
    &&& same_item(receipt.id, item.meta.id)
    &&& receipt.members.len() == item.members.len()
    &&& forall|i: int| 0 <= i < item.members.len() ==> #[trigger] receipt.members[i].hash == item.members[i].0
}

/// Wire receive of an exported `WireItem`: drives the real header parser,
/// `Codec::decode`, streaming `Verifier`, `check_placement`, and publication,
/// proving every exported commit lands in `receiver` with identical author and
/// ordered parents (`contains_records`) while preserving `valid_history` and
/// `parent_closed`.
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
        offered_by(source, plan, cursor, index, item, body, *limits),
        destination_ready(source, old(receiver), item, handles@),
        roundtrip_file::codec_file_contents(file, &*item.meta, body, expected.bytes_view(), codec),
        wire_header_encode::readable(&*item.meta, expected.bytes_view(), file.header_payload_length, *limits),
        file.bytes.len() <= limits.max_item_bytes,
        roundtrip_file::header_arithmetic(*limits),
    ensures
        receipt_matches_export(receipt, item),
        contains_records(source, final(receiver), hashes(item).to_set()),
        valid_history(final(receiver)),
        draft_signing_ready(final(receiver)),
        parent_closed(final(receiver)),
{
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
        spec_refinement::receipt_records(source, receiver, item, receipt);
        receiver.draft_admission_ready_facts();
        spec_refinement::ready_history_is_closed(receiver);
    }
    receipt
}

/// End-to-end single-item round-trip: encodes slot `index` from `source` using
/// `Document::export_item_checked` (`source.codec`) and admits the resulting
/// bytes into `receiver` using `codec`.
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
        document_round_trip_ready(source, old(receiver), plan, cursor, index, expected, *limits, handles@),
        codec_pair(&source.codec, codec),
    ensures match out {
        Some(receipt) => exists|item: ExportItem|
            source.ledger_view().history_view().export_item_outcome(plan, index, Ok(item))
                && receipt_matches_export(receipt, &item)
                && contains_records(&source.ledger_view().history_view(), final(receiver), hashes(&item).to_set()),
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

/// Finite multi-item delta delivery across `Ledger`'s queue & drain: offering
/// all items of `plan` (even if queued and drained) installs every exported
/// commit hash into `receiver.admitted_hashes()` and empties the batch from the
/// parking queue.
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
        source.topology.valid(),
        source.export_delta(cursor, plan),
        exact_items(source, plan, items),
        kept_installed(source, old(receiver), plan),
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
            hashes(&items[i]).to_set().subset_of(final(receiver).admitted_hashes())
        &&& sync_snapshot::only_batch_entries(old(queue), items) ==> final(queue).len_view() == 0
    },
{
    sync_delivery::deliver_replay_delta(
        source, cursor, plan, receiver, queue, expected, offers, bind, Ghost(budget), Ghost(items),
    )
}

/// Theorem: once every item in `plan` has its records installed at `receiver`
/// (and `kept_installed` held for `cursor`), `receiver` includes *every*
/// admitted commit of `source` with identical author and ordered parents
/// (`includes_admitted(source, receiver)`).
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
        kept_installed(source, receiver, plan),
        exact_items(source, plan, items),
        forall|i: int| #![trigger items[i]] 0 <= i < items.len() ==>
            contains_records(source, receiver, hashes(&items[i]).to_set()),
    ensures includes_admitted(source, receiver),
{
    source.attested_core_facts();
    source.admission_facts();
    replay_delta_refinement::installed_delta_includes_graph(source, receiver, cursor, plan, items);
}

/// Replica convergence theorem: if `left` and `right` have both installed fixed
/// snapshots `a` and `b` (and no extra commits), `left` and `right` have the
/// exact same admitted commit set (`a ∪ b`) and identical authors and ordered
/// parents on every admitted commit.
#[verifier::spinoff_prover]
pub(crate) proof fn fixed_union_agrees(
    a: &History,
    b: &History,
    left: &History,
    right: &History,
)
    requires
        includes_admitted(a, left),
        includes_admitted(a, right),
        includes_admitted(b, left),
        includes_admitted(b, right),
        left.admitted_hashes().subset_of(a.admitted_hashes().union(b.admitted_hashes())),
        right.admitted_hashes().subset_of(a.admitted_hashes().union(b.admitted_hashes())),
    ensures
        left.admitted_hashes() == a.admitted_hashes().union(b.admitted_hashes()),
        right.admitted_hashes() == left.admitted_hashes(),
        includes_admitted(left, right),
        includes_admitted(right, left),
{
    sync_snapshot::symmetric_snapshot_exchange(a, b, left, right);
    assert(left.admitted_hashes() =~= a.admitted_hashes().union(b.admitted_hashes()));
}

// ============================================================================
// Chapter 6: Views, Write Frontiers, Checkpoints, Materialization & Sedimentree
// ============================================================================
//
// Application guarantee:
//   1. `Follow::Signed` selects *exactly* the authenticated `admitted_hashes()`
//      (excluding unsigned local drafts).
//   2. Decentralized authorization via `WritePermissions` (`Denied`,
//      `Unbounded`, `Bounded(frontier)`) is defined purely by causal position
//      in the DAG (`authorized_past_of`): a bounded writer's commit participates
//      iff it is an ancestor-or-self of at least one `frontier` head *within*
//      the selected causal history.
//   3. `Ledger::ancestry` (`query_ancestry`) computes `causal_past_of` and
//      `authorized_past_of` via fast chain-prefix AVL clocks, returning exact
//      membership in `Ancestry::contains` and `Ancestry::participates`.
//   4. Replica-independent authorization (`selected_view_agrees`): any two
//      replicas with the same delivered commits, authors, and parent edges
//      compute the *exact* same `authorized_past_of` set for any `heads` and
//      `WritePermissions`—regardless of arrival order, compaction history, or
//      internal chain assignments.
//   5. Crash-recovery & state driving: `Checkpoint::to_bytes` / `from_bytes`
//      round-trip view/rejection/in-progress state losslessly
//      (`persist_and_restore_checkpoint`), and `Materialization::update`
//      (`update_materialization`, used by `Replica`) advances the application's
//      `Materializer` until `is_current(&ledger)` holds.
//   6. Sedimentree integration (`describe_export`, backing
//      `sedimentree::describe`): projects the exact commit head + distinct
//      external parents or fragment head + boundary + nonzero-depth checkpoints
//      into `sedimentree_core` constructors without silent truncation.

/// Reflexive causal ancestry: `ancestor` and `descendant` are known in
/// `history`, and either `ancestor == descendant` or `ancestor` is a strict
/// causal ancestor of `descendant`.
pub(crate) open spec fn ancestor_or_self(
    history: &History,
    ancestor: CommitHash,
    descendant: CommitHash,
) -> bool {
    history.known(ancestor)
        && history.known(descendant)
        && (ancestor == descendant || history.strict_ancestor(ancestor, descendant))
}

/// Every commit delivered to `history` (admitted commits and local drafts).
pub(crate) open spec fn delivered_hashes(history: &History) -> Set<CommitHash> {
    history.read_state().hashes.dom()
}

/// Inclusive causal past of `heads`: every delivered commit reachable backwards
/// along parent links from at least one commit in `heads`.
pub(crate) open spec fn causal_past_of(
    history: &History,
    heads: Seq<CommitHash>,
) -> Set<CommitHash> {
    delivered_hashes(history).filter(|h: CommitHash|
        exists|i: int| 0 <= i < heads.len() && ancestor_or_self(history, h, heads[i]))
}

/// Stockfoil's write-frontier rule for one commit inside `selected`:
/// - `Denied`: never participates.
/// - `Unbounded`: always participates.
/// - `Bounded(frontier)`: participates iff `commit` is an ancestor-or-self of
///   at least one `frontier` commit that is *itself* inside `selected`.
pub(crate) open spec fn write_permission_allows(
    history: &History,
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
                && ancestor_or_self(history, commit, frontier@[i]),
    }
}

/// Exact set of commits that participate in the view rooted at `heads` under
/// `permissions` (listed authors use their own rule; unlisted authors use
/// `permissions.unlisted()`).
pub(crate) open spec fn authorized_past_of(
    history: &History,
    heads: Seq<CommitHash>,
    permissions: &WritePermissions,
) -> Set<CommitHash> {
    let selected = causal_past_of(history, heads);
    selected.filter(|h: CommitHash|
        write_permission_allows(history, selected, permissions.rule(history.event_author(h)), h))
}

/// Public signed-view selection (`Ledger::view(&Follow::Signed)`).
///
/// Proves that `Follow::Signed` selects *exactly* `admitted_hashes()` (no
/// unsigned local drafts can leak into a signed view).
pub(crate) fn signed_view<O, Q>(ledger: &Ledger<O, Q>) -> (view: ViewPoint)
    requires valid_history(&ledger.history_view()),
    ensures
        causal_past_of(&ledger.history_view(), view.heads_view())
            == ledger.history_view().admitted_hashes(),
        ledger.history_view().causal_from(view.heads_view())
            == ledger.history_view().admitted_hashes(),
{
    proof { ledger.history_view().attested_core_facts(); }
    let view = ledger.view(&Follow::Signed);
    proof {
        spec_refinement::signed_view_matches_causal_past(&ledger.history_view(), view.heads_view());
    }
    view
}

/// Public historical ancestry & permission query (`Ledger::ancestry` ->
/// `Ancestry::contains` & `Ancestry::participates`).
///
/// Rejects with `Error::UnknownCommit` if any requested head is unknown;
/// otherwise returns the exact `causal_past_of` and `authorized_past_of`
/// membership for any `query` commit.
#[verifier::spinoff_prover]
pub(crate) fn query_ancestry<O, Q>(
    ledger: &Ledger<O, Q>,
    heads: &[CommitHash],
    query: &CommitHash,
) -> (out: Result<(Ancestry, bool, bool), Error>)
    requires valid_history(&ledger.history_view()),
    ensures match out {
        Ok((saved, in_causal, in_authorized)) => {
            &&& forall|i: int| 0 <= i < heads@.len() ==> ledger.history_view().known(heads@[i])
            &&& in_causal == causal_past_of(&ledger.history_view(), heads@).contains(*query)
            &&& in_authorized
                == authorized_past_of(&ledger.history_view(), heads@, &ledger.permissions_view())
                    .contains(*query)
            &&& saved.causal() == causal_past_of(&ledger.history_view(), heads@)
            &&& saved.authorized()
                == authorized_past_of(&ledger.history_view(), heads@, &ledger.permissions_view())
        },
        Err(Error::UnknownCommit(h)) => heads@.contains(h) && !ledger.history_view().known(h),
        Err(_) => false,
    },
{
    let saved = ledger.ancestry(heads)?;
    let history = ledger.history();
    let in_causal = saved.contains(history, query).unwrap();
    let in_authorized = saved.participates(history, query).unwrap();
    proof {
        ledger.history_view().attested_core_facts();
        ledger.history_view().admission_facts();
        spec_refinement::ancestry_matches_open_specs(
            &ledger.history_view(),
            heads@,
            &ledger.permissions_view(),
        );
    }
    Ok((saved, in_causal, in_authorized))
}

/// Theorem: replica-independent authorization. Any two histories `a` and `b`
/// with the same known commits, authors, and parent edges produce the *exact*
/// same `authorized_past_of` set for any `heads` and `WritePermissions`—even if
/// commits arrived in different orders, were compacted differently, or occupy
/// different internal chains.
#[verifier::spinoff_prover]
pub(crate) proof fn selected_view_agrees(
    a: &History,
    b: &History,
    heads: Seq<CommitHash>,
    permissions: &WritePermissions,
)
    requires
        history_equivalence::equivalent(a, b),
        forall|h: CommitHash| #[trigger] heads.contains(h) ==> a.known(h),
    ensures
        authorized_past_of(a, heads, permissions) == authorized_past_of(b, heads, permissions),
        a.authorized_from(heads, permissions) == b.authorized_from(heads, permissions),
{
    a.representation();
    b.representation();
    assert forall|i: int| 0 <= i < heads.len() implies a.topology.hashes().contains_key(heads[i])
        && a.known(heads[i]) && b.known(heads[i]) by {
        heads.lemma_index_contains(i);
        assert(a.known(heads[i]));
        assert(a.read_state().hashes.dom().contains(heads[i]));
        assert(b.read_state().hashes.dom().contains(heads[i]));
    }
    history_equivalence::authorized(a, b, heads, permissions);
    spec_refinement::ancestry_matches_open_specs(a, heads, permissions);
    spec_refinement::ancestry_matches_open_specs(b, heads, permissions);
}

/// Public crash-recovery checkpoint round-trip (`Checkpoint::to_bytes` ->
/// `Checkpoint::from_bytes`).
///
/// Preserves the exact `Follow` rule, completed cursor (delivery heads, view
/// heads, and permission snapshot), permanent payload rejections, and any
/// mid-traversal `InProgress` cursor (`Checkpoint::same`).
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
///
/// Steps `state` through canonical ancestor-first `Event` batches until
/// `working.current(&document.ledger_view())` (checked at runtime by
/// `Materialization::is_current`) holds, preserving the configured `Follow`
/// rule and reporting exact `heads_before` and `heads_after`.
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
///
/// Proves Stockfoil's constructor inputs for `sedimentree_core`:
/// - Standalone commits project their exact `head` hash and deduplicated
///   external parents.
/// - Fragments project their exact `head` hash, declared `boundary` hashes, and
///   nonzero-depth internal `checkpoints`.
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
        source.topology.valid(),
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
    crate::sedimentree_export::project_attested_item(source, plan, cursor, index, item, checkpoints)
}

} // verus!
