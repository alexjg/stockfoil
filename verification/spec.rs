//! # Stockfoil Standalone Formal Specification
//!
//! This module is the **implementation-independent mathematical specification**
//! of Stockfoil's authenticated commit graph, bundle verification, canonical
//! fragment placement, out-of-order dependency parking, incremental cursor
//! replay, and write-frontier authorization.
//!
//! **Zero implementation coupling:** This file imports *nothing* from
//! Stockfoil's implementation—only `vstd` and the four SHA-256-pinned primitive
//! symbols (`Author([u8; 32])`, `CommitHash([u8; 32])`, `blake3_boundary::digest`,
//! and `ed25519_boundary::{valid_public_key, valid_signature}`). That boundary
//! is enforced automatically by `verification/check_trusted.py`.
//!
//! How this specification connects to the real Rust crate:
//! - **[`spec.rs`]** *(this file)*: Pure mathematical domain types, transition
//!   relations, and protocol theorems—readable end-to-end without opening any
//!   implementation file.
//! - **[`api_contracts.rs`](api_contracts.rs)**: Thin executable refinement
//!   contracts proving that Stockfoil's public Rust methods (`History`,
//!   `Ledger`, `Document`, `Admission`, `ExportPlan`, `ExportCursor`,
//!   `Ancestry`, `Checkpoint`, `Materialization`, `Concatenated`,
//!   `sedimentree::describe`) refine the definitions in this file.
//! - **[`spec_refinement.rs`](spec_refinement.rs)**: Internal Verus
//!   bridging proofs (zero trusted escapes).
//! - **`verification/GUIDE.md`**: Walkthrough of application guarantees, public
//!   API coverage, the 65-contract Trusted Computing Base, and red-team checks.

use crate::{
    author::Author,
    trusted::blake3_boundary,
    commit_hash::CommitHash,
    trusted::ed25519_boundary,
};
use vstd::prelude::*;

verus! {

// ============================================================================
// Chapter 1: Commit Graph State (`AbstractHistory`), Causal Paths & Closure
// ============================================================================
//
// A replica's observable commit graph has two components:
//   - `commits`: every delivered commit mapped to its `CommitRecord`
//     (`Author` + ordered `parents` with duplicates preserved, because parent
//     order and multiplicity both affect `CommitHash`).
//   - `admitted`: the subset of `commits` admitted via verified cryptographic
//     certificates. Unsigned local drafts live in `commits` outside `admitted`
//     until signed.

/// Observable metadata of one commit in the graph.
pub struct CommitRecord {
    pub author: Author,
    /// Ordered parent hashes, preserving order and repeated parent slots.
    pub parents: Seq<CommitHash>,
}

/// Implementation-independent state of a Stockfoil commit history.
pub struct AbstractHistory {
    /// All delivered commits (both admitted commits and unsigned local drafts).
    pub commits: Map<CommitHash, CommitRecord>,
    /// Subset of `commits.dom()` that has been cryptographically admitted.
    pub admitted: Set<CommitHash>,
}

/// Initial empty history (`commits = ∅`, `admitted = ∅`).
pub open spec fn empty_abstract_history() -> AbstractHistory {
    AbstractHistory {
        commits: Map::empty(),
        admitted: Set::empty(),
    }
}

/// Every commit in `commits` is admitted in `receiver` with the exact same
/// `CommitRecord { author, parents }` as in `source`.
pub open spec fn contains_records(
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
pub open spec fn includes_admitted(
    source: AbstractHistory,
    receiver: AbstractHistory,
) -> bool {
    contains_records(source, receiver, source.admitted)
}

/// Causal completeness of admitted history: every parent slot of every admitted
/// commit is itself in `m.admitted`.
pub open spec fn parent_closed(m: AbstractHistory) -> bool {
    forall|child: CommitHash, i: int|
        m.admitted.contains(child)
            && m.commits.contains_key(child)
            && 0 <= i < m.commits[child].parents.len()
            ==> m.admitted.contains(#[trigger] m.commits[child].parents[i])
}

/// Monotonic graph growth: delivered commits never disappear or change their
/// `CommitRecord { author, parents }`, and `admitted` only grows.
pub open spec fn history_extends(
    before: AbstractHistory,
    after: AbstractHistory,
) -> bool {
    &&& forall|h: CommitHash| #[trigger] before.commits.contains_key(h) ==>
        after.commits.contains_key(h) && after.commits[h] == before.commits[h]
    &&& before.admitted.subset_of(after.admitted)
}

/// A non-empty chain `path[0] -> path[1] -> ... -> path.last()` of delivered
/// commits in `m`, where each `path[k]` is a recorded parent of `path[k + 1]`.
pub open spec fn valid_causal_path(m: AbstractHistory, path: Seq<CommitHash>) -> bool {
    &&& path.len() >= 1
    &&& forall|k: int| 0 <= k < path.len() ==> #[trigger] m.commits.contains_key(path[k])
    &&& forall|k: int| 0 <= k < path.len() - 1 ==>
        #[trigger] m.commits[path[k + 1]].parents.contains(path[k])
}

/// Reflexive causal reachability in `m`: `ancestor` reaches `descendant` along
/// zero or more parent links.
pub open spec fn reaches_in(
    m: AbstractHistory,
    ancestor: CommitHash,
    descendant: CommitHash,
) -> bool {
    exists|path: Seq<CommitHash>|
        valid_causal_path(m, path) && path[0] == ancestor && path.last() == descendant
}

/// Any known commit reaches itself via a single-element path `[h]`.
pub proof fn reaches_in_reflexive(m: AbstractHistory, h: CommitHash)
    requires m.commits.contains_key(h),
    ensures reaches_in(m, h, h),
{
    let path = seq![h];
    assert(valid_causal_path(m, path) && path[0] == h && path.last() == h);
}

// ============================================================================
// Chapter 2: Cryptographic Commit Identity, Local Drafts, and Signing
// ============================================================================
//
// Wire v1 commit identity hashes:
//   1. The parent count encoded in bijou64 (1 to 9 bytes, prefix-varint),
//   2. The concatenated 32-byte parent `CommitHash`es in exact order,
//   3. The 32-byte `Author` Ed25519 public key, and
//   4. The 32-byte BLAKE3 digest of the canonical payload bytes.

/// Byte-length tier (`0..=8`) of bijou64 unsigned integer encoding.
pub open spec fn bijou64_tier(n: u64) -> usize {
    if n < 248 { 0 } else if n < 504 { 1 } else if n < 66040 { 2 }
    else if n < 16843256 { 3 } else if n < 4311810552 { 4 }
    else if n < 1103823438328 { 5 } else if n < 282578800148984 { 6 }
    else if n < 72340172838076920 { 7 } else { 8 }
}

/// Tier base offset of bijou64 unsigned integer encoding.
pub open spec fn bijou64_offset(t: usize) -> u64 {
    match t {
        0 => 0,
        1 => 248,
        2 => 504,
        3 => 66040,
        4 => 16843256,
        5 => 4311810552,
        6 => 1103823438328,
        7 => 282578800148984,
        _ => 72340172838076920,
    }
}

/// Canonical bijou64 encoding of a `u64` parent count (`1..=9` bytes).
pub open spec fn bijou64_encode(n: u64) -> Seq<u8> {
    if n < 248 {
        seq![n as u8]
    } else {
        Seq::new((bijou64_tier(n) + 1) as nat, |i: int|
            if i == 0 {
                (247 + bijou64_tier(n)) as u8
            } else {
                (((n - bijou64_offset(bijou64_tier(n))) as u64)
                    >> ((bijou64_tier(n) as int - i) * 8) as u64) as u8
            })
    }
}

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
pub(crate) open spec fn v1_commit_hash(
    author: Author,
    parents: Seq<CommitHash>,
    payload: Seq<u8>,
) -> CommitHash {
    CommitHash(blake3_boundary::digest(
        bijou64_encode(parents.len() as u64)
            + parent_hash_bytes(parents)
            + author.0@
            + blake3_boundary::digest(payload)@,
    ))
}

/// Strict Ed25519 signature acceptance over a 32-byte `Author` public key, raw
/// 32-byte `CommitHash` message, and 64-byte signature.
pub(crate) open spec fn ed25519_signature_accepted(
    author: Author,
    hash: CommitHash,
    signature: [u8; 64],
) -> bool {
    ed25519_boundary::valid_public_key(author.0)
        && ed25519_boundary::valid_signature(author.0, hash.0@, signature)
}

/// State transition of delivering an unsigned local draft:
/// - If `hash` is already in `before.commits`, `after == before` (known commit
///   records are immutable).
/// - Otherwise `after.commits == before.commits.insert(hash, record)` and
///   `after.admitted == before.admitted`.
pub open spec fn draft_record_inserted(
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

/// State transition of local signature attachment: delivered `commits` are
/// unchanged, `admitted` grows monotonically, and `parent_closed` holds.
pub open spec fn local_sign_step(
    before: AbstractHistory,
    after: AbstractHistory,
) -> bool {
    &&& after.commits == before.commits
    &&& before.admitted.subset_of(after.admitted)
    &&& parent_closed(after)
}

/// Pure specification theorem: inserting an unsigned local draft into a
/// `parent_closed` history always preserves `history_extends` and
/// `parent_closed`.
pub proof fn draft_insert_preserves_parent_closed(
    before: AbstractHistory,
    after: AbstractHistory,
    hash: CommitHash,
    record: CommitRecord,
)
    requires
        before.admitted.subset_of(before.commits.dom()),
        parent_closed(before),
        draft_record_inserted(before, after, hash, record),
    ensures
        history_extends(before, after),
        after.admitted.subset_of(after.commits.dom()),
        parent_closed(after),
{
    assert forall|child: CommitHash, i: int|
        after.admitted.contains(child)
            && after.commits.contains_key(child)
            && 0 <= i < after.commits[child].parents.len()
            implies after.admitted.contains(#[trigger] after.commits[child].parents[i]) by {
        assert(before.admitted.contains(child));
        assert(before.commits.contains_key(child));
        if !before.commits.contains_key(hash) {
            assert(child != hash);
        }
        assert(after.commits[child] == before.commits[child]);
    }
}

// ============================================================================
// Chapter 3: Wire Bundles (`AbstractBundle`), Authentication & Placement
// ============================================================================
//
// A wire item is either a 1-commit standalone `Commit(hash)` or a multi-commit
// compacted `Fragment { head, boundary }`.
//   - Transitive authentication (`bytes_authenticate`): every member's hash
//     equals `v1_commit_hash` over its author, resolved ordered parents, and
//     canonical payload bytes; every signature row passes Ed25519; and every
//     member `i` reaches—via an explicit increasing `Seq<int>` chain of
//     in-bundle parent links—at least one signature by `members[i].author`.
//   - Canonical placement (`bundle_ready_to_admit`): already-known members
//     match `m.commits`, all external parents and boundaries are in
//     `m.admitted`, and fragment `boundary` equals `canonical_fragment_boundary`
//     (first causal stops of leading-zero byte depth `>= commit_depth(head)`).

/// Identity of an exported or received wire item.
pub enum AbstractItemId {
    Commit(CommitHash),
    Fragment {
        head: CommitHash,
        boundary: Set<CommitHash>,
    },
}

/// Parent reference inside a wire bundle's member list.
pub enum AbstractParentRef {
    /// Index of an earlier member (`0 <= index < current_member`) in the bundle.
    Member(nat),
    /// Hash of a commit outside the bundle.
    External(CommitHash),
}

/// Author and ordered parent links of one bundle member.
pub struct AbstractMember {
    pub author: Author,
    pub parents: Seq<AbstractParentRef>,
}

/// One Ed25519 signature row attached to a wire bundle.
pub struct AbstractSignature {
    pub author: Author,
    pub member: nat,
    pub signature: [u8; 64],
}

/// Mathematical representation of a decoded wire bundle and its member hashes.
pub struct AbstractBundle {
    pub id: AbstractItemId,
    pub members: Seq<AbstractMember>,
    pub evidence: Seq<AbstractSignature>,
    pub hashes: Seq<CommitHash>,
}

/// Resolve one `AbstractParentRef` against earlier member hashes in the bundle.
pub open spec fn resolve_parent_ref(
    earlier_hashes: Seq<CommitHash>,
    parent: AbstractParentRef,
) -> CommitHash {
    match parent {
        AbstractParentRef::Member(i) => earlier_hashes[i as int],
        AbstractParentRef::External(h) => h,
    }
}

/// Ordered resolved parent `CommitHash`es of `member` (preserving order and
/// duplicates).
pub open spec fn resolve_member_parents(
    earlier_hashes: Seq<CommitHash>,
    member: AbstractMember,
) -> Seq<CommitHash> {
    member.parents.map(|_j: int, p: AbstractParentRef| resolve_parent_ref(earlier_hashes, p))
}

/// Every internal `Member(p)` reference points strictly earlier (`p < i`).
pub open spec fn bundle_links_valid(members: Seq<AbstractMember>) -> bool {
    forall|i: int, j: int| #![trigger members[i].parents[j]]
        0 <= i < members.len() && 0 <= j < members[i].parents.len() ==>
            match members[i].parents[j] {
                AbstractParentRef::Member(p) => (p as int) < i,
                AbstractParentRef::External(_) => true,
            }
}

/// A strictly increasing chain of member indices `path[0] < path[1] < ... < path.last()`
/// inside `members`, where each `members[path[k + 1]].parents` directly lists
/// `AbstractParentRef::Member(path[k])`.
pub open spec fn valid_in_bundle_path(members: Seq<AbstractMember>, path: Seq<int>) -> bool {
    &&& path.len() >= 1
    &&& forall|k: int| 0 <= k < path.len() ==> 0 <= #[trigger] path[k] < members.len()
    &&& forall|k: int| #![trigger path[k], path[k + 1]] 0 <= k < path.len() - 1 ==>
        path[k] < path[k + 1]
            && members[path[k + 1]].parents.contains(AbstractParentRef::Member(path[k] as nat))
}

/// Reflexive-transitive in-bundle causal reachability (a 1-element path `[i]`
/// witnesses every valid member reaching itself).
pub open spec fn in_bundle_reaches(
    members: Seq<AbstractMember>,
    ancestor: int,
    descendant: int,
) -> bool {
    exists|path: Seq<int>|
        valid_in_bundle_path(members, path) && path[0] == ancestor && path.last() == descendant
}

/// Checked one-step characterization of [`in_bundle_reaches`].
#[verifier::spinoff_prover]
pub proof fn in_bundle_reaches_step(
    members: Seq<AbstractMember>,
    ancestor: int,
    descendant: int,
)
    requires 0 <= descendant < members.len(),
    ensures in_bundle_reaches(members, ancestor, descendant) == (
        (0 <= ancestor < members.len() && ancestor == descendant)
            || exists|p: int| 0 <= p < descendant
                && #[trigger] members[descendant].parents.contains(AbstractParentRef::Member(p as nat))
                && in_bundle_reaches(members, ancestor, p)
    ),
{
    if in_bundle_reaches(members, ancestor, descendant) {
        let path = choose|path: Seq<int>|
            valid_in_bundle_path(members, path) && path[0] == ancestor && path.last() == descendant;
        assert(0 <= path[0] < members.len());
        if path.len() == 1 {
            assert(path[0] == path.last());
        } else {
            let prefix = path.drop_last();
            let last_k = path.len() - 2;
            let p = prefix.last();
            assert(p == path[last_k]);
            assert(path[last_k + 1] == descendant);
            assert(0 <= path[last_k] < members.len());
            assert(path[last_k] < path[last_k + 1]);
            assert(0 <= p < descendant);
            assert(members[descendant].parents.contains(AbstractParentRef::Member(p as nat)));
            assert forall|k: int| 0 <= k < prefix.len() implies 0 <= #[trigger] prefix[k] < members.len() by {
                assert(prefix[k] == path[k]);
            }
            assert forall|k: int| #![trigger prefix[k], prefix[k + 1]] 0 <= k < prefix.len() - 1 implies
                prefix[k] < prefix[k + 1]
                    && members[prefix[k + 1]].parents.contains(AbstractParentRef::Member(prefix[k] as nat)) by {
                assert(prefix[k] == path[k] && prefix[k + 1] == path[k + 1]);
            }
            assert(valid_in_bundle_path(members, prefix) && prefix[0] == ancestor && prefix.last() == p);
            assert(in_bundle_reaches(members, ancestor, p));
        }
    }
    if 0 <= ancestor < members.len() && ancestor == descendant {
        let path = seq![ancestor];
        assert(valid_in_bundle_path(members, path) && path[0] == ancestor && path.last() == descendant);
    } else if exists|p: int| 0 <= p < descendant
        && #[trigger] members[descendant].parents.contains(AbstractParentRef::Member(p as nat))
        && in_bundle_reaches(members, ancestor, p)
    {
        let p = choose|p: int| 0 <= p < descendant
            && #[trigger] members[descendant].parents.contains(AbstractParentRef::Member(p as nat))
            && in_bundle_reaches(members, ancestor, p);
        let prefix = choose|prefix: Seq<int>|
            valid_in_bundle_path(members, prefix) && prefix[0] == ancestor && prefix.last() == p;
        let path = prefix.push(descendant);
        assert forall|k: int| 0 <= k < path.len() implies 0 <= #[trigger] path[k] < members.len() by {
            if k < prefix.len() { assert(path[k] == prefix[k]); } else { assert(path[k] == descendant); }
        }
        assert forall|k: int| #![trigger path[k], path[k + 1]] 0 <= k < path.len() - 1 implies
            path[k] < path[k + 1]
                && members[path[k + 1]].parents.contains(AbstractParentRef::Member(path[k] as nat)) by {
            if k < prefix.len() - 1 {
                assert(path[k] == prefix[k] && path[k + 1] == prefix[k + 1]);
            } else {
                assert(k == prefix.len() - 1);
                assert(prefix[k] == p);
                assert(path[k] == p && path[k + 1] == descendant);
            }
        }
        assert(valid_in_bundle_path(members, path) && path[0] == ancestor && path.last() == descendant);
    }
}

/// Member `i` reaches at least one evidence signature by `members[i].author`.
pub open spec fn member_covered_by_evidence(
    members: Seq<AbstractMember>,
    evidence: Seq<AbstractSignature>,
    i: int,
) -> bool {
    exists|r: int| #![trigger evidence[r]] 0 <= r < evidence.len()
        && evidence[r].author == members[i].author
        && in_bundle_reaches(members, i, evidence[r].member as int)
}

/// Transitive same-author Ed25519 signature coverage across `bundle`.
pub(crate) open spec fn signatures_cover_members(bundle: AbstractBundle) -> bool {
    &&& forall|r: int| #![trigger bundle.evidence[r]] 0 <= r < bundle.evidence.len() ==>
        bundle.evidence[r].member < bundle.hashes.len()
            && ed25519_signature_accepted(
                bundle.evidence[r].author,
                bundle.hashes[bundle.evidence[r].member as int],
                bundle.evidence[r].signature,
            )
    &&& forall|i: int| 0 <= i < bundle.members.len() ==>
        #[trigger] member_covered_by_evidence(bundle.members, bundle.evidence, i)
}

/// Full byte-level authentication of `bundle` against decoded `payloads`.
pub(crate) open spec fn bytes_authenticate(bundle: AbstractBundle, payloads: Seq<Seq<u8>>) -> bool {
    &&& bundle.hashes.len() == bundle.members.len() == payloads.len()
    &&& bundle_links_valid(bundle.members)
    &&& bundle.hashes.no_duplicates()
    &&& forall|i: int| #![trigger bundle.hashes[i]] 0 <= i < bundle.hashes.len() ==>
        bundle.hashes[i] == v1_commit_hash(
            bundle.members[i].author,
            resolve_member_parents(bundle.hashes.take(i), bundle.members[i]),
            payloads[i],
        )
    &&& signatures_cover_members(bundle)
}

/// External `CommitHash` parents referenced in `parents[..n]`.
pub open spec fn row_external_parents(parents: Seq<AbstractParentRef>, n: nat) -> Set<CommitHash>
    recommends n <= parents.len(),
    decreases n,
{
    if n == 0 {
        Set::empty()
    } else {
        let prev = row_external_parents(parents, (n - 1) as nat);
        match parents[n - 1] {
            AbstractParentRef::External(h) => prev.insert(h),
            AbstractParentRef::Member(_) => prev,
        }
    }
}

/// External `CommitHash` parents referenced in `members[..n]`.
pub open spec fn prefix_external_parents(members: Seq<AbstractMember>, n: nat) -> Set<CommitHash>
    recommends n <= members.len(),
    decreases n,
{
    if n == 0 {
        Set::empty()
    } else {
        prefix_external_parents(members, (n - 1) as nat).union(
            row_external_parents(members[n - 1].parents, members[n - 1].parents.len()),
        )
    }
}

/// All external `CommitHash` parent references across `members`.
pub open spec fn bundle_external_parents(members: Seq<AbstractMember>) -> Set<CommitHash> {
    prefix_external_parents(members, members.len())
}

/// All prerequisites (`external` parents plus any declared fragment `boundary`)
/// that must already be admitted before `bundle` can be published.
pub open spec fn bundle_dependencies(bundle: AbstractBundle) -> Set<CommitHash> {
    let external = bundle_external_parents(bundle.members);
    match bundle.id {
        AbstractItemId::Commit(_) => external,
        AbstractItemId::Fragment { boundary, .. } => external.union(boundary),
    }
}

/// Leading-zero byte count (`0..=32`) of a 32-byte `CommitHash`, defining its
/// Sedimentree compaction stratum depth.
pub(crate) open spec fn commit_depth(hash: CommitHash) -> nat {
    if exists|i: int| 0 <= i < 32 && hash.0@[i] != 0 {
        choose|i: nat| i < 32 && hash.0@[i as int] != 0 && forall|j: int| 0 <= j < i ==> hash.0@[j] == 0
    } else {
        32
    }
}

/// Inclusive causal past of `boundary` in `m`: `commit` reaches some `b ∈ boundary`.
pub(crate) open spec fn at_or_below_boundary(
    m: AbstractHistory,
    boundary: Set<CommitHash>,
    commit: CommitHash,
) -> bool {
    exists|b: CommitHash| #[trigger] boundary.contains(b) && reaches_in(m, commit, b)
}

/// A causal path `stop = path[0] -> ... -> path.last()` in `m` where `stop` has
/// `commit_depth >= level` and no later commit on the path (`k >= 1`) had
/// `commit_depth >= level`.
pub(crate) open spec fn unblocked_path_to_stop(
    m: AbstractHistory,
    level: nat,
    path: Seq<CommitHash>,
) -> bool {
    &&& valid_causal_path(m, path)
    &&& commit_depth(path[0]) >= level
    &&& forall|k: int| 1 <= k < path.len() ==> commit_depth(#[trigger] path[k]) < level
}

/// Canonical §7.2 fragment boundary on `AbstractHistory`: the first commits of
/// depth `>= level` encountered walking back from `external` along parent links.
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

/// Canonical §7.2 fragment placement of `bundle` against `m: AbstractHistory`.
pub(crate) open spec fn fragment_fits_history(m: AbstractHistory, bundle: AbstractBundle) -> bool {
    match bundle.id {
        AbstractItemId::Commit(_) => true,
        AbstractItemId::Fragment { head, boundary } => {
            let external = bundle_external_parents(bundle.members);
            let level = commit_depth(head);
            &&& forall|h: CommitHash| boundary.contains(h) ==> m.commits.contains_key(h)
            &&& forall|i: int| 0 <= i < bundle.hashes.len() ==> !at_or_below_boundary(m, boundary, bundle.hashes[i])
            &&& forall|h: CommitHash| external.contains(h) ==> at_or_below_boundary(m, boundary, h)
            &&& canonical_fragment_boundary(m, external, level) == boundary
        },
    }
}

/// Known-commit non-equivocation: any member hash already in `m.commits` has
/// the exact `CommitRecord { author, parents }` carried by `bundle`.
pub open spec fn existing_members_match(m: AbstractHistory, bundle: AbstractBundle) -> bool {
    &&& bundle.hashes.len() == bundle.members.len()
    &&& bundle_links_valid(bundle.members)
    &&& forall|i: int| #![trigger bundle.hashes[i]] 0 <= i < bundle.hashes.len()
        && m.commits.contains_key(bundle.hashes[i]) ==>
            m.commits[bundle.hashes[i]] == CommitRecord {
                author: bundle.members[i].author,
                parents: resolve_member_parents(bundle.hashes.take(i), bundle.members[i]),
            }
}

/// Exact readiness condition for admitting `bundle` into `m: AbstractHistory`.
pub(crate) open spec fn bundle_ready_to_admit(m: AbstractHistory, bundle: AbstractBundle) -> bool {
    &&& existing_members_match(m, bundle)
    &&& bundle_dependencies(bundle).subset_of(m.admitted)
    &&& fragment_fits_history(m, bundle)
}

// ============================================================================
// Chapter 4: Out-of-Order Queue (`AbstractQueue`), Parking, Eviction & Admit
// ============================================================================

/// One entry waiting in an `AbstractQueue`.
pub struct AbstractParkedEntry {
    pub item_id: AbstractItemId,
    pub bundle: Option<AbstractBundle>,
    pub dependency: CommitHash,
}

/// Bounded FIFO dependency parking queue.
pub struct AbstractQueue {
    pub capacity: nat,
    pub next_age: u64,
    pub entries: Map<u64, AbstractParkedEntry>,
}

/// Observable outcome of offering a verified bundle to a replica.
pub enum AbstractReceiveOutcome {
    Waiting { dependency: CommitHash },
    Evicted { waiting: CommitHash, evicted: AbstractItemId },
    Admitted {
        primary_id: AbstractItemId,
        primary_hashes: Seq<CommitHash>,
        published_incoming: bool,
    },
}

/// Write-side installation of `bundle` into `m: AbstractHistory`: every member
/// `bundle.hashes[i]` is in `m.admitted` with its exact verified `CommitRecord`.
pub open spec fn bundle_records_installed(m: AbstractHistory, bundle: AbstractBundle) -> bool {
    &&& bundle.hashes.len() == bundle.members.len()
    &&& forall|i: int| #![trigger bundle.hashes[i]] 0 <= i < bundle.hashes.len() ==>
        m.admitted.contains(bundle.hashes[i])
            && m.commits.contains_key(bundle.hashes[i])
            && m.commits[bundle.hashes[i]] == CommitRecord {
                author: bundle.members[i].author,
                parents: resolve_member_parents(bundle.hashes.take(i), bundle.members[i]),
            }
}

/// Non-evicting park transition on `AbstractQueue`.
pub open spec fn parked_without_eviction(
    before: AbstractQueue,
    after: AbstractQueue,
    bundle: AbstractBundle,
    dependency: CommitHash,
) -> bool {
    let age = before.next_age;
    &&& !before.entries.contains_key(age) && after.entries.contains_key(age)
    &&& after.entries.dom() == before.entries.dom().insert(age)
    &&& after.entries[age].bundle == Some(bundle)
    &&& after.entries[age].dependency == dependency
    &&& forall|a: u64| #[trigger] before.entries.contains_key(a) ==> after.entries[a] == before.entries[a]
}

/// `dropped` is the smallest age in `ages`.
pub open spec fn oldest_age_in(ages: Set<u64>, dropped: u64) -> bool {
    ages.contains(dropped) && forall|a: u64| ages.contains(a) ==> dropped <= a
}

/// Full-queue eviction transition on `AbstractQueue`.
pub open spec fn reported_eviction(
    before: AbstractQueue,
    after: AbstractQueue,
    bundle: AbstractBundle,
    waiting: CommitHash,
    evicted: AbstractItemId,
) -> bool {
    &&& before.entries.dom().len() == before.capacity
    &&& if before.capacity == 0 {
        after == before && evicted == bundle.id
    } else {
        exists|dropped: u64|
            oldest_age_in(before.entries.dom(), dropped)
                && before.entries[dropped].item_id == evicted
                && after.entries.dom() == before.entries.dom().remove(dropped).insert(before.next_age)
                && after.entries[before.next_age].bundle == Some(bundle)
                && after.entries[before.next_age].dependency == waiting
    }
}

/// Combined `(AbstractHistory, AbstractQueue)` step for offering a verified
/// `incoming` bundle.
pub open spec fn ledger_receive_step(
    before_m: AbstractHistory,
    before_q: AbstractQueue,
    incoming: Option<AbstractBundle>,
    after_m: AbstractHistory,
    after_q: AbstractQueue,
    outcome: AbstractReceiveOutcome,
) -> bool {
    &&& history_extends(before_m, after_m)
    &&& parent_closed(after_m)
    &&& match outcome {
        AbstractReceiveOutcome::Waiting { dependency } =>
            incoming is Some
                && after_m == before_m
                && !after_m.admitted.contains(dependency)
                && parked_without_eviction(before_q, after_q, incoming.unwrap(), dependency),
        AbstractReceiveOutcome::Evicted { waiting, evicted } =>
            incoming is Some
                && after_m == before_m
                && !after_m.admitted.contains(waiting)
                && reported_eviction(before_q, after_q, incoming.unwrap(), waiting, evicted),
        AbstractReceiveOutcome::Admitted { primary_id, primary_hashes, published_incoming } =>
            (forall|a: u64| #[trigger] after_q.entries.contains_key(a) ==>
                !after_m.admitted.contains(after_q.entries[a].dependency))
                && (published_incoming ==> incoming is Some
                    && primary_id == incoming.unwrap().id
                    && primary_hashes == incoming.unwrap().hashes
                    && bundle_records_installed(after_m, incoming.unwrap())),
    }
}

// ============================================================================
// Chapter 5: Compaction-Safe Replay, Incremental Export Deltas & Convergence
// ============================================================================

/// Prerequisites of a certificate covering `members` in `m: AbstractHistory`:
/// every parent outside `members` of any commit in `members`, plus (for
/// fragments) every declared `boundary` hash.
pub open spec fn certificate_prerequisites(
    m: AbstractHistory,
    members: Set<CommitHash>,
    id: AbstractItemId,
) -> Set<CommitHash> {
    let external = m.commits.dom().filter(|p: CommitHash|
        !members.contains(p)
            && exists|c: CommitHash| #[trigger] members.contains(c)
                && m.commits.contains_key(c)
                && m.commits[c].parents.contains(p));
    match id {
        AbstractItemId::Commit(_) => external,
        AbstractItemId::Fragment { boundary, .. } => external.union(boundary),
    }
}

/// A sequence of retained certificates `(cert_ids[i], cert_members[i])` covers
/// *exactly* `m.admitted` and is ordered so every prerequisite of certificate
/// `i` belongs to an earlier certificate `j < i`.
pub open spec fn retained_certificates_replayable(
    m: AbstractHistory,
    cert_ids: Seq<AbstractItemId>,
    cert_members: Seq<Set<CommitHash>>,
) -> bool {
    &&& cert_ids.len() == cert_members.len()
    &&& forall|h: CommitHash| #[trigger] m.admitted.contains(h) ==>
        exists|i: int| 0 <= i < cert_members.len() && cert_members[i].contains(h)
    &&& forall|i: int| #![trigger cert_members[i]] 0 <= i < cert_members.len() ==>
        cert_members[i].subset_of(m.admitted)
    &&& forall|i: int, p: CommitHash|
        0 <= i < cert_ids.len()
            && #[trigger] certificate_prerequisites(m, cert_members[i], cert_ids[i]).contains(p)
            ==> exists|j: int| 0 <= j < i && cert_members[j].contains(p)
}

/// Abstract state of a captured incremental `ExportPlan`.
pub struct AbstractExportPlan {
    pub added: Seq<AbstractItemId>,
    pub kept: ISet<AbstractItemId>,
    pub retired: Seq<AbstractItemId>,
    pub cursor_after_acks: ISet<AbstractItemId>,
}

/// Cursor-filtering specification of capturing an `AbstractExportPlan` against
/// an acknowledged `cursor` set.
pub open spec fn export_filters_cursor(
    cursor: ISet<AbstractItemId>,
    plan: AbstractExportPlan,
) -> bool {
    &&& forall|i: int| #![trigger plan.added[i]] 0 <= i < plan.added.len() ==>
        !cursor.contains(plan.added[i])
    &&& plan.kept.subset_of(cursor)
    &&& forall|i: int| #![trigger plan.retired[i]] 0 <= i < plan.retired.len() ==>
        cursor.contains(plan.retired[i]) && !plan.kept.contains(plan.retired[i])
    &&& plan.cursor_after_acks == plan.kept
}

/// Acknowledging slot `index` preserves the captured plan's items and adds
/// `before.added[index]` into `after.cursor_after_acks`.
pub open spec fn acknowledge_slot_step(
    before: AbstractExportPlan,
    index: int,
    after: AbstractExportPlan,
) -> bool {
    &&& 0 <= index < before.added.len()
    &&& after.added == before.added
    &&& after.kept == before.kept
    &&& after.retired == before.retired
    &&& after.cursor_after_acks.contains(before.added[index])
    &&& before.cursor_after_acks.subset_of(after.cursor_after_acks)
}

/// Dependency-first replayability of a planned bundle sequence `bundles` on top
/// of `initial: AbstractHistory`.
pub open spec fn replayable_in_plan_order(
    initial: AbstractHistory,
    bundles: Seq<AbstractBundle>,
) -> bool {
    forall|i: int, h: CommitHash| #[trigger] bundle_dependencies(bundles[i]).contains(h)
        && 0 <= i < bundles.len() ==> initial.admitted.contains(h)
            || exists|j: int| 0 <= j < i && bundles[j].hashes.contains(h)
}

/// Two `AbstractHistory` states agree on the distinct parent set of `child`.
pub open spec fn same_parent_set_in(
    a: AbstractHistory,
    b: AbstractHistory,
    child: CommitHash,
) -> bool {
    forall|parent: CommitHash|
        a.commits[child].parents.contains(parent) == b.commits[child].parents.contains(parent)
}

/// `a` and `b` agree on the causal parent graph at and below `dependencies`
/// (unrelated concurrent branches may differ).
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

/// Any hash in `hashes` already present in `receiver.commits` has the same
/// `CommitRecord` as in `source.commits`.
pub open spec fn matching_existing_records(
    source: AbstractHistory,
    receiver: AbstractHistory,
    hashes: Seq<CommitHash>,
) -> bool {
    forall|i: int| #![trigger hashes[i]] 0 <= i < hashes.len()
        && source.commits.contains_key(hashes[i])
        && receiver.commits.contains_key(hashes[i])
        ==> receiver.commits[hashes[i]] == source.commits[hashes[i]]
}

/// Pure specification theorem: two replicas `left` and `right` that have both
/// installed fixed snapshots `a` and `b` (and no extra commits) converge to
/// identical `admitted` sets and identical `CommitRecord`s on every admitted
/// commit.
#[verifier::spinoff_prover]
pub proof fn fixed_union_agrees(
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
// Chapter 6: Views, Write-Frontier Authorization & Sedimentree Metadata
// ============================================================================

/// Local-first write permission rule for one author.
pub enum AbstractWritePermission {
    Denied,
    Unbounded,
    Bounded(Seq<CommitHash>),
}

/// Per-author write permissions plus the fallback rule for unlisted authors.
pub struct AbstractWritePermissions {
    pub listed: Map<Author, AbstractWritePermission>,
    pub unlisted: AbstractWritePermission,
}

/// Effective rule for `author` under `policy`.
pub open spec fn permission_rule(
    policy: AbstractWritePermissions,
    author: Author,
) -> AbstractWritePermission {
    if policy.listed.contains_key(author) {
        policy.listed[author]
    } else {
        policy.unlisted
    }
}

/// Inclusive causal past of `heads` in `m: AbstractHistory`.
pub open spec fn causal_past_of(
    m: AbstractHistory,
    heads: Seq<CommitHash>,
) -> Set<CommitHash> {
    m.commits.dom().filter(|h: CommitHash|
        exists|i: int| 0 <= i < heads.len() && reaches_in(m, h, heads[i]))
}

/// Write-frontier participation rule for one commit inside `selected`:
/// - `Denied`: never participates.
/// - `Unbounded`: always participates.
/// - `Bounded(frontier)`: participates iff `commit` reaches at least one
///   `frontier` commit that is *itself* inside `selected`.
pub open spec fn write_permission_allows(
    m: AbstractHistory,
    selected: Set<CommitHash>,
    permission: AbstractWritePermission,
    commit: CommitHash,
) -> bool {
    match permission {
        AbstractWritePermission::Denied => false,
        AbstractWritePermission::Unbounded => true,
        AbstractWritePermission::Bounded(frontier) => exists|i: int|
            0 <= i < frontier.len()
                && selected.contains(frontier[i])
                && reaches_in(m, commit, frontier[i]),
    }
}

/// Exact set of commits in `m` participating at `heads` under `policy`.
pub open spec fn authorized_past_of(
    m: AbstractHistory,
    heads: Seq<CommitHash>,
    policy: AbstractWritePermissions,
) -> Set<CommitHash> {
    let selected = causal_past_of(m, heads);
    selected.filter(|h: CommitHash|
        write_permission_allows(m, selected, permission_rule(policy, m.commits[h].author), h))
}

/// Two `AbstractHistory` states have the same delivered commits, authors, and
/// parent sets.
pub open spec fn causally_equivalent(
    a: AbstractHistory,
    b: AbstractHistory,
) -> bool {
    &&& a.commits.dom() == b.commits.dom()
    &&& forall|h: CommitHash| #[trigger] a.commits.contains_key(h) ==>
        a.commits[h].author == b.commits[h].author && same_parent_set_in(a, b, h)
}

/// Pure specification theorem: replica-independent authorization. Any two
/// `causally_equivalent` commit graphs compute identical `causal_past_of` and
/// `authorized_past_of` sets for every `heads` and `AbstractWritePermissions`.
#[verifier::spinoff_prover]
pub proof fn selected_view_agrees(
    a: AbstractHistory,
    b: AbstractHistory,
    heads: Seq<CommitHash>,
    policy: AbstractWritePermissions,
)
    requires causally_equivalent(a, b),
    ensures
        causal_past_of(a, heads) == causal_past_of(b, heads),
        authorized_past_of(a, heads, policy) == authorized_past_of(b, heads, policy),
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
        authorized_past_of(a, heads, policy).contains(h)
            == authorized_past_of(b, heads, policy).contains(h) by {
        if sel.contains(h) {
            assert(a.commits.contains_key(h));
            assert(a.commits[h].author == b.commits[h].author);
            let perm = permission_rule(policy, a.commits[h].author);
            if let AbstractWritePermission::Bounded(frontier) = perm {
                if write_permission_allows(a, sel, perm, h) {
                    let i = choose|i: int| 0 <= i < frontier.len()
                        && sel.contains(frontier[i])
                        && reaches_in(a, h, frontier[i]);
                    assert(reaches_in(b, h, frontier[i]));
                }
                if write_permission_allows(b, sel, perm, h) {
                    let i = choose|i: int| 0 <= i < frontier.len()
                        && sel.contains(frontier[i])
                        && reaches_in(b, h, frontier[i]);
                    assert(reaches_in(a, h, frontier[i]));
                }
            }
        }
    }
    assert(authorized_past_of(a, heads, policy) =~= authorized_past_of(b, heads, policy));
}

/// Sedimentree constructor inputs projected from an exported bundle.
pub enum AbstractSedimentreeDescription {
    Commit {
        head: CommitHash,
        parents: Set<CommitHash>,
    },
    Fragment {
        head: CommitHash,
        boundary: Set<CommitHash>,
        checkpoints: Seq<CommitHash>,
    },
}

/// Nonzero-depth non-head members of a fragment, in member order.
pub(crate) open spec fn fragment_checkpoints(head: CommitHash, hashes: Seq<CommitHash>) -> Seq<CommitHash>
    decreases hashes.len(),
{
    if hashes.len() == 0 {
        Seq::empty()
    } else {
        let prev = fragment_checkpoints(head, hashes.drop_last());
        let h = hashes.last();
        if h != head && commit_depth(h) > 0 { prev.push(h) } else { prev }
    }
}

/// Expected Sedimentree metadata for `bundle`.
pub(crate) open spec fn describe_bundle_for_sedimentree(
    bundle: AbstractBundle,
) -> AbstractSedimentreeDescription {
    match bundle.id {
        AbstractItemId::Commit(hash) => AbstractSedimentreeDescription::Commit {
            head: hash,
            parents: row_external_parents(bundle.members[0].parents, bundle.members[0].parents.len()),
        },
        AbstractItemId::Fragment { head, boundary } => AbstractSedimentreeDescription::Fragment {
            head,
            boundary,
            checkpoints: fragment_checkpoints(head, bundle.hashes),
        },
    }
}

} // verus!
