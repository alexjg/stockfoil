# Reading and Auditing Stockfoil's Formal Verification

This guide explains how Stockfoil's Verus proofs fit together, how to read
[`spec.rs`](spec.rs) alongside your application's requirements, how the verified
core connects to the public Rust API, and how to audit the Trusted Computing
Base (TCB) and test that the verification tooling is actually doing its job.

---

## 1. How Verification Works in Stockfoil (Shared Production Code)

A common pitfall in formal verification projects is proving a separate "model"
while shipping handwritten production code that could drift from the model.
Stockfoil avoids that split: **Cargo and Verus compile the exact same Rust
function bodies in [`stockfoil/src/verified/`](../stockfoil/src/verified/).**

```text
                stockfoil/src/verified/*.rs
         (real executable Rust + Verus Ghost/spec code)
                 /                            \
                /                              \
   cargo build / cargo test            bash verification/verify.sh
  (not(verus_keep_ghost))                 (verus_keep_ghost)
              |                                     |
  verus_builtin_macros erases           verification/main.rs mounts
  requires/ensures/proof/Ghost          stockfoil/src/verified/*.rs +
  -> zero-overhead Rust crate           verification/*.rs (incl. spec.rs)
  -> zero Verus runtime deps            -> Z3 checks 2,757 proof obligations
```

- **Production builds (`cargo`)** compile `stockfoil/src/verified/` directly.
  The macro crate `verus_builtin_macros` strips `spec fn`, `proof fn`,
  `requires`, `ensures`, `invariant`, `Ghost`, and `Tracked` tokens at macro
  expansion time, leaving ordinary Rust code.
- **Verification runs (`verification/verify.sh`)** invoke the pinned Verus
  compiler on [`main.rs`](main.rs), which mounts those same
  `stockfoil/src/verified/*.rs` files together with pure proof/refinement
  modules in `verification/`—culminating in [`spec.rs`](spec.rs).

Why have [`spec.rs`](spec.rs) at all if the implementation modules already have
`requires` and `ensures`? Because internal modules state invariants in terms of
internal data structures (dense `NodeIdx` arrays, chain-prefix AVL `Clock`s,
64-author bitmasks, certificate inventory keys). [`spec.rs`](spec.rs) distills
the **external, observable behavior** into one literate file: each `fn` in
`spec.rs` has a 1–5 line body that calls the real verified entry point, and
[`spec_refinement.rs`](spec_refinement.rs) proves (with zero trusted axioms)
that the internal contracts imply the clean top-level postconditions in
`spec.rs`.

---

## 2. How to Read `spec.rs` Without Chasing Internal Files

When reading [`spec.rs`](spec.rs), every predicate you encounter plays one of
**three distinct roles**. Distinguishing them resolves the feeling that "part of
the spec might be hidden in another file":

### Role A: Observable domain specifications (`open spec fn` in `spec.rs`)

These are written openly right inside `spec.rs`. **These definitions *are* what
Stockfoil means by authenticity, causal closure, placement, sync, and
authorization—read them line by line:**

- **Graph equality & causal closure** (Chapter 1): `contains_records`,
  `includes_admitted`, `parent_closed`.
- **Cryptographic commit hash & signature rules** (Chapter 2):
  `v1_commit_hash` (`BLAKE3(bijou64(parents.len()) || parents || author || BLAKE3(payload))`)
  and `ed25519_signature_accepted`.
- **Bundle authentication & transitive signatures** (Chapter 3):
  `resolve_member_parents`, `in_bundle_parent`, `in_bundle_reaches` (with its
  checked one-step unfolding `in_bundle_reaches_step`),
  `signatures_cover_members`, and `bytes_authenticate`.
- **Canonical fragment boundaries** (Chapter 3): `commit_depth` (leading zero
  bytes of `CommitHash`), `at_or_below_boundary`, and `fragment_fits_history`.
- **Parking queue & receipts** (Chapter 4): `installed_operation`,
  `reports_operation`, `parked_without_eviction`, `reported_eviction`, and
  `ledger_outcome`.
- **Cursor deltas, dependency-ordered replay & codec compatibility** (Chapter 5):
  `export_filters_cursor`, `replayable_in_plan_order`, `kept_installed`,
  `codec_pair`, `dependency_graphs_match`, and `matching_existing`.
- **Write-frontier authorization** (Chapter 6): `ancestor_or_self`,
  `causal_past_of`, `write_permission_allows`, and `authorized_past_of`.

### Role B: Grounding abstract accessors in public runtime getters

Throughout `spec.rs`, commit state on a `History` is read via `known(h)`,
`admitted_hashes()`, `event_author(h)`, `event_parents(h)`, and
`strict_ancestor(a, d)`. You do **not** need to inspect internal storage files
to know what those mean: in Chapter 1 of `spec.rs`, `observe_commit` and
`observe_strict_ancestor` call the real public methods
`History::is_admitted(&h)`, `Ledger::author_of(&h)`, `Ledger::parents(&h)`, and
`History::is_ancestor(&a, &d)` with **zero preconditions** (`requires` is
empty!) and prove their return values equal those exact spec accessors.

### Role C: Inductive carry-forward invariants vs. external caller premises

Why do theorems like `admitted_history_is_parent_closed` or `capture_export`
write `requires valid_history(history)` (where `valid_history` bundles internal
predicates `attested_core`, `inventory_boundaries_known`, and
`replay_grounded`)? Could `valid_history` secretly smuggle an unproved
assumption?

**No—because `valid_history` forms a closed inductive loop inside `spec.rs`:**

1. **Base case (`requires` nothing):** `empty_history()`, `new_ledger(...)`, and
   `new_document(...)` construct real empty instances with **zero
   preconditions** and prove `ensures valid_history(...)` and
   `draft_signing_ready(...)`. Because executable code constructs a witness
   from nothing, `valid_history` cannot be `false` (vacuous).
2. **Inductive step (`old` -> `final`):** Verified mutations (`sign_local`,
   `offer_to_ledger`, `receive_into_document`, `sign_document_drafts`,
   `receive_complete_export`) take a state satisfying the invariant and prove
   `ensures valid_history(final(...))` and `draft_signing_ready(final(...))`.
3. **Observation step (`valid_history` -> open `ensures`):** Theorems like
   `admitted_history_is_parent_closed`, `retained_replay_order`,
   `capture_export`, `signed_view`, and `query_ancestry` take `valid_history`
   and prove **open postconditions defined in `spec.rs`**.

Even if you treat `valid_history` as an opaque black-box token `Inv(h)`,
Hoare logic guarantees that starting from `History::new()` / `Ledger::new()` /
`Document::new()` and applying verified operations can only reach states where
all of those open postconditions hold.

By contrast, **external caller/host premises**—conditions about inputs outside
`History`—*do* matter at your application boundary. Section 4 below lists all of
them explicitly.

---

## 3. Tying `spec.rs` to Application-Level Guarantees

Here is how each application-level property you care about when deploying an
authenticated commit graph (e.g., over Subduction and Keyhive) maps to concrete
definitions and theorems in [`spec.rs`](spec.rs).

### Guarantee 1: No forged, tampered, or equivocated commits enter admitted history

- **Application question:** *"If `is_admitted(&h)` is true (or `h` appears in a
  `Follow::Signed` view), do I know `author_of(&h)` signed `h` over its exact
  `(author, ordered parents, canonical payload)`—even if `h` arrived inside a
  compacted fragment decoded by custom `Codec` code or read from untrusted
  relays?"*
- **Where to look in `spec.rs`:**
  - **Chapter 2 (`v1_commit_hash`, `ed25519_signature_accepted`,
    `build_local_commit`, `check_commit_signature`):** Defines the exact wire v1
    BLAKE3 hash over bijou64 parent count, ordered 32-byte parent hashes (with
    duplicates preserved), 32-byte author public key, and BLAKE3 payload digest,
    plus strict Ed25519 verification over the raw 32-byte commit hash.
  - **Chapter 3 (`verify_item`, `bytes_authenticate`,
    `signatures_cover_members`, `in_bundle_reaches_step`):** Proves that
    decoding an untrusted wire item with *any* `MemoryDecoder` (`Codec`)
    recomputes every member's `v1_commit_hash` from the decoded canonical bytes,
    verifies every Ed25519 signature row, and checks **transitive same-author
    coverage**: every member `i` in a compacted bundle must reach an evidence
    signature by `members[i].author` along internal bundle parent links. Alice's
    signature near the tip of a fragment authenticates Alice's ancestors in that
    fragment, and can **never** authenticate a commit claiming Bob as author.
  - **Chapter 3 (`check_placement` -> `received_matches`, `matching_existing`):**
    If a received member hash is already known locally, its author and ordered
    parent list must match existing history; metadata equivocation on a known
    hash is rejected.
  - **Chapter 3 (`start_receive`):** Wire items with a mismatched `FormatId` are
    rejected with `Error::WrongFormat`.
- **What is not proved:** Cryptographic collision resistance of BLAKE3 and
  existential unforgeability of Ed25519 are standard cryptographic properties of
  those primitives (see Section 5 on the TCB), not proved inside Verus.

### Guarantee 2: Admitted history has no dangling parents and no fake compaction boundaries

- **Application question:** *"Can admitted history ever contain a commit whose
  parents are missing or still unsigned drafts? Can a malicious peer advertise a
  compacted fragment with a fake `boundary` that skips intermediate commits and
  corrupts Sedimentree stratum structure?"*
- **Where to look in `spec.rs`:**
  - **Chapter 1 (`parent_closed`, `empty_history`,
    `admitted_history_is_parent_closed`):** Every parent of every admitted
    commit is itself in `admitted_hashes()`. Local unsigned drafts may exist
    above admitted history (for `Follow::Working`), but an admitted commit can
    never depend on an unadmitted draft.
  - **Chapter 2 (`sign_local`):** Signing local drafts only admits commits/fragments
    whose prerequisites and coverage are complete, drains newly certifiable
    signed drafts to a fixpoint, preserves `parent_closed`, and leaves `History`
    completely unchanged on any error (including `u64::MAX` epoch exhaustion).
  - **Chapter 3 (`check_placement`, `fragment_fits_history`, `commit_depth`,
    `at_or_below_boundary`):** A received fragment is `Ready` **if and only if**
    all external parents and declared boundary hashes are already admitted *and*
    the declared `boundary` equals `hash_stops`—the exact first causal ancestors
    whose leading-zero byte count (`commit_depth`) is at least the fragment
    head's depth.

### Guarantee 3: Out-of-order network arrival parks safely and bounds memory

- **Application question:** *"Over Subduction, fragments and commits arrive in
  arbitrary network order. What happens when items arrive before their
  parents/boundaries, or when a peer floods me with unresolvable items?"*
- **Where to look in `spec.rs`:**
  - **Chapter 4 (`offer_to_ledger`, `ledger_outcome`, `parked_without_eviction`,
    `reported_eviction`, `reports_operation`):**
    - Byte/signature verification (`verify_item`) runs *before* touching
      `History` or the parking queue, so garbage bytes cannot consume queue
      slots.
    - When dependencies are missing (`Received::Waiting(dep)`), `History` is
      untouched, `dep` is proved unadmitted, all existing parked items stay at
      their ages, and no `Bind` IDs are consumed yet.
    - When the bounded queue is full (`Received::Evicted { waiting, evicted }`),
      `History` is untouched and the exact oldest parked entry (or the incoming
      item when `max_parked == 0`) is evicted and reported.
    - When dependencies arrive (`Received::Admitted { items, .. }`), the item is
      installed into `admitted_hashes()`, `items[0]` reports the exact `ItemId`
      and ordered member hashes, and newly unblocked parked items are drained so
      no remaining parked entry waits on an already-admitted commit.
  - **Chapter 4 (`new_document`, `receive_into_document`,
    `sign_document_drafts`):** Proves in-memory `Document<C>` additionally
    maintains reference-counted staging isolation across duplicate/shared
    `ItemId`s.

### Guarantee 4: Compaction never strands peers, and incremental sync converges

- **Application question:** *"After compacting thousands of commits into
  fragments and retiring superseded items, can a new or lagging peer still sync
  via `export(&cursor)`? Will two peers converge to the exact same commit
  graph?"*
- **Where to look in `spec.rs`:**
  - **Chapter 5 (`retained_replay_order`):** Compaction archives superseded
    certificates instead of discarding their cryptographic evidence. The compact
    inventory plus archived bootstrap certificates always cover *exactly*
    `admitted_hashes()` in a valid dependency-first order from empty history.
  - **Chapter 5 (`capture_export`, `export_filters_cursor`,
    `replayable_in_plan_order`, `acknowledge_export_slot`,
    `persist_and_restore_cursor`):** `export(&cursor)` infallibly omits
    already-acknowledged items and orders the remaining items so every external
    parent and fragment boundary is either already at the destination (via
    `kept_installed`) or appears earlier in the plan. `ExportCursor::to_bytes` /
    `from_bytes` losslessly preserves acknowledged IDs.
  - **Chapter 5 (`assemble_document_export`, `codec_pair`,
    `concatenated_codecs_compatible`, `receive_complete_export`,
    `export_then_receive`):** Encoding an `ExportPlan` slot via
    `Document::export_item` and receiving those bytes with a compatible lossless
    `Codec` (`Concatenated` satisfies `codec_pair` unconditionally) installs the
    exact exported commits with identical authors and ordered parents
    (`contains_records`).
  - **Chapter 5 (`deliver_export_delta`, `installed_delta_covers_snapshot`,
    `fixed_union_agrees`):** Delivering the delta across `Ledger`'s queue/drain
    gives `includes_admitted(source, receiver)`, and symmetric snapshot exchange
    between two peers yields identical admitted hash sets, authors, and ordered
    parents (`fixed_union_agrees`).
- **What is not proved:** Network transport liveness (that Subduction actually
  delivers all packets) and durable disk writes before calling
  `plan.acknowledge(i)`.

### Guarantee 5: Write-frontier authorization and views are deterministic across peers

- **Application question:** *"When Keyhive or my application derives a
  `WritePermissions` policy (including revoking an author after a causal
  `Bounded(frontier)`), will every peer with the same graph compute the exact
  same set of participating commits? Are crash-recovery `Checkpoint`s lossless?"*
- **Where to look in `spec.rs`:**
  - **Chapter 6 (`signed_view`):** `Follow::Signed` selects *exactly*
    `admitted_hashes()`, never leaking unsigned local drafts.
  - **Chapter 6 (`causal_past_of`, `write_permission_allows`,
    `authorized_past_of`, `query_ancestry`):** Spells out the exact
    write-frontier rule (`Denied`, `Unbounded`, and `Bounded(frontier)` =
    ancestor-or-self of at least one `frontier` head *within* the selected
    causal history) and proves `Ledger::ancestry`, `Ancestry::contains`, and
    `Ancestry::participates` compute those exact sets.
  - **Chapter 6 (`selected_view_agrees`):** Any two replicas with equivalent
    delivered graphs (same hashes, authors, and parent edges) compute the
    **exact same `authorized_past_of` set** for any `heads` and
    `WritePermissions`—independent of arrival order, compaction history, or
    internal chain-clock layout.
  - **Chapter 6 (`persist_and_restore_checkpoint`, `update_materialization`):**
    `Checkpoint::to_bytes` / `from_bytes` round-trips `Follow`, completed view
    cursors, payload rejections, and mid-batch `InProgress` state without loss;
    `Materialization::update` drives your `Materializer` until
    `Materialization::is_current` holds.
  - **Chapter 6 (`describe_export`):** `stockfoil::sedimentree::describe` passes
    the exact head, external parents, fragment boundary, and nonzero-depth
    checkpoints to `sedimentree_core`.
- **What is not proved:** Your `Materializer`'s own CRDT state-folding logic.
  Stockfoil proves deterministic graph selection, authorization filtering, and
  canonical ancestor-first event delivery; your `Materializer` owns how payload
  bytes mutate your in-memory/on-disk data structure.

---

## 4. How `spec.rs` Relates to the Main Public Rust API

Stockfoil's public API is organized in four layers (`Replica` -> `Document` ->
`Ledger` -> `History`) plus `Materialization` and `sedimentree`. Here is how
every public entry point maps to `stockfoil/src/verified/`, `spec.rs`, and the
thin native wrappers in `stockfoil/src/`:

| Public API type & methods | Verified implementation (`stockfoil/src/verified/`) | Top-level contract in `spec.rs` | Unverified native wrapper (`public_api_wiring.json`) |
| --- | --- | --- | --- |
| `History::new`, `is_admitted`, `is_ancestor`, `epoch` | `history.rs`, `admission_state.rs`, `publication.rs` | `empty_history`, `observe_commit`, `observe_strict_ancestor` | Simple iterators (`lookup`, `parents`, `heads`, `drafts`, `traverse`) in `history/mod.rs` |
| `History::begin_commit`, `CommitBuilder`, `publish_commit`, `sign` | `commit_builder.rs`, `publication.rs`, `draft_admission.rs` | `build_local_commit`, `check_commit_signature`, `sign_local` | None (`pub fn` directly in `verified/`) |
| `History::ancestry`, `commits_since`, `Ancestry`, `Commits` | `history.rs`, `captured.rs`, `local_queries.rs`, `commits.rs`, `canonical_order.rs` | `query_ancestry`, `selected_view_agrees` | 3-line re-exports (`history/ancestry.rs`, `history/traversal.rs`) |
| `History::export`, `export_item`, `ExportPlan`, `ExportCursor` | `replay_delta.rs`, `export_plan.rs`, `export_item.rs`, `export_cursor.rs` | `retained_replay_order`, `capture_export`, `acknowledge_export_slot`, `persist_and_restore_cursor` | `from_items` / `items` iterators (`history/export.rs`) |
| `History::check_payload` (`PayloadCheck`), `History::decode_item` (`DecodeItem`) | **Not Verus-verified** (native code in `history/local.rs` and `decode.rs`) | Out of Verus scope (see note below) | Tested by Cargo unit & fuzz suites |
| `Ledger::new`, `author_of`, `parents`, `view`, `ancestry`, `set_permissions` | `ledger.rs`, `document_ingress.rs`, `local_queries.rs` | `new_ledger`, `observe_commit`, `signed_view`, `query_ancestry` | Builder helpers (`with_limits`, `with_max_parked`, `heads`) in `ledger.rs` |
| `Ledger::begin_receive`, `begin_receive_with`, `Admission`, `Ledger::admit` | `ledger_ingress.rs`, `admission_value.rs`, `verifier_stream.rs`, `ledger_admit.rs` | `start_receive`, `verify_item`, `check_placement`, `offer_to_ledger` | 1-line `Ledger::admit` -> `admit_checked` forwarder in `ledger.rs` |
| `Ledger::commit`, `sign_drafts`, `attach_signature`, `export`, `export_item` | `publication.rs`, `ledger_sign.rs`, `replay_delta.rs`, `ledger_export.rs` | `sign_local`, `capture_export`, `deliver_export_delta` | 5-line `Unstaged` wrapper & `public_export_error` projection in `ledger.rs` |
| `Codec`, `Concatenated` | `codec.rs` | `codec_pair`, `concatenated_codecs_compatible` | 1-line re-export (`codec.rs`) |
| `Document::new`, `commit`, `sign_drafts`, `attach_signature`, `receive`, `export`, `export_item`, `Export` | `document.rs`, `document_ingress.rs`, `document_commit.rs`, `document_publication.rs`, `document_receive.rs`, `document_export.rs` | `new_document`, `commit_in_document`, `sign_document_drafts`, `receive_into_document`, `assemble_document_export`, `export_then_receive` | Thin method forwarders & `Error::Codec(e.to_string())` formatting in `document.rs` |
| `Materialization`, `Batch`, `Event`, `Checkpoint` | `materialization_*.rs`, `batch_protocol.rs`, `checkpoint.rs`, `checkpoint_codec.rs` | `persist_and_restore_checkpoint`, `update_materialization` | `Applied::reject` String conversion in `materialize.rs` |
| `Replica<C, M>` (`new`, `commit`, `change`, `sign_drafts`, `receive`, `set_permissions`, `update`, `export`, `checkout`) | `replica_drive.rs` + `Document` + `Materialization` | Composes `Document` contracts + `update_materialization` | Struct wrapper delegating each method to `replica_drive::*` in `replica.rs` |
| `stockfoil::sedimentree::describe` | `export_metadata.rs` | `describe_export` | Calls `sedimentree_core::LooseCommit::new` / `Fragment::new` in `sedimentree.rs` |

### Application & host preconditions to check when integrating Stockfoil

Because Verus proves implications (`requires ==> ensures`), check these four
host-side obligations in your integration:

1. **Custom `Codec` losslessness and version compatibility (`codec_pair`):** If
   you use `Concatenated`, `concatenated_codecs_compatible` proves compatibility
   for free. If you write a custom `Codec`, `decode(meta, encode(meta, payloads))`
   must return the exact byte-for-byte canonical payloads (otherwise receivers
   will reject your items during `verify_item` hash checking, stalling sync—not
   accepting corrupt data!).
2. **Persist before acknowledging (`kept_installed`, `Checkpoint`):** Only call
   `ExportPlan::acknowledge(i)` after the destination has durably stored the
   item, and persist your application state + `Checkpoint::to_bytes()` in one
   atomic transaction after completing a `Materialization` batch.
3. **Out-of-core storage reads (`PayloadCheck` / `DecodeItem`):** `Ledger`
   tracks `u64` `PayloadId`s without holding bytes in RAM. If your disk/object
   store is untrusted, verify unpacked payloads on read with
   `History::check_payload` (note: `PayloadCheck` and `DecodeItem` are small
   native modules covered by unit/fuzz tests, not Verus proofs).
4. **Finite integer headroom:** Proofs explicitly bound graph node/edge counts
   below `u32::MAX` (`~4.29 billion` commits/parent edges per document) and
   publication epochs below `u64::MAX`. Hitting `u64::MAX` epochs returns
   `Err(Error::Exhausted("history epoch"))` cleanly without mutating state.

---

## 5. How to Trust (and Test) the Verus Output

You do **not** have to take `"2757 verified, 0 errors"` on faith. Here is the
complete Trusted Computing Base (TCB) you need to evaluate, followed by quick
experiments to verify that the prover and audit gates actually fail when
something goes wrong.

### A. What is in the Trusted Computing Base (TCB)?

1. **The Verus + Rust + Z3 toolchain and macro erasure:**
   - Rust `1.99.1` and Verus `0.2026.11.02.8bf68ee` (pinned in
     [`verify.sh`](verify.sh) and [`.github/workflows/verus.yml`](../.github/workflows/verus.yml)),
     plus `vstd` and `verus_builtin_macros`.
2. **Exactly 65 external library contracts in 4 SHA-256-pinned files** (enforced
   by [`check_trusted.py`](check_trusted.py)):
   - **BLAKE3 — 5 contracts** ([`blake3_boundary.rs`](../stockfoil/src/verified/blake3_boundary.rs),
     [`trusted_blake3.json`](trusted_blake3.json)): Models `blake3::Hasher`
     (`new`, `update`, `finish`, `clone`) as computing an uninterpreted
     deterministic function `digest(bytes: Seq<u8>) -> [u8; 32]`. Each wrapper
     is 1 line and unit-tested against `blake3::hash`.
   - **Ed25519 — 3 contracts** ([`ed25519_boundary.rs`](../stockfoil/src/verified/ed25519_boundary.rs),
     [`trusted_ed25519.json`](trusted_ed25519.json)): Models
     `ed25519_dalek::VerifyingKey::from_bytes` and `verify_strict` as
     `valid_public_key(bytes)` and `valid_signature(pubkey, msg, sig)` on the
     exact byte slices passed in. Unit-tested against `ed25519-dalek`.
   - **Hexane — 9 contracts** ([`hexane_boundary.rs`](../stockfoil/src/verified/hexane_boundary.rs),
     [`trusted_hexane.json`](trusted_hexane.json)): Models `hexane`'s LEB128
     readers and RLE/boolean column iterators against the pure specification in
     [`hexane_model.rs`](../stockfoil/src/verified/hexane_model.rs).
   - **Rust `std` — 48 contracts** ([`stdlib.rs`](../stockfoil/src/verified/stdlib.rs),
     [`trusted_stdlib.json`](trusted_stdlib.json)): Covers `BTreeMap` iterators,
     slice sorting/deduplication, derived `Ord`/`Hash` byte ordering on
     `CommitHash`/`Author`/`NodeIdx`/`ItemId`, `Vec` -> `Arc<[T]>` conversion,
     and `OnceLock`/`AtomicU64` for unique `History` IDs.
3. **Lockfile parity (`Cargo.lock` == `verification/deps/Cargo.lock`):**
   [`check_trusted.py`](check_trusted.py) parses both lockfiles and verifies
   that `blake3`, `ed25519-dalek`, and `hexane` resolve to the **exact same
   version and registry SHA-256 checksum** in Verus runs and native Cargo
   builds.
4. **Zero proof escapes anywhere else:**
   [`check_trusted.py`](check_trusted.py) scans every `.rs` file under
   `stockfoil/src/verified/` and `verification/` and fails closed if *any* file
   outside those 4 manifests contains `assume`, `admit`, `assume_specification`,
   `external_body`, `external_fn_specification`, `external_type_specification`,
   `external_trait_specification`, `axiom`, `verifier::external`,
   `verifier::trusted`, `verifier::verify(false)`, `include!`, symlinks, or
   out-of-tree `#[path = "..."]` attributes. (Because it scans raw source text
   without stripping comments, even writing those tokens in a comment outside
   the 4 boundary files trips the alarm!)
5. **The 27 SHA-256 wiring pins** ([`public_api_wiring.json`](public_api_wiring.json)):
   Every native wrapper file in `stockfoil/src/` (the rightmost column of the
   table in Section 4) has its SHA-256 digest pinned so no native adapter can
   silently diverge from the verified core without an explicit review.

### B. Hands-On: How to Check That the Tooling Actually Works

Run these four quick checks from the repository root (`stockfoil/`). Always
revert temporary edits afterward with `jj restore` (or `git checkout -- .`).

#### 1. Run the baseline verification and audit-self-test gates

```sh
bash verification/verify.sh
PYTHONDONTWRITEBYTECODE=1 python3 verification/test_trusted_audit.py
```

Expect `verify.sh` to report:
- `Trust audit passed: 65 explicit library contracts (48 Rust/stdlib + 5 BLAKE3 + 3 Ed25519 + 9 Hexane; not proofs).`
- `229 verified, 0 errors` on the `--no-cheating` core subset, and
- `2757+ verified, 0 errors` on the full suite (including `spec.rs`).

`test_trusted_audit.py` runs **171 negative tests** against `check_trusted.py`
itself (testing forged `assume`/`admit`/`external_body` tokens, tampered SHA-256
pins, mismatched `Cargo.lock` versions, symlink tricks, and `#[path]` escapes).

#### 2. Fast single-module command (~23 seconds) for testing `spec.rs`

When experimenting with `spec.rs`, you don't need to wait ~3 minutes for all
2,757 proofs—verify just `spec` and `spec_refinement`:

```sh
args=$(python3 verification/blake3_args.py)
mapfile -t deps <<< "$args"
verus --crate-type lib --edition 2024 --cfg stockfoil_stdlib \
  --triggers-mode silent --multiple-errors 8 \
  --verify-only-module spec --verify-only-module spec_refinement \
  "${deps[@]}" verification/main.rs
```

#### 3. Prove `spec.rs` is not vacuous: inject a false claim into `spec.rs`

If a precondition in `spec.rs` were accidentally `false` (vacuous), Verus would
happily "prove" anything after `==>`. Test that it is *not* vacuous by changing
a postcondition in [`verification/spec.rs`](spec.rs)—for example:

- In `empty_history()`, change `history.admitted_hashes().is_empty()` to
  `!history.admitted_hashes().is_empty()`, **or**
- In `start_receive(...)`, remove `options.format.bytes_view() == ...` and claim
  `out is Ok` unconditionally, **or**
- In `admitted_history_is_parent_closed(history)`, add `ensures false`.

Re-run the single-module Verus command from step 2: Verus will fail within ~23
seconds with `error: postcondition not satisfied` pointing at the exact line in
`verification/spec.rs`. Then revert with `jj restore verification/spec.rs`.

#### 4. Prove Verus checks real production Rust code: introduce a bug in `stockfoil/src/verified/`

Edit an actual production Rust file compiled by `cargo build`, such as:

- **Skip signature verification:** In
  [`stockfoil/src/verified/signature_check.rs`](../stockfoil/src/verified/signature_check.rs),
  comment out `if !key.verify_strict(&hash.0, &signature.0) { return Err(...); }`
  so `verify_signature` returns `Ok(())` for invalid signatures, and run:
  ```sh
  verus --crate-type lib --edition 2024 --cfg stockfoil_stdlib \
    --triggers-mode silent --verify-only-module signature_check \
    "${deps[@]}" verification/main.rs
  ```
  Verus immediately rejects the broken Rust code (`postcondition not satisfied`
  on `(out is Ok) == accepted(*author, *hash, *signature)`).
- **Try sneaking in a proof escape:** Add `proof { assume(false); }` anywhere in
  `verification/spec_refinement.rs` or edit a single byte of
  `stockfoil/src/ledger.rs`, then run `python3 verification/check_trusted.py`:
  it exits immediately with a non-zero error naming the offending file.

Revert any experiment with `jj restore`. For broader fault-injection
diagnostics, [`check_mutations.py`](check_mutations.py) also catalogs targeted
production mutations that Verus is required to reject.
