# Reading and Auditing Stockfoil's Formal Verification

This guide explains how Stockfoil's Verus proofs fit together, how the
standalone mathematical specification ([`spec.rs`](spec.rs)) is cleanly
separated from the Rust implementation via refinement contracts
([`api_contracts.rs`](api_contracts.rs)), how each chapter maps to
application-level guarantees and the public Rust API, and how to audit the
Trusted Computing Base (TCB) and test that the prover is actually working.

---

## 1. Architecture: Shared Rust Bodies + Two-Layer Review Surface

Stockfoil avoids proving a disconnected toy model: **Cargo and Verus compile
the exact same Rust module tree and function bodies directly in
[`stockfoil/src/`](../stockfoil/src/).** Each type's `struct`/`enum` definition,
its verified `verus! { ... }` executable `impl` blocks, and any Cargo-only
`#[cfg(not(verus_keep_ghost))]` iterator/formatting adapters live together in
the same implementation file, while all `spec fn`s, `proof fn`s, and ghost-only
helper types are factored out into a companion `verus_proofs/` child submodule
(`#[cfg(verus_keep_ghost)] mod verus_proofs;`) alongside each directory so the
implementation files stay focused on executable Rust.

```text
      stockfoil/src/<module>.rs  +  verus_proofs/<module>.rs
   (executable Rust + contracts)    (erased spec/proof lemmas)
                 /                            \
                /                              \
   cargo build / cargo test            bash verification/verify.sh
  (not(verus_keep_ghost))                 (verus_keep_ghost)
              |                                     |
  verus_builtin_macros erases           verification/main.rs mounts
  contracts; verus_proofs/ skipped      stockfoil/src/**/*.rs +
  -> zero-overhead Rust crate           verus_proofs/*.rs + verification/*.rs
  -> zero Verus runtime deps            -> Z3 checks 2,850+ proof obligations
```

To make those proofs readable and immune to internal refactoring drift, the
top-level review surface is split into **two short files** (backed by internal
bridging proofs in [`spec_refinement.rs`](spec_refinement.rs)):

1. **[`spec.rs`](spec.rs) — Standalone Mathematical Specification (~660 lines):**
   - Imports **zero implementation modules** from `stockfoil`—only `vstd` and
     four SHA-256-pinned primitive symbols (`Author([u8; 32])`,
     `CommitHash([u8; 32])`, `blake3_boundary::digest`, and
     `ed25519_boundary::{valid_public_key, valid_signature}`), mechanically
     enforced by [`check_trusted.py`](check_trusted.py).
   - Defines pure mathematical types (`AbstractHistory`, `AbstractBundle`,
     `AbstractQueue`, `AbstractExportPlan`, `AbstractWritePermissions`,
     `AbstractSedimentreeDescription`), transition relations, and protocol
     theorems (`in_bundle_reaches_step`, `draft_insert_preserves_parent_closed`,
     `fixed_union_agrees`, `selected_view_agrees`).
   - You can read `spec.rs` top-to-bottom without ever opening `History`,
     `Ledger`, `Admission`, `Verified`, `Queue`, or `Graph`.

2. **[`api_contracts.rs`](api_contracts.rs) — Public Rust API Refinement Sheet (~500 lines):**
   - Contains 1-to-5-line wrapper functions calling Stockfoil's actual verified
     Rust entry points (`History`, `Ledger`, `Document`, `Admission`,
     `ExportPlan`, `ExportCursor`, `Ancestry`, `Checkpoint`, `Materialization`,
     `Concatenated`, `sedimentree::describe`).
   - Projects concrete Rust values through closed abstraction functions
     (`history_model`, `queue_model`, `offer_bundle`, `verified_bundle`,
     `export_plan_model`, `cursor_model`, `permissions_model`,
     `description_model`) and proves each Rust entry point refines the
     corresponding definition in [`spec.rs`](spec.rs).

---

## 2. Why `spec.rs` Cannot Drift When the Implementation Shifts

Because `history_model`, `queue_model`, `offer_bundle`, etc. are `closed`
inside [`spec_refinement.rs`](spec_refinement.rs), even Z3 cannot peek into
private struct fields when checking [`api_contracts.rs`](api_contracts.rs).

Why don't you need to inspect `spec_refinement.rs` or worry if an internal
refactor breaks a `*_model` function? Because [`api_contracts.rs`](api_contracts.rs)
pins the models to concrete public Rust inputs and outputs on **both ends**:

1. **Empty base case (`empty_history`, `new_ledger`, `new_document`):** With
   **zero preconditions**, constructors prove
   `history_model(...) == empty_abstract_history()`, `valid_history(...)`, and
   `draft_signing_ready(...)`. (Because real code constructs a witness from
   `requires` nothing, `valid_history` can never be vacuous/`false`.)
2. **Write / ingress end (`publish_local_commit`, `commit_in_document`,
   `verify_item`, `offer_to_ledger`):**
   - Local draft publication proves `draft_record_inserted` (inserting the exact
     `CommitRecord { author, parents }` if new, or leaving `AbstractHistory`
     unchanged if already known).
   - Network verification (`verify_item`) proves `bytes_authenticate` on
     `offer_bundle(&offer.op)` over the raw wire slice and decoded payloads.
   - Network admission (`offer_to_ledger`) proves `ledger_receive_step`:
     admitted incoming bundles install their exact verified `CommitRecord`s and
     `admitted` hashes (`bundle_records_installed`) while preserving all earlier
     `CommitRecord`s (`history_extends`).
3. **Read / egress end (`observe_commit`, `observe_strict_ancestor`,
   `query_ancestry`):**
   - `History::is_admitted(&h)` == `m.admitted.contains(*h)`
   - `Ledger::author_of(&h)` == `m.commits[h].author` (`None` iff absent)
   - `Ledger::parents(&h)` == `m.commits[h].parents` (`None` iff absent)
   - `History::is_ancestor(&a, &d)` == `*a != *d && reaches_in(m, *a, *d)`
   - `Ledger::ancestry` / `Ancestry::participates` == `causal_past_of` /
     `authorized_past_of`.

By transitivity, internal data structures (chains, AVL clocks, bitmasks,
inventory archives) can be refactored arbitrarily without changing a line of
[`spec.rs`](spec.rs)—and if a refactor breaks observable behavior (or corrupts
`model`), either the write-side contract or the read-side contract in
[`api_contracts.rs`](api_contracts.rs) fails to verify.

---

## 3. Tying `spec.rs` & `api_contracts.rs` to Application Guarantees

Each chapter in [`spec.rs`](spec.rs) pairs 1-to-1 with the same chapter in
[`api_contracts.rs`](api_contracts.rs):

### Chapter 1: Commit Graph State & Causal Closure
- **Guarantee:** Admitted history has no missing or unsigned-draft parents
  (`parent_closed`), existing `CommitRecord`s are never mutated
  (`history_extends`), and runtime getters match `AbstractHistory`.
- **Read in `spec.rs`:** `CommitRecord`, `AbstractHistory`, `contains_records`,
  `includes_admitted`, `parent_closed`, `history_extends`, `valid_causal_path`,
  `reaches_in`.
- **Read in `api_contracts.rs`:** `observe_commit`, `observe_strict_ancestor`,
  `empty_history`, `new_ledger`, `admitted_history_is_parent_closed`.

### Chapter 2: Cryptographic Commit Identity, Local Edits & Signing
- **Guarantee:** `CommitHash` binds bijou64 parent count, ordered 32-byte
  parents (with duplicates), 32-byte `Author` key, and BLAKE3 payload digest
  (`v1_commit_hash`); local drafts preserve `parent_closed`; failed or
  epoch-exhausted (`u64::MAX`) `sign` calls leave state untouched; successful
  `sign` leaves `commits` unchanged and drains certifiable drafts to a fixpoint.
- **Read in `spec.rs`:** `bijou64_encode`, `v1_commit_hash`,
  `ed25519_signature_accepted`, `draft_record_inserted`, `local_sign_step`,
  `draft_insert_preserves_parent_closed`.
- **Read in `api_contracts.rs`:** `build_local_commit`, `publish_local_commit`,
  `commit_in_document`, `check_commit_signature`, `sign_local`.
- **Not proved in Verus:** Mathematical collision resistance of BLAKE3 and
  existential unforgeability of Ed25519 (standard cryptographic assumptions).

### Chapter 3: Untrusted Wire Authentication & Canonical Fragment Placement
- **Guarantee:** Wrong `FormatId` is rejected; untrusted wire bytes + untrusted
  `Codec::decoder` (`StreamDecoder`) must satisfy `bytes_authenticate` (hash equality + transitive
  *same-author* Ed25519 coverage along explicit `valid_in_bundle_path` chains)
  before touching `History`; known commit metadata cannot be rewritten
  (`existing_members_match`); fragment boundaries must equal
  `canonical_fragment_boundary` (first causal ancestors with leading-zero byte
  count `commit_depth >= commit_depth(head)`).
- **Read in `spec.rs`:** `AbstractBundle`, `valid_in_bundle_path`,
  `in_bundle_reaches`, `in_bundle_reaches_step`, `signatures_cover_members`,
  `bytes_authenticate`, `commit_depth`, `canonical_fragment_boundary`,
  `fragment_fits_history`, `bundle_ready_to_admit`.
- **Read in `api_contracts.rs`:** `start_receive`, `verify_item`,
  `check_placement`.

### Chapter 4: Out-of-Order Dependency Queue, Parking, Eviction & Staging
- **Guarantee:** Missing dependencies park without mutating `History`
  (`parked_without_eviction`); full queues evict oldest-first (`oldest_age_in` /
  `reported_eviction`, or incoming at capacity `0`); ready bundles install
  exact `CommitRecord`s (`bundle_records_installed`) and drain unblocked
  waiters; `Document<C>` isolates reference-counted staged payloads.
- **Read in `spec.rs`:** `AbstractQueue`, `AbstractReceiveOutcome`,
  `bundle_records_installed`, `parked_without_eviction`, `reported_eviction`,
  `ledger_receive_step`.
- **Read in `api_contracts.rs`:** `offer_to_ledger`, `new_document`,
  `receive_into_document`, `sign_document_drafts`.

### Chapter 5: Compaction-Safe Replay, Incremental Deltas & Convergence
- **Guarantee:** Compact + archived certificates always cover `m.admitted` in a
  dependency-first order from empty (`retained_certificates_replayable`);
  `export(&cursor)` omits acknowledged items (`export_filters_cursor`) and
  orders deltas so every prerequisite is at `initial` or earlier in the plan
  (`replayable_in_plan_order`); compatible lossless codecs (`Concatenated` is
  proved compatible unconditionally) round-trip exact `CommitRecord`s; symmetric
  snapshot exchange converges to identical `AbstractHistory` states
  (`fixed_union_agrees`).
- **Read in `spec.rs`:** `certificate_prerequisites`,
  `retained_certificates_replayable`, `AbstractExportPlan`,
  `export_filters_cursor`, `acknowledge_slot_step`, `replayable_in_plan_order`,
  `dependency_pasts_agree`, `matching_existing_records`, `fixed_union_agrees`.
- **Read in `api_contracts.rs`:** `retained_replay_order`, `capture_export`,
  `acknowledge_export_slot`, `persist_and_restore_cursor`,
  `assemble_document_export`, `concatenated_codecs_compatible`,
  `stream_codec_round_trip`, `admission_body_offset`,
  `concatenated_encoded_member_span`, `concatenated_decoded_member_span`,
  `receive_complete_export`, `export_then_receive`, `deliver_export_delta`,
  `installed_delta_covers_snapshot`.
- **Not proved in Verus:** Subduction network liveness or disk durability prior
  to `acknowledge`.

### Chapter 6: Views, Write Frontiers, Checkpoints & Sedimentree Metadata
- **Guarantee:** `Follow::Signed` == `m.admitted`; write-frontier permissions
  (`Denied`, `Unbounded`, `Bounded(frontier)`) depend *only* on the DAG
  (`selected_view_agrees`); `Ledger::ancestry` / `Ancestry::participates`
  compute `causal_past_of` and `authorized_past_of`; `Checkpoint` round-trips
  losslessly; `Materialization::update` reaches `is_current`;
  `sedimentree::describe` projects exact head/parents/boundary/checkpoints.
- **Read in `spec.rs`:** `AbstractWritePermissions`, `causal_past_of`,
  `write_permission_allows`, `authorized_past_of`, `causally_equivalent`,
  `selected_view_agrees`, `describe_bundle_for_sedimentree`.
- **Read in `api_contracts.rs`:** `signed_view`, `query_ancestry`,
  `persist_and_restore_checkpoint`, `update_materialization`, `describe_export`.
- **Not proved in Verus:** Application `Materializer` CRDT state-folding logic.

---

## 4. Mapping to the Main Public Rust API & Host Preconditions

| Public API type & methods | Verified implementation (`stockfoil/src/`) | Refinement contract in `api_contracts.rs` | Unverified `#[cfg(not(verus_keep_ghost))]` surface (`public_api_wiring.json`) |
| --- | --- | --- | --- |
| `History::new`, `is_admitted`, `is_ancestor`, `epoch` | `history/core.rs`, `history/publish/{admission_state, publication}.rs` | `empty_history`, `observe_commit`, `observe_strict_ancestor` | Simple iterators (`lookup`, `parents`, `heads`, `drafts`, `traverse`) in `history/core.rs` |
| `History::begin_commit`, `CommitBuilder`, `publish_commit`, `sign` | `history/core.rs`, `history/publish/{commit_builder, publication, draft_admission}.rs` | `build_local_commit`, `publish_local_commit`, `check_commit_signature`, `sign_local` | None (`pub fn` directly inside `verus!`) |
| `History::ancestry`, `commits_since`, `Ancestry`, `Commits` | `history/core.rs`, `history/graph/captured.rs`, `history/walk/{commits.rs, verus_proofs/canonical_order.rs}` | `query_ancestry` (`spec::selected_view_agrees`) | Re-exports in `history/mod.rs` |
| `History::export`, `export_item`, `ExportPlan`, `ExportCursor` | `history/core.rs`, `history/export/{replay_delta, export_plan, export_item, export_cursor}.rs` | `retained_replay_order`, `capture_export`, `acknowledge_export_slot`, `persist_and_restore_cursor` | `from_items` / `items` iterators (`history/export/export_cursor.rs`), `encode_header` (`history/export/export_item.rs`) |
| `History::check_payload` (`PayloadCheck`), `History::decode_item` (`DecodeItem`) | **Not Verus-verified** (`#[cfg(not(verus_keep_ghost))]` in `history/publish/commit_builder.rs` and `decode.rs`) | Out of Verus scope | Pinned in `public_api_wiring.json` + tested by Cargo unit & integration suites |
| `Ledger::new`, `author_of`, `parents`, `view`, `ancestry`, `set_permissions` | `ledger/mod.rs` | `new_ledger`, `observe_commit`, `signed_view`, `query_ancestry` | Builder/iterator helpers (`with_limits`, `with_max_parked`, `heads`, `drafts`) in `ledger/mod.rs` |
| `Ledger::begin_receive`, `begin_receive_with`, `Admission`, `Ledger::admit` | `ledger/mod.rs`, `admission/mod.rs`, `admission/verify/verifier_stream.rs`, `ledger/admit.rs` | `start_receive`, `verify_item`, `check_placement`, `offer_to_ledger` | 1-line `Ledger::admit` -> `admit_checked` forwarder in `ledger/mod.rs` |
| `Ledger::commit`, `sign_drafts`, `attach_signature`, `export`, `export_item` | `ledger/mod.rs`, `ledger/sign.rs` | `publish_local_commit`, `sign_local`, `capture_export`, `deliver_export_delta` | 5-line `Unstaged` wrapper & `public_export_error` projection in `ledger/mod.rs` |
| `Codec`, `StreamEncoder`, `StreamDecoder`, `Concatenated`, `ConcatenatedEncoder`, `ConcatenatedDecoder`, `BlockEncoder`, `BlockDecoder`, `BufferedEncoder`, `BufferedDecoder` | `codec.rs` | `codec_pair`, `concatenated_codecs_compatible`, `stream_codec_round_trip`, `admission_body_offset`, `concatenated_encoded_member_span`, `concatenated_decoded_member_span` | Re-export in `lib.rs` |
| `Document::new`, `commit`, `sign_drafts`, `attach_signature`, `receive`, `export`, `export_item`, `Export` | `document/mod.rs`, `document/receive.rs`, `document/stage.rs` | `new_document`, `commit_in_document`, `sign_document_drafts`, `receive_into_document`, `assemble_document_export`, `export_then_receive` | Thin method forwarders & `Error::Codec(e.to_string())` formatting in `document/mod.rs` |
| `Materialization`, `Batch`, `Event`, `Checkpoint`, `ViewPoint` | `materialize/{core, batch, checkpoint, view}.rs`, `materialize/steps/*.rs` | `persist_and_restore_checkpoint`, `update_materialization` | `Applied::reject` String conversion in `materialize/feedback.rs`, `Checkpoint::rejected` iterator in `materialize/checkpoint.rs` |
| `Replica<C, M>` (`new`, `commit`, `change`, `sign_drafts`, `receive`, `set_permissions`, `update`, `export`, `checkout`) | `replica.rs` + `Document` + `Materialization` | Composes `Document` contracts + `update_materialization` | 1-line `Ghost(budget)` forwarders (`receive`, `sign_drafts`, `change`) and constructors (`new`, `rebuild`, `checkout`, `export`) in `replica.rs` |
| `stockfoil::sedimentree::describe` | `history/export/export_metadata.rs` | `describe_export` | Calls `sedimentree_core::LooseCommit::new` / `Fragment::new` in `sedimentree.rs` |

### Host & caller preconditions at the integration boundary

1. **Lossless `Codec` compatibility (`codec_pair`):** `Concatenated` is proved
   compatible unconditionally. Custom codecs must losslessly round-trip member
   payload bytes (mismatches fail `verify_item` rather than admitting bad data).
2. **Persist before acknowledging (`kept_installed`, `Checkpoint`):** Only call
   `acknowledge` after durable destination storage, and persist application
   state + `Checkpoint::to_bytes()` atomically.
3. **Untrusted disk reads (`PayloadCheck` / `DecodeItem`):** Re-verify unpacked
   stored payloads with `History::check_payload` if storage is untrusted
   (native-tested, not Verus-proved).
4. **Finite integer headroom (`public_ingress_ready`, `memory_ingress_ready`,
   `draft_signing_ready`):** Graph node/edge counts must stay within `u32::MAX`
   headroom (`~4.29 billion` per document) and publication epochs below
   `u64::MAX` (`Error::Exhausted("history epoch")` on exhaustion without
   mutation).

---

## 5. Evaluating the TCB & Testing the Tooling Yourself

### A. Complete Trusted Computing Base (TCB)

1. **Toolchain & macro erasure:** Rust `1.99.1`, Verus `0.2026.11.02.8bf68ee`
   (pinned in [`verify.sh`](verify.sh)), Z3, `vstd`, and `verus_builtin_macros`.
2. **65 explicit library contracts in 4 SHA-256-pinned files** under
   [`stockfoil/src/trusted/`](../stockfoil/src/trusted/) (enforced by
   [`check_trusted.py`](check_trusted.py)):
   - **BLAKE3 — 5 contracts** ([`blake3_boundary.rs`](../stockfoil/src/trusted/blake3_boundary.rs),
     [`trusted_blake3.json`](trusted_blake3.json)): streaming `blake3::Hasher`
     computes deterministic `digest(bytes)`.
   - **Ed25519 — 3 contracts** ([`ed25519_boundary.rs`](../stockfoil/src/trusted/ed25519_boundary.rs),
     [`trusted_ed25519.json`](trusted_ed25519.json)): strict Ed25519 key parsing
     and `verify_strict` over exact byte slices.
   - **Hexane — 9 contracts** ([`hexane_boundary.rs`](../stockfoil/src/trusted/hexane_boundary.rs),
     [`trusted_hexane.json`](trusted_hexane.json)): LEB128 and RLE/boolean
     column iterators against [`hexane_model.rs`](../stockfoil/src/trusted/hexane_model.rs).
   - **Rust `std` — 48 contracts** ([`stdlib.rs`](../stockfoil/src/trusted/stdlib.rs),
     [`trusted_stdlib.json`](trusted_stdlib.json)): `BTreeMap` iterators,
     sorting/dedup, pinned key `Ord`/`Hash` laws (`author.rs`, `commit_hash.rs`,
     `history/graph/clock.rs`), `Arc` slices, and `OnceLock`/`AtomicU64`.
3. **Lockfile parity:** `check_trusted.py` verifies `Cargo.lock` and
   `verification/deps/Cargo.lock` resolve identical registry versions and
   checksums.
4. **Zero proof escapes, full-crate mounting & enforced `spec.rs` independence:**
   `check_trusted.py` scans all of `stockfoil/src/` and `verification/` to ban
   `assume`, `admit`, `external_body`, `axiom`, `verifier::external`,
   `include!`, symlinks, and out-of-tree `#[path]` outside the 4 manifests;
   verifies every non-Cargo-only module in `stockfoil/src/` is mounted by
   `verification/main.rs`; enforces that `verification/spec.rs` imports **only**
   `{author, commit_hash, trusted::blake3_boundary, trusted::ed25519_boundary}`;
   and bans internal `History` / `Admission` representation tokens
   (`event_author`, `admitted_hashes`, `topology`, `driver_view`, `NodeIdx`,
   etc.) from both `spec.rs` and `api_contracts.rs`.
5. **SHA-256 wiring pins** ([`public_api_wiring.json`](public_api_wiring.json))
   hashing every non-`verus!` production surface across `stockfoil/src/` (while
   forbidding any unlisted code outside `verus!` in all other modules).

### B. Hands-On: Four Quick Red-Team Checks

Run from `stockfoil/` (revert experiments afterward with `jj restore`):

1. **Full gate + audit self-tests (176 negative tests on `check_trusted.py`):**
   ```sh
   bash verification/verify.sh
   PYTHONDONTWRITEBYTECODE=1 python3 verification/test_trusted_audit.py
   ```
2. **Fast (~25s) iteration on `spec.rs` + `api_contracts.rs`:**
   ```sh
   args=$(python3 verification/blake3_args.py)
   mapfile -t deps <<< "$args"
   verus --crate-type lib --edition 2024 --cfg stockfoil_stdlib \
     --triggers-mode silent --multiple-errors 8 \
     --verify-only-module spec --verify-only-module api_contracts \
     --verify-only-module spec_refinement "${deps[@]}" verification/main.rs
   ```
3. **Test that `spec.rs` / `api_contracts.rs` are not vacuous:**
   - Add `ensures false` to `admitted_history_is_parent_closed` in
     [`api_contracts.rs`](api_contracts.rs), or change `author: history.event_author(h)`
     to `Author([0u8; 32])` in [`spec_refinement.rs`](spec_refinement.rs), and
     re-run step 2 -> Verus fails immediately.
4. **Test production-code & audit enforcement:**
   - Comment out `verify_strict` in
     [`stockfoil/src/admission/verify/signature_check.rs`](../stockfoil/src/admission/verify/signature_check.rs)
     and run `--verify-only-module admission::verify::signature_check` -> Verus
     rejects the broken Rust code.
   - Add `use crate::history::History;` to `verification/spec.rs` or
     `proof { assume(false); }` to `verification/spec_refinement.rs` and run
     `python3 verification/check_trusted.py` -> fails closed immediately.
