# Reading and Auditing Stockfoil's Formal Verification

This guide explains how Stockfoil's Verus proofs fit together, how
[`spec.rs`](spec.rs) is decoupled from internal implementation details via
`AbstractHistory`, how each chapter maps to application-level guarantees and the
public Rust API, and how to audit the Trusted Computing Base (TCB) and test that
the prover and audit tooling are actually working.

---

## 1. How Verification Works in Stockfoil (Shared Production Code)

A common pitfall in formal verification is proving a standalone model while
shipping separate handwritten production code that can drift from the model.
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
  -> zero Verus runtime deps            -> Z3 checks 2,800+ proof obligations
```

- **Production builds (`cargo`)** compile `stockfoil/src/verified/` directly.
  The macro crate `verus_builtin_macros` strips `spec fn`, `proof fn`,
  `requires`, `ensures`, `invariant`, `Ghost`, and `Tracked` tokens at macro
  expansion time, leaving ordinary Rust code.
- **Verification runs (`verification/verify.sh`)** invoke the pinned Verus
  compiler on [`main.rs`](main.rs), which mounts those same
  `stockfoil/src/verified/*.rs` files together with refinement modules in
  `verification/`—culminating in [`spec.rs`](spec.rs).

---

## 2. How `spec.rs` Stays Decoupled from Implementation Shifts (`AbstractHistory`)

Internal modules in `stockfoil/src/verified/` prove invariants over dense
`NodeIdx` arrays, single-author chain tables, persistent AVL `Clock`s, and
64-author bitmasks. If [`spec.rs`](spec.rs) called those internal representation
helpers directly, you would have to read other files to understand the spec—and
worry whether an internal refactor silently changed what a spec helper meant.

Instead, [`spec.rs`](spec.rs) uses **state-machine / view refinement**:

### A. A standalone mathematical state model inside `spec.rs`

At the top of Chapter 1 in [`spec.rs`](spec.rs), a replica's commit graph is
defined using only public value types (`CommitHash`, `Author`):

```rust
pub struct CommitRecord {
    pub author: Author,
    pub parents: Seq<CommitHash>, // ordered, preserving duplicates
}

pub struct AbstractHistory {
    pub commits: Map<CommitHash, CommitRecord>, // all delivered commits (admitted + drafts)
    pub admitted: Set<CommitHash>,              // cryptographically admitted subset
}
```

Every domain property in `spec.rs`—`contains_records`, `includes_admitted`,
`parent_closed`, `history_extends`, `valid_causal_path`, `reaches_in`,
`canonical_fragment_boundary`, `fragment_fits_history`, `operation_installed`,
`causal_past_of`, `write_permission_allows`, `authorized_past_of`,
`causally_equivalent`—is an **`open spec fn` over `AbstractHistory` right inside
`spec.rs`**. You never have to open another file to see what authorship,
parent closure, causal paths, fragment boundaries, or write frontiers mean.

### B. One closed abstraction boundary (`history_model`), pinned on both ends

[`spec_refinement.rs`](spec_refinement.rs) defines a **closed** abstraction
function `model(&History) -> AbstractHistory` (exposed in `spec.rs` as
`history_model(history)`). Because `model` is `closed` outside
`spec_refinement.rs`, even Z3 cannot peek at `History`'s private fields when
checking `spec.rs`.

Why don't you have to worry if `History`'s internal layout changes later (or
even if someone accidentally broke `model` during a refactor)? Because
`spec.rs` pins `history_model` to concrete Rust inputs and outputs on **both
ends of a commit's lifecycle**:

1. **Empty base case (`empty_history`, `new_ledger`, `new_document`):** With
   **zero preconditions**, constructors produce `empty_abstract_history()`
   (`commits == Map::empty()`, `admitted == Set::empty()`).
2. **Write / ingress end (`publish_local_commit`, `commit_in_document`,
   `offer_to_ledger`):**
   - Publishing a local draft inserts the exact
     `CommitRecord { author, parents }` into `commits` if the hash is new, or
     leaves `AbstractHistory` unchanged if the hash already existed
     (`draft_record_inserted`).
   - Admitting a byte-authenticated network offer (`verify_item` ->
     `offer_to_ledger`) adds every member `hashes[i]` to `admitted` **and**
     proves `commits[hashes[i]] == CommitRecord { author: members[i].author,
     parents: resolve_member_parents(...) }` (`operation_installed`), while
     preserving all previously delivered `CommitRecord`s (`history_extends`).
3. **Read / egress end (`observe_commit`, `observe_strict_ancestor`,
   `query_ancestry`):**
   - `History::is_admitted(&h)` returns `m.admitted.contains(*h)`.
   - `Ledger::author_of(&h)` returns `m.commits[h].author` (`None` iff absent).
   - `Ledger::parents(&h)` returns `m.commits[h].parents` (`None` iff absent).
   - `History::is_ancestor(&a, &d)` returns `*a != *d && reaches_in(m, *a, *d)`.
   - `Ledger::ancestry` / `Ancestry::participates` returns `causal_past_of` and
     `authorized_past_of` on `m`.

Because both ingress and egress are pinned in `spec.rs` against plain public
values (`Author`, `Vec<CommitHash>`, `bool`), **no internal representation shift
can silently change observable behavior**: if `model` lied about authors, either
the write-side proof (`operation_installed` / `draft_record_inserted`) or the
read-side proof (`observe_commit`) would immediately fail.

Moreover, [`check_trusted.py`](check_trusted.py) (`SPEC_INTERNAL`) mechanically
rejects `verification/spec.rs` if anyone reintroduces internal `History`
representation identifiers (`event_author`, `admitted_hashes`, `topology`,
`read_state`, `admission_safe`, `NodeIdx`, etc.).

### C. Inductive carry-forward invariants vs. external caller premises

Why do theorems like `admitted_history_is_parent_closed` or `capture_export`
write `requires valid_history(history)`? Could `valid_history` hide an unproved
assumption?

**No—because `valid_history` forms a closed inductive loop inside `spec.rs`:**

1. **Base case (`requires` nothing):** `empty_history()`, `new_ledger(...)`, and
   `new_document(...)` construct concrete instances with **empty `requires`**
   and prove `ensures valid_history(...)` and `draft_signing_ready(...)`—proving
   the invariant is satisfiable (never `false`).
2. **Inductive step (`old` -> `final`):** Verified mutations
   (`publish_local_commit`, `commit_in_document`, `sign_local`,
   `offer_to_ledger`, `receive_into_document`, `sign_document_drafts`,
   `receive_complete_export`) preserve `valid_history` (and
   `draft_signing_ready`).
3. **Observation step (`valid_history` -> open `AbstractHistory` `ensures`):**
   Theorems (`admitted_history_is_parent_closed`, `retained_replay_order`,
   `capture_export`, `signed_view`, `query_ancestry`) derive open properties on
   `AbstractHistory` from `valid_history`.

By contrast, **external caller/host premises**—conditions about inputs outside
`History`—*do* matter at your application boundary; Section 4 lists all of them.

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
    `build_local_commit`, `publish_local_commit`, `commit_in_document`,
    `check_commit_signature`):** Defines the exact wire v1 BLAKE3 hash over
    bijou64 parent count, ordered 32-byte parent hashes (with duplicates
    preserved), 32-byte author public key, and BLAKE3 payload digest, plus
    strict Ed25519 verification over the raw 32-byte commit hash.
  - **Chapter 3 (`verify_item`, `bytes_authenticate`,
    `signatures_cover_members`, `in_bundle_reaches_step`):** Proves that
    decoding an untrusted wire item with *any* `MemoryDecoder` (`Codec`)
    recomputes every member's `v1_commit_hash` from the decoded canonical bytes,
    verifies every Ed25519 signature row, and checks **transitive same-author
    coverage**: every member `i` in a compacted bundle must reach an evidence
    signature by `members[i].author` along internal bundle parent links. Alice's
    signature near the tip of a fragment authenticates Alice's ancestors in that
    fragment, and can **never** authenticate a commit claiming Bob as author.
  - **Chapter 3 & 4 (`existing_members_match`, `operation_installed`,
    `history_extends`):** Known commit records in `AbstractHistory.commits` are
    immutable; re-receiving a known hash with a different author or different
    ordered parents is rejected, and newly admitted offers install their exact
    verified `CommitRecord`s.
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
    `admitted_history_is_parent_closed`):** Every parent slot of every commit in
    `m.admitted` is itself in `m.admitted` (and `m.admitted ⊆ m.commits.dom()`).
  - **Chapter 2 (`sign_local`):** Signing local drafts leaves `m.commits`
    unchanged, only admits commits/fragments whose prerequisites and coverage
    are complete, drains newly certifiable signed drafts to a fixpoint,
    preserves `parent_closed`, and leaves `History` untouched on any error
    (including `u64::MAX` epoch exhaustion).
  - **Chapter 3 (`check_placement`, `fragment_fits_history`, `commit_depth`,
    `at_or_below_boundary`, `unblocked_path_to_stop`,
    `canonical_fragment_boundary`):** A received fragment is `Ready` **if and
    only if** all external parents and declared boundary hashes are in
    `m.admitted` *and* `boundary == canonical_fragment_boundary(m, external,
    commit_depth(head))`—the exact first causal ancestors along paths from
    `external` whose leading-zero byte count (`commit_depth`) is `>=` the
    fragment head's depth.

### Guarantee 3: Out-of-order network arrival parks safely and bounds memory

- **Application question:** *"Over Subduction, fragments and commits arrive in
  arbitrary network order. What happens when items arrive before their
  parents/boundaries, or when a peer floods me with unresolvable items?"*
- **Where to look in `spec.rs`:**
  - **Chapter 4 (`offer_to_ledger`, `ledger_outcome`, `operation_installed`,
    `parked_without_eviction`, `reported_eviction`, `reports_operation`):**
    - Byte/signature verification (`verify_item`) runs *before* touching
      `History` or the parking queue, so garbage bytes cannot consume queue
      slots.
    - When dependencies are missing (`Received::Waiting(dep)`), `History` is
      untouched, `!m.admitted.contains(dep)`, all existing parked items stay at
      their ages, and no `Bind` IDs are consumed yet.
    - When the bounded queue is full (`Received::Evicted { waiting, evicted }`),
      `History` is untouched and the exact oldest parked entry (or the incoming
      item when `max_parked == 0`) is evicted and reported.
    - When dependencies arrive (`Received::Admitted { items, .. }`),
      `operation_installed(after_m, input)` installs the exact `CommitRecord`s
      and `admitted` memberships, `items[0]` reports the exact `ItemId` and
      ordered member hashes, and newly unblocked parked items are drained so no
      remaining parked entry waits on an already-admitted commit.
  - **Chapter 4 (`new_document`, `receive_into_document`,
    `sign_document_drafts`):** Proves in-memory `Document<C>` additionally
    maintains reference-counted staging isolation across shared `ItemId`s.

### Guarantee 4: Compaction never strands peers, and incremental sync converges

- **Application question:** *"After compacting thousands of commits into
  fragments and retiring superseded items, can a new or lagging peer still sync
  via `export(&cursor)`? Will two peers converge to the exact same commit
  graph?"*
- **Where to look in `spec.rs`:**
  - **Chapter 5 (`retained_replay_order`, `certificate_prerequisites`):**
    Compaction archives superseded certificates instead of discarding their
    cryptographic evidence. Compact + archived certificates cover *exactly*
    `m.admitted` in a dependency-first sequence where every `CommitHash`
    prerequisite (external parent or fragment boundary) appears in an earlier
    certificate.
  - **Chapter 5 (`capture_export`, `export_filters_cursor`,
    `replayable_in_plan_order`, `acknowledge_export_slot`,
    `persist_and_restore_cursor`):** `export(&cursor)` infallibly omits
    already-acknowledged items and orders the remaining items so every external
    parent and fragment boundary is either already in `initial.admitted` (via
    `kept_installed`) or appears earlier in the plan.
  - **Chapter 5 (`assemble_document_export`, `codec_pair`,
    `concatenated_codecs_compatible`, `dependency_pasts_agree`,
    `matching_existing_records`, `receive_complete_export`,
    `export_then_receive`):** Encoding a plan slot via `Document::export_item`
    and receiving those bytes under any compatible lossless `Codec`
    (`Concatenated` satisfies `codec_pair` unconditionally) installs the exact
    exported `CommitRecord`s (`contains_records`).
  - **Chapter 5 (`deliver_export_delta`, `installed_delta_covers_snapshot`,
    `fixed_union_agrees`):** Delivering the delta across `Ledger`'s queue/drain
    establishes `includes_admitted`, and symmetric snapshot exchange between two
    `AbstractHistory` states converges to identical `admitted` sets and
    identical `CommitRecord`s (`fixed_union_agrees`).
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
    `m.admitted`, never leaking unsigned local drafts.
  - **Chapter 6 (`causal_past_of`, `write_permission_allows`,
    `authorized_past_of`, `query_ancestry`):** Defines the write-frontier rule
    directly over `AbstractHistory` (`Denied`, `Unbounded`, and
    `Bounded(frontier)` = reaching at least one `frontier` head *inside*
    `causal_past_of(m, heads)`) and proves `Ledger::ancestry`,
    `Ancestry::contains`, and `Ancestry::participates` return those exact sets.
  - **Chapter 6 (`causally_equivalent`, `selected_view_agrees`):** Pure
    `AbstractHistory` theorem proving any two commit graphs with the same
    commits, authors, and parent sets compute the **exact same
    `authorized_past_of` set** for every `heads` and `WritePermissions`.
  - **Chapter 6 (`persist_and_restore_checkpoint`, `update_materialization`,
    `describe_export`):** `Checkpoint::to_bytes` / `from_bytes` round-trips
    `Follow`, view cursors, payload rejections, and `InProgress` state without
    loss; `Materialization::update` drives your `Materializer` until
    `Materialization::is_current` holds; `stockfoil::sedimentree::describe`
    projects exact head, parents, boundary, and nonzero-depth checkpoints.
- **What is not proved:** Your `Materializer`'s own CRDT state-folding logic.

---

## 4. How `spec.rs` Relates to the Main Public Rust API

| Public API type & methods | Verified implementation (`stockfoil/src/verified/`) | Top-level contract in `spec.rs` | Unverified native wrapper (`public_api_wiring.json`) |
| --- | --- | --- | --- |
| `History::new`, `is_admitted`, `is_ancestor`, `epoch` | `history.rs`, `admission_state.rs`, `publication.rs` | `empty_history`, `observe_commit`, `observe_strict_ancestor` | Simple iterators (`lookup`, `parents`, `heads`, `drafts`, `traverse`) in `history/mod.rs` |
| `History::begin_commit`, `CommitBuilder`, `publish_commit`, `sign` | `commit_builder.rs`, `publication.rs`, `draft_admission.rs` | `build_local_commit`, `publish_local_commit`, `check_commit_signature`, `sign_local` | None (`pub fn` directly in `verified/`) |
| `History::ancestry`, `commits_since`, `Ancestry`, `Commits` | `history.rs`, `captured.rs`, `local_queries.rs`, `commits.rs`, `canonical_order.rs` | `query_ancestry`, `selected_view_agrees` | 3-line re-exports (`history/ancestry.rs`, `history/traversal.rs`) |
| `History::export`, `export_item`, `ExportPlan`, `ExportCursor` | `replay_delta.rs`, `export_plan.rs`, `export_item.rs`, `export_cursor.rs` | `retained_replay_order`, `capture_export`, `acknowledge_export_slot`, `persist_and_restore_cursor` | `from_items` / `items` iterators (`history/export.rs`) |
| `History::check_payload` (`PayloadCheck`), `History::decode_item` (`DecodeItem`) | **Not Verus-verified** (native code in `history/local.rs` and `decode.rs`) | Out of Verus scope (see note below) | Tested by Cargo unit & fuzz suites |
| `Ledger::new`, `author_of`, `parents`, `view`, `ancestry`, `set_permissions` | `ledger.rs`, `document_ingress.rs`, `local_queries.rs` | `new_ledger`, `observe_commit`, `signed_view`, `query_ancestry` | Builder helpers (`with_limits`, `with_max_parked`, `heads`) in `ledger.rs` |
| `Ledger::begin_receive`, `begin_receive_with`, `Admission`, `Ledger::admit` | `ledger_ingress.rs`, `admission_value.rs`, `verifier_stream.rs`, `ledger_admit.rs` | `start_receive`, `verify_item`, `check_placement`, `offer_to_ledger` | 1-line `Ledger::admit` -> `admit_checked` forwarder in `ledger.rs` |
| `Ledger::commit`, `sign_drafts`, `attach_signature`, `export`, `export_item` | `publication.rs`, `ledger_sign.rs`, `replay_delta.rs`, `ledger_export.rs` | `publish_local_commit`, `sign_local`, `capture_export`, `deliver_export_delta` | 5-line `Unstaged` wrapper & `public_export_error` projection in `ledger.rs` |
| `Codec`, `Concatenated` | `codec.rs` | `codec_pair`, `concatenated_codecs_compatible` | 1-line re-export (`codec.rs`) |
| `Document::new`, `commit`, `sign_drafts`, `attach_signature`, `receive`, `export`, `export_item`, `Export` | `document.rs`, `document_ingress.rs`, `document_commit.rs`, `document_publication.rs`, `document_receive.rs`, `document_export.rs` | `new_document`, `commit_in_document`, `sign_document_drafts`, `receive_into_document`, `assemble_document_export`, `export_then_receive` | Thin method forwarders & `Error::Codec(e.to_string())` formatting in `document.rs` |
| `Materialization`, `Batch`, `Event`, `Checkpoint` | `materialization_*.rs`, `batch_protocol.rs`, `checkpoint.rs`, `checkpoint_codec.rs` | `persist_and_restore_checkpoint`, `update_materialization` | `Applied::reject` String conversion in `materialize.rs` |
| `Replica<C, M>` (`new`, `commit`, `change`, `sign_drafts`, `receive`, `set_permissions`, `update`, `export`, `checkout`) | `replica_drive.rs` + `Document` + `Materialization` | Composes `Document` contracts + `update_materialization` | Struct wrapper delegating each method to `replica_drive::*` in `replica.rs` |
| `stockfoil::sedimentree::describe` | `export_metadata.rs` | `describe_export` | Calls `sedimentree_core::LooseCommit::new` / `Fragment::new` in `sedimentree.rs` |

### Application & host preconditions to check when integrating Stockfoil

1. **Custom `Codec` losslessness and version compatibility (`codec_pair`):**
   `Concatenated` is proved compatible via `concatenated_codecs_compatible`. A
   custom `Codec` must losslessly round-trip each member's canonical payload
   bytes (otherwise receivers reject items during `verify_item` hash checking,
   stalling sync rather than admitting corrupt data).
2. **Persist before acknowledging (`kept_installed`, `Checkpoint`):** Only call
   `ExportPlan::acknowledge(i)` after the destination has durably stored the
   item, and persist application state + `Checkpoint::to_bytes()` atomically
   after completing a `Materialization` batch.
3. **Out-of-core storage reads (`PayloadCheck` / `DecodeItem`):** Verify
   untrusted disk reads with `History::check_payload` (note: `PayloadCheck` and
   `DecodeItem` are small native modules covered by unit/fuzz tests, not Verus
   proofs).
4. **Finite integer headroom:** Graph node/edge counts are bounded below
   `u32::MAX` (`~4.29 billion` per document) and epochs below `u64::MAX`
   (exhaustion returns `Err(Error::Exhausted("history epoch"))` cleanly without
   mutating state).

---

## 5. How to Trust (and Test) the Verus Output

Here is the complete Trusted Computing Base (TCB) to evaluate, followed by
hands-on checks to confirm that the prover and audit gates catch false claims
and bugs.

### A. What is in the Trusted Computing Base (TCB)?

1. **The Verus + Rust + Z3 toolchain and macro erasure:**
   - Rust `1.99.1` and Verus `0.2026.11.02.8bf68ee` (pinned in
     [`verify.sh`](verify.sh) and [`.github/workflows/verus.yml`](../.github/workflows/verus.yml)),
     plus `vstd` and `verus_builtin_macros`.
2. **Exactly 65 external library contracts in 4 SHA-256-pinned files** (enforced
   by [`check_trusted.py`](check_trusted.py)):
   - **BLAKE3 — 5 contracts** ([`blake3_boundary.rs`](../stockfoil/src/verified/blake3_boundary.rs),
     [`trusted_blake3.json`](trusted_blake3.json)): Models `blake3::Hasher`
     (`new`, `update`, `finish`, `clone`) as computing deterministic
     `digest(bytes: Seq<u8>) -> [u8; 32]`. Unit-tested against `blake3::hash`.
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
   [`check_trusted.py`](check_trusted.py) verifies that `blake3`,
   `ed25519-dalek`, and `hexane` resolve to the **exact same version and
   registry SHA-256 checksum** in Verus runs and native Cargo builds.
4. **Zero proof escapes & enforced `AbstractHistory` spec isolation:**
   [`check_trusted.py`](check_trusted.py) scans every `.rs` file under
   `stockfoil/src/verified/` and `verification/`, failing closed on any unlisted
   `assume`, `admit`, `assume_specification`, `external_body`,
   `external_fn_specification`, `external_type_specification`,
   `external_trait_specification`, `axiom`, `verifier::external`,
   `verifier::trusted`, `verifier::verify(false)`, `include!`, symlinks, or
   out-of-tree `#[path = "..."]`—and additionally rejects `verification/spec.rs`
   if it references internal `History` representation tokens (`event_author`,
   `admitted_hashes`, `topology`, `read_state`, `admission_safe`, `NodeIdx`,
   etc.).
5. **The 27 SHA-256 wiring pins** ([`public_api_wiring.json`](public_api_wiring.json)):
   Every native wrapper file in `stockfoil/src/` has its SHA-256 digest pinned
   so no native adapter can silently diverge from the verified core without
   review.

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
- `2800+ verified, 0 errors` on the full suite (including `spec.rs`).

`test_trusted_audit.py` runs **172 negative tests** against `check_trusted.py`
itself (including forged `assume`/`admit`/`external_body` tokens, tampered
SHA-256 pins, mismatched `Cargo.lock` versions, symlink/`#[path]` escapes, and
coupling `spec.rs` back to internal `History` identifiers).

#### 2. Fast single-module command (~25 seconds) for testing `spec.rs`

```sh
args=$(python3 verification/blake3_args.py)
mapfile -t deps <<< "$args"
verus --crate-type lib --edition 2024 --cfg stockfoil_stdlib \
  --triggers-mode silent --multiple-errors 8 \
  --verify-only-module spec --verify-only-module spec_refinement \
  "${deps[@]}" verification/main.rs
```

#### 3. Test that `AbstractHistory` and `spec.rs` cannot be lied to

Try either of these experiments:

- **Falsify a postcondition in `spec.rs`:** In `empty_history()`, change
  `history_model(&history) == empty_abstract_history()` to
  `history_model(&history) != empty_abstract_history()`, or in
  `admitted_history_is_parent_closed`, add `ensures false`, and re-run step 2 ->
  Verus rejects it with `error: postcondition not satisfied`.
- **Try corrupting `model` in `spec_refinement.rs`:** Change
  `author: history.event_author(h)` inside `spec_refinement::model` to a dummy
  `author: Author([0u8; 32])` and re-run step 2 -> Verus immediately fails
  **both** the read-side bridge (`observe_commit_matches_model`) **and** the
  write-side bridges (`publish_commit_model_effect`,
  `installed_matches_abstract`)!

#### 4. Test that Verus checks real production Rust code & `check_trusted.py` catches escapes

- **Break production Rust code:** In
  [`stockfoil/src/verified/signature_check.rs`](../stockfoil/src/verified/signature_check.rs),
  comment out `if !key.verify_strict(&hash.0, &signature.0) { return Err(...); }`
  and run `--verify-only-module signature_check` -> Verus immediately rejects
  the broken Rust implementation.
- **Try coupling `spec.rs` or sneaking in `assume(false)`:** Add
  `// event_author` to `verification/spec.rs` or `proof { assume(false); }` to
  `verification/spec_refinement.rs` and run `python3 verification/check_trusted.py`
  -> it fails immediately naming the violation.

Revert any experiment with `jj restore`.
