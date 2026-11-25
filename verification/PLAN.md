# Verification plan: public API glue

All five original milestones are complete under their stated premises: history
and certificates, local assembly and signing, streaming receive and publication,
export and wire round trips, and finite replay and Sedimentree projection.
[spec.rs](spec.rs) is the checked review surface: its `requires` and `ensures`
clauses state the top-level guarantees, and the full Verus run checks them
against the actual checked bodies. This is not a whole-crate proof. The
milestone record remains at `057029c9`; [PROGRESS.md](PROGRESS.md) records
the trust boundary and checks.

## 1. Replace the exhaustive mutation gate (done)

The [Verus workflow](../.github/workflows/verus.yml) runs
`bash verification/verify.sh` on pushes and PRs instead of invoking the full
mutation sweep. It retains the trust and wiring audit tests, Rust tests, and
formatting checks. The full verifier and its `--no-cheating` subset still run.

Use **proof composition and focused public-API regressions** as the default
validation for glue changes. Prove that the actual adapter establishes the
kernel's premises and preserves its outcomes; don't add a precondition that
no production caller establishes. Test observable results on both a normal
path and representative rejected or deferred inputs. Use existing regression
fixtures where they already cover the boundary.

The standalone mutation catalog (`check_mutations.py`) and fuzz crate (`fuzz/`)
have been retired now that the Verus proofs, concrete witness examples, and
trust-audit self-tests cover the specification and public API boundaries.

## 2. Verify the Ledger admission adapter

The [checked Ledger ingress body](../stockfoil/src/verified/ledger_ingress.rs)
now verifies receiver format selection, admission construction, and the public
bind handoff to the actual history and queue. It forwards the kernel result,
including exact parked/evicted identity and the receipt for a freshly installed
offer, under explicit ingress and resource premises. The native
[`Ledger::admit`](../stockfoil/src/ledger.rs) forwarding call is pinned and tested.
A proof consumer composes the first receive from an initialized Ledger; broader
caller chains must still supply their actual queue and history-progress bounds.

Public regressions check that parking does not bind, released receipts report
exact items and ordered member hashes, and foreign-history or malformed bind
inputs do not publish the rejected item.

## 3. Verify Document export assembly (done within scope)

The [Ledger envelope](../stockfoil/src/verified/ledger_export.rs) ties the
header, metadata, and ordered handles to one plan slot. The [Document export
body](../stockfoil/src/verified/document_export.rs) resolves those handles in
member order, calls the codec only after resolution succeeds, and appends its
body to that header. The native adapters retain the original slot, storage,
and codec errors and header-width panic. They only project the public result
and format errors.

The [round-trip consumer](document_export_roundtrip.rs) uses the bytes from
actual Document assembly. It works with separate sender and receiver codecs
that satisfy the opt-in lossless contract and a directed compatibility proof:
the receiver recognizes the sender's body with wire-reconstructed metadata.
`Concatenated` is a checked specialization, and the [tagged codec example](custom_codec_roundtrip.rs)
instantiates the same theorem. Matching `FormatId`s do not imply codec
compatibility. Writer widths, canonical stored payloads, trusted format,
and receiver premises are explicit. Export and acknowledgement do not
establish durable storage.

## Scope and done criteria

Move nontrivial glue into shared verified bodies so the proof covers the code
used by the public API. Leave genuinely mechanical forwarding small, pinned,
and tested. Preserve public behavior, wire formats, and the existing
65-contract trust boundary. Each step should identify which public boundary
is now proved, which wiring is still only reviewed, and which host premises
remain explicit. Run the [baseline checks](PROGRESS.md#running-the-checks).

The [out-of-core stored-item read path](../stockfoil/src/decode.rs) is separate
work, not just glue. Upstream selection and network liveness remain out of scope.
