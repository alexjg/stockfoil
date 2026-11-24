# Verification reference

The five original milestones are complete within their stated scope. The
checked bodies behind public Ledger admission and Document export assembly
now verify under the documented premises. Native forwarding and error
formatting remain pinned and tested. Review the standalone mathematical specification in [spec.rs](spec.rs) and the
public Rust API refinement contracts in [api_contracts.rs](api_contracts.rs):
the full verifier checks both modules against the implementation. Start with
[GUIDE.md](GUIDE.md) for how they map to application guarantees, the public
API, and the TCB;
[PLAN.md](PLAN.md) records the scope (this is not a whole-crate proof).

## Boundaries

- [The verifier harness](main.rs) checks the same Rust bodies Cargo builds from
  `stockfoil/src/`, with `spec fn`s, `proof fn`s, and ghost types factored into
  companion `verus_proofs/` child submodules (`#[cfg(verus_keep_ghost)]`);
  specifications and ghost code are erased in ordinary builds, while any
  Cargo-only `#[cfg(not(verus_keep_ghost))]` glue lives in the same module and
  is pinned in [`public_api_wiring.json`](public_api_wiring.json). Pure
  refinements and proof consumers live in `verification/`.
- The [trust audit](check_trusted.py) enforces **65 explicit contracts**:
  [48 Rust/stdlib](trusted_stdlib.json), [5 BLAKE3](trusted_blake3.json),
  [3 Ed25519](trusted_ed25519.json), and [9 Hexane](trusted_hexane.json).
  Don't add proof escapes or weaken existing specs to get a proof to pass.
- [Wiring pins](public_api_wiring.json) guard native adapters that aren't
  yet proved, including the Sedimentree constructor calls. A pin is a review
  guardrail, not a proof. Review any change to a pinned adapter before updating
  its hash.
- The claims are about normal returns under explicit resource and host
  premises. They don't imply matching histories from equal hashes or durable
  storage from an acknowledgement. The one-file round trip uses canonical
  payload bytes, matching dependency histories, and proved codec compatibility;
  arbitrary codec or materializer behavior is not proved. A finite replay
  theorem is not a network-liveness theorem.

## Custom codec proofs

In a Verus implementation of [`Codec`](../stockfoil/src/codec.rs),
opt in with `lossless`, define the `encodes` relation, and prove the trait's
`encode` and `decode` postconditions. To compose the
[Document round trip](document_export_roundtrip.rs), also prove
[`codec_pair`](roundtrip_file.rs) for the sender and receiver: the receiver
recognizes successful sender bodies with equivalent wire metadata. The
receiving format is checked separately. See the [tagged-codec example](custom_codec_roundtrip.rs)
for both a compatibility proof and a witness of incompatibility. These are
proof consumers in the Verus harness, not runtime obligations for Rust codecs.

## Running the checks

Use Rust `1.99.1` and [Verus `0.2026.11.02.8bf68ee`](https://github.com/verus-lang/verus/releases/tag/release/0.2026.11.02.8bf68ee).
The Linux archive checksum and installation steps are in the
[Verus workflow](../.github/workflows/verus.yml). Run from the repository root
with Python 3.11+ and `cargo` from `rustup` on `PATH`. Set `VERUS_BIN` if the
pinned Verus binary isn't on `PATH`.

```sh
bash verification/verify.sh
PYTHONDONTWRITEBYTECODE=1 python3 verification/test_trusted_audit.py
cargo +1.99.1 test --workspace --locked
cargo +1.99.1 check --workspace --all-features --all-targets --locked
./scripts/ci/test-package
./scripts/ci/docs
./scripts/ci/test-fuzz
cargo +1.99.1 fmt --all -- --check
git diff --check
```

`verify.sh` runs the trust audit, the original `--no-cheating` subset, and the
full suite with the enumerated contracts. The subset overlaps the full suite.
For focused proof iteration, pass `--verify-only-module <module>` to Verus
with the same full-suite options and the dependency arguments printed by
`python3 verification/blake3_args.py`.

The mutation catalog is still available in
[`check_mutations.py`](check_mutations.py) for targeted diagnostics, outside the
[routine CI gate](PLAN.md#1-replace-the-exhaustive-mutation-gate-done).
