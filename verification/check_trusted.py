#!/usr/bin/env python3
"""Fail closed on changes to the enumerated project library assumptions.

This source audit is a review guardrail, not a Rust parser or a soundness proof.
The original suite additionally runs under Verus's own --no-cheating check.
"""
import hashlib
import json
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parent.parent
# These hashes guard production-to-proof wiring, not application assumptions.
PUBLIC_API_WIRING = {
    'stockfoil/src/lib.rs',
    'stockfoil/src/reader.rs',
    'stockfoil/src/wire.rs',
    'stockfoil/src/history/mod.rs',
    'stockfoil/src/history/publish.rs',
    'stockfoil/src/verify.rs',
    'stockfoil/src/evidence.rs',
    'stockfoil/src/admission.rs',
    'stockfoil/src/codec.rs',
    'stockfoil/src/queue.rs',
    'stockfoil/src/history/local.rs',
    'stockfoil/src/meta.rs',
    'stockfoil/src/history/ancestry.rs',
    'stockfoil/src/history/traversal.rs',
    'stockfoil/src/history/view.rs',
    'stockfoil/src/history/clock.rs',
    'stockfoil/src/ledger.rs',
    'stockfoil/src/signer.rs',
    'stockfoil/src/sedimentree.rs',
    'stockfoil/src/document.rs',
    'stockfoil/src/replica.rs',
    'stockfoil/src/drive_error.rs',
    'stockfoil/src/error.rs',
    'stockfoil/src/materialize.rs',
    'stockfoil/src/history/checkpoint.rs',
    'stockfoil/src/history/export.rs',
    'stockfoil/src/verified/mod.rs',
}
BLAKE3_DEPENDENCIES = {
    'Cargo.lock', 'stockfoil/Cargo.toml',
    'verification/deps/Cargo.toml', 'verification/deps/Cargo.lock',
    'verification/deps/src/lib.rs', 'verification/blake3_args.py',
}

HEXANE_DEPENDENCIES = BLAKE3_DEPENDENCIES | {'stockfoil/src/verified/hexane_model.rs'}

# Match the Verus proof escape hatches even if someone qualifies the name.
ESCAPE = re.compile(
    r"\b(?:assume|admit|assume_specification)\s*(?:[!(]|<|\[)"
    r"|\b(?:external_body|external_fn_specification|external_type_specification|"
    r"external_trait_specification|axiom)\b"
    r"|verifier\s*::\s*(?:external|trusted)\b"
    r"|verifier\s*::\s*verify\s*\(\s*false\s*\)"
)

# Keep verification/spec.rs completely independent of implementation modules
# (allowing only the pinned primitive key/crypto boundaries), and keep
# verification/api_contracts.rs free of internal representation helpers.
SPEC_ALLOWED_CRATE_MODULES = {'author', 'blake3_boundary', 'commit_hash', 'ed25519_boundary'}
CRATE_IMPORT = re.compile(
    r"\bcrate\s*::\s*(?:\{([^}]*)\}|([A-Za-z_][A-Za-z0-9_]*))"
)
SPEC_INTERNAL = re.compile(
    r"\b(?:event_author|event_parents|admitted_hashes|read_state|topology|"
    r"nodes_view|ids_view|owners_view|graph_view|marked|signed_drafts|"
    r"admission_safe|attested_core|inventory_boundaries_known|"
    r"inventory_keys_valid|stored_depths_valid|replay_grounded|"
    r"draft_admission_ready|received_matches|causal_from|authorized_from|"
    r"strict_ancestor|hash_stops|driver_view|session_view|verified_view|"
    r"NodeIdx|ChainId)\b"
)


def audit(root):
    wiring = json.loads((root / 'verification/public_api_wiring.json').read_text())
    if set(wiring) != PUBLIC_API_WIRING:
        raise ValueError('The public API wiring allowlist changed; review the audit policy too')
    for relative, digest in wiring.items():
        path = root / relative
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f'Public API wiring changed without review: {relative}')
    manifest = json.loads((root / 'verification/trusted_stdlib.json').read_text())
    expected = {'stockfoil/src/verified/stdlib.rs'}
    if set(manifest) != expected:
        raise ValueError('The trusted file allowlist changed; review the audit policy too')
    for relative, entry in manifest.items():
        path = root / relative
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != entry['sha256']:
            raise ValueError(f'Trusted source changed without an updated manifest: {relative}')
        dependencies = entry.get('dependencies', {})
        if set(dependencies) != {
            'stockfoil/src/verified/author_key.rs',
            'stockfoil/src/verified/commit_hash.rs',
            'stockfoil/src/verified/node_key.rs',
        }:
            raise ValueError('The key-model dependency allowlist changed; review the audit policy too')
        for dependency, digest in dependencies.items():
            path = root / dependency
            if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                raise ValueError(f'Trusted key dependency changed without an updated manifest: {dependency}')
    blake = json.loads((root / 'verification/trusted_blake3.json').read_text())
    if set(blake) != {'stockfoil/src/verified/blake3_boundary.rs'}:
        raise ValueError('The BLAKE3 boundary allowlist changed')
    for relative, entry in blake.items():
        path = root / relative
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != entry['sha256']:
            raise ValueError(f'Trusted BLAKE3 boundary changed: {relative}')
        if set(entry['dependencies']) != BLAKE3_DEPENDENCIES:
            raise ValueError('The BLAKE3 dependency allowlist changed')
        for dependency, digest in entry['dependencies'].items():
            path = root / dependency
            if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                raise ValueError(f'Pinned BLAKE3 dependency changed: {dependency}')
    ed = json.loads((root / 'verification/trusted_ed25519.json').read_text())
    if set(ed) != {'stockfoil/src/verified/ed25519_boundary.rs'}:
        raise ValueError('The Ed25519 boundary allowlist changed')
    for relative, entry in ed.items():
        path = root / relative
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != entry['sha256']:
            raise ValueError(f'Trusted Ed25519 boundary changed: {relative}')
        if set(entry['dependencies']) != BLAKE3_DEPENDENCIES:
            raise ValueError('The Ed25519 dependency allowlist changed')
        for dependency, digest in entry['dependencies'].items():
            path = root / dependency
            if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                raise ValueError(f'Pinned Ed25519 dependency changed: {dependency}')
    hexane = json.loads((root / 'verification/trusted_hexane.json').read_text())
    if set(hexane) != {'stockfoil/src/verified/hexane_boundary.rs'}:
        raise ValueError('The Hexane boundary allowlist changed')
    for relative, entry in hexane.items():
        path = root / relative
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != entry['sha256']:
            raise ValueError(f'Trusted Hexane boundary changed: {relative}')
        if set(entry['dependencies']) != HEXANE_DEPENDENCIES:
            raise ValueError('The Hexane dependency allowlist changed')
        for dependency, digest in entry['dependencies'].items():
            path = root / dependency
            if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != digest:
                raise ValueError(f'Pinned Hexane dependency changed: {dependency}')
    # Artifact helpers must exercise the same actual registry packages as native
    # Stockfoil, not a differently resolved implementation with reviewed SHA pins.
    native = tomllib.loads((root / 'Cargo.lock').read_text())['package']
    isolated = tomllib.loads((root / 'verification/deps/Cargo.lock').read_text())['package']
    packages = {(p['name'], p['version'], p.get('checksum')) for p in native}
    for package in isolated:
        if package.get('source', '').startswith('registry+'):
            identity = (package['name'], package['version'], package.get('checksum'))
            if identity not in packages:
                raise ValueError(f'Library dependency not matched to native lock: {identity[0]} {identity[1]}')
    manifest.update(ed)
    manifest.update(blake)
    manifest.update(hexane)
    roots = [root / 'stockfoil/src/verified', root / 'verification']
    for directory in roots:
        for path in directory.rglob('*.rs'):
            relative = str(path.relative_to(root))
            if path.is_symlink():
                raise ValueError(f'Symlink in proof sources: {relative}')
            source = path.read_text()
            if relative not in manifest and ESCAPE.search(source):
                raise ValueError(f'Unlisted trusted declaration in {relative}')
            if relative in {'verification/spec.rs', 'verification/api_contracts.rs'}:
                coupled = SPEC_INTERNAL.search(source)
                if coupled:
                    raise ValueError(
                        f'Spec coupled to internal History representation in {relative}: {coupled.group(0)}'
                    )
            if relative == 'verification/spec.rs':
                for braced, single in CRATE_IMPORT.findall(source):
                    entries = [single] if single else braced.split(',')
                    for entry in entries:
                        head = entry.strip().split('::', 1)[0].split(' ', 1)[0].strip()
                        if head and head not in SPEC_ALLOWED_CRATE_MODULES:
                            raise ValueError(
                                f'Standalone spec imports implementation module in {relative}: {head}'
                            )
            # The harness must not silently import proofs from unaudited files.
            if re.search(r'\binclude\s*!', source):
                raise ValueError(f'Unaudited include in {relative}')
            for target in re.findall(r'#\[path\s*=\s*"([^"]+)"\]', source):
                resolved = (path.parent / target).resolve()
                if not any(resolved.is_relative_to(d.resolve()) for d in roots):
                    raise ValueError(f'Proof import outside audited roots: {relative}: {target}')
    return sum(len(entry['contracts']) for entry in manifest.values())


if __name__ == '__main__':
    try:
        count = audit(ROOT)
    except (ValueError, KeyError, OSError) as error:
        raise SystemExit(str(error)) from error
    print(f'Trust audit passed: {count} explicit library contracts ({count - 17} Rust/stdlib + 5 BLAKE3 + 3 Ed25519 + 9 Hexane; not proofs).', flush=True)
