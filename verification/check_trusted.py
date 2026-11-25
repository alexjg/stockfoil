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

# Files in stockfoil/src/ that are Cargo-only (not mounted by verification/main.rs).
PURE_CARGO_FILES = {
    'stockfoil/src/decode.rs',
    'stockfoil/src/lib.rs',
    'stockfoil/src/sedimentree.rs',
}

# Files in stockfoil/src/ whose non-verus! production surface (module wiring,
# re-exports, and #[cfg(not(verus_keep_ghost))] adapters) is SHA-256-pinned.
PUBLIC_API_WIRING = PURE_CARGO_FILES | {
    'stockfoil/src/admission/mod.rs',
    'stockfoil/src/admission/verify/mod.rs',
    'stockfoil/src/history/export/mod.rs',
    'stockfoil/src/history/graph/mod.rs',
    'stockfoil/src/history/publish/mod.rs',
    'stockfoil/src/history/walk/mod.rs',
    'stockfoil/src/materialize/steps/mod.rs',
    'stockfoil/src/author.rs',
    'stockfoil/src/commit_hash.rs',
    'stockfoil/src/document/mod.rs',
    'stockfoil/src/drive_error.rs',
    'stockfoil/src/error.rs',
    'stockfoil/src/history/publish/commit_builder.rs',
    'stockfoil/src/history/core.rs',
    'stockfoil/src/history/data.rs',
    'stockfoil/src/history/export/export_cursor.rs',
    'stockfoil/src/history/export/export_item.rs',
    'stockfoil/src/history/mod.rs',
    'stockfoil/src/history/graph/tree.rs',
    'stockfoil/src/ledger/mod.rs',
    'stockfoil/src/materialize/checkpoint.rs',
    'stockfoil/src/materialize/feedback.rs',
    'stockfoil/src/materialize/mod.rs',
    'stockfoil/src/materialize/view.rs',
    'stockfoil/src/meta.rs',
    'stockfoil/src/queue.rs',
    'stockfoil/src/replica.rs',
    'stockfoil/src/signature.rs',
    'stockfoil/src/signer.rs',
    'stockfoil/src/trusted/mod.rs',
    'stockfoil/src/wire/mod.rs',
    'stockfoil/src/write_permissions.rs',
}

TEST_ONLY_FILES = {
    'stockfoil/src/history/authorized_visibility.rs',
    'stockfoil/src/history/canonical_changes_tests.rs',
    'stockfoil/src/history/reference_tests.rs',
}

BLAKE3_DEPENDENCIES = {
    'Cargo.lock',
    'stockfoil/Cargo.toml',
    'verification/blake3_args.py',
    'verification/deps/Cargo.lock',
    'verification/deps/Cargo.toml',
    'verification/deps/src/lib.rs',
}

HEXANE_DEPENDENCIES = BLAKE3_DEPENDENCIES | {'stockfoil/src/trusted/hexane_model.rs'}

# Match the Verus proof escape hatches even if someone qualifies the name.
# Exclude `fn admit(` and `.admit(` (Ledger's public method name).
ESCAPE = re.compile(
    r"\b(?:assume|assume_specification)\s*(?:[!(]|<|\[)"
    r"|(?<!\bfn )(?<!\.)\badmit\s*(?:!|\(\s*\)|<|\[)"
    r"|\b(?:external_body|external_fn_specification|external_type_specification|"
    r"external_trait_specification|axiom)\b"
    r"|verifier\s*::\s*(?:external|trusted)\b"
    r"|verifier\s*::\s*verify\s*\(\s*false\s*\)"
)

# Keep verification/spec.rs completely independent of implementation modules
# (allowing only the pinned primitive key/crypto boundaries), and keep
# verification/api_contracts.rs free of internal representation helpers.
SPEC_ALLOWED_CRATE_PREFIXES = (
    'author',
    'commit_hash',
    'trusted::blake3_boundary',
    'trusted::ed25519_boundary',
)
CRATE_IMPORT = re.compile(
    r"\bcrate\s*::\s*(?:\{([^}]*)\}|([A-Za-z_][A-Za-z0-9_:]*))"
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

UNVERIFIED_ITEM = re.compile(
    r"(?:^|\n)\s*(?:pub(?:\([^)]*\))?\s+)?(?:mod|fn|impl|struct|enum|trait|type|const|static|macro_rules!)\b"
    r"|(?:^|\n)\s*pub(?:\([^)]*\))?\s+use\b"
)


_TOKEN_RE = re.compile(r"""//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|[{}]""")
_SEMI_OR_BRACE_RE = re.compile(r"""//[^\n]*|/\*[\s\S]*?\*/|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|[;{]""")
_COMMENT_OR_STR_RE = re.compile(r'(//[^\n]*|/\*[\s\S]*?\*/)|("(?:\\.|[^"\\])*")')


def _skip_balanced_braces(text: str, open_index: int) -> int:
    depth = 0
    for match in _TOKEN_RE.finditer(text, open_index):
        tok = match.group(0)
        if tok == '{':
            depth += 1
        elif tok == '}':
            depth -= 1
            if depth == 0:
                return match.end()
    raise ValueError('Unbalanced braces while scanning source')


def _strip_comments(text: str) -> str:
    return _COMMENT_OR_STR_RE.sub(lambda m: '\n' if m.group(1) else m.group(2), text)


def _strip_cfg_attr_items(text: str, pattern: str) -> str:
    regex = re.compile(pattern)
    while True:
        match = regex.search(text)
        if not match:
            break
        pos = len(text)
        for tok_match in _SEMI_OR_BRACE_RE.finditer(text, match.end()):
            tok = tok_match.group(0)
            if tok == ';':
                pos = tok_match.end()
                break
            if tok == '{':
                pos = _skip_balanced_braces(text, tok_match.start())
                break
        text = text[:match.start()] + text[pos:]
    return text


def unverified_surface(source: str, is_verus_mounted: bool) -> str:
    """Extract production Rust code outside verus! { ... } and #[cfg(test)]."""
    text = source
    if is_verus_mounted:
        while True:
            match = re.search(r'\bverus!\s*\{', text)
            if not match:
                break
            end = _skip_balanced_braces(text, match.end() - 1)
            text = text[:match.start()] + text[end:]
    text = _strip_cfg_attr_items(text, r'#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]')
    text = _strip_cfg_attr_items(text, r'#\s*\[\s*cfg\s*\(\s*verus_keep_ghost\s*\)\s*\]')
    return text


def verus_key_surface(source: str) -> str:
    """Extract the verified key definition inside verus! { ... }."""
    match = re.search(r'\bverus!\s*\{', source)
    if not match:
        raise ValueError('Missing verus! block in pinned key dependency')
    end = _skip_balanced_braces(source, match.end() - 1)
    return source[match.start():end]


_FILE_ANALYSIS_CACHE: dict[tuple[bytes, bool], tuple[bool, str, bool, list[str], list[str], bool]] = {}


def _analyze_source(raw: bytes, source: str, is_verus_mounted: bool):
    key = (hashlib.sha256(raw).digest(), is_verus_mounted)
    cached = _FILE_ANALYSIS_CACHE.get(key)
    if cached is not None:
        return cached
    has_escape = bool(ESCAPE.search(source))
    surf = unverified_surface(source, is_verus_mounted)
    surf_no_comments = _strip_comments(surf)
    has_unverified_item = bool(UNVERIFIED_ITEM.search(surf_no_comments))
    cleaned_for_mods = _strip_cfg_attr_items(source, r'#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]')
    submods = re.findall(
        r'(?:^|\n)\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;',
        _strip_comments(cleaned_for_mods),
    )
    path_attrs = re.findall(r'#\[path\s*=\s*"([^"]+)"\]', source)
    has_include = bool(re.search(r'\binclude\s*!', source))
    result = (has_escape, surf, has_unverified_item, submods, path_attrs, has_include)
    _FILE_ANALYSIS_CACHE[key] = result
    return result


def _mounted_verus_files(root: Path, analyzed: dict[str, tuple]) -> set[str]:
    mounted: set[str] = set()
    main = root / 'verification/main.rs'
    queue: list[Path] = []
    for target in analyzed['verification/main.rs'][4]:
        if target == '.':
            continue
        resolved = (main.parent / target).resolve()
        if resolved.is_file():
            queue.append(resolved)
    while queue:
        current = queue.pop()
        rel = str(current.relative_to(root))
        if rel in mounted or rel not in analyzed:
            continue
        mounted.add(rel)
        for target in analyzed[rel][4]:
            if target == '.':
                continue
            resolved = (current.parent / target).resolve()
            if resolved.is_file():
                queue.append(resolved)
        base = current.parent if current.name == 'mod.rs' else current.parent / current.stem
        for mod_name in analyzed[rel][3]:
            for candidate in (base / f'{mod_name}.rs', base / mod_name / 'mod.rs'):
                if candidate.is_file():
                    queue.append(candidate.resolve())
    return mounted


def audit(root):
    roots = [root / 'stockfoil/src', root / 'verification']
    sources: dict[str, str] = {}
    analyzed: dict[str, tuple] = {}
    for directory in roots:
        for path in directory.rglob('*.rs'):
            relative = str(path.relative_to(root))
            if path.is_symlink():
                raise ValueError(f'Symlink in proof sources: {relative}')
            raw = path.read_bytes()
            text = raw.decode('utf-8')
            sources[relative] = text
            analyzed[relative] = _analyze_source(raw, text, relative not in PURE_CARGO_FILES)

    wiring = json.loads((root / 'verification/public_api_wiring.json').read_text())
    if set(wiring) != PUBLIC_API_WIRING:
        raise ValueError('The public API wiring allowlist changed; review the audit policy too')
    for relative, digest in wiring.items():
        if relative not in analyzed:
            raise ValueError(f'Public API wiring file missing: {relative}')
        surface = analyzed[relative][1]
        if hashlib.sha256(surface.encode('utf-8')).hexdigest() != digest:
            raise ValueError(f'Public API wiring changed without review: {relative}')

    manifest = json.loads((root / 'verification/trusted_stdlib.json').read_text())
    expected = {'stockfoil/src/trusted/stdlib.rs'}
    if set(manifest) != expected:
        raise ValueError('The trusted file allowlist changed; review the audit policy too')
    for relative, entry in manifest.items():
        path = root / relative
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != entry['sha256']:
            raise ValueError(f'Trusted source changed without an updated manifest: {relative}')
        dependencies = entry.get('dependencies', {})
        if set(dependencies) != {
            'stockfoil/src/author.rs',
            'stockfoil/src/commit_hash.rs',
            'stockfoil/src/history/graph/clock.rs',
        }:
            raise ValueError('The key-model dependency allowlist changed; review the audit policy too')
        for dependency, digest in dependencies.items():
            if dependency not in sources:
                raise ValueError(f'Trusted key dependency changed without an updated manifest: {dependency}')
            key_bytes = verus_key_surface(sources[dependency]).encode('utf-8')
            if hashlib.sha256(key_bytes).hexdigest() != digest:
                raise ValueError(f'Trusted key dependency changed without an updated manifest: {dependency}')

    blake = json.loads((root / 'verification/trusted_blake3.json').read_text())
    if set(blake) != {'stockfoil/src/trusted/blake3_boundary.rs'}:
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
    if set(ed) != {'stockfoil/src/trusted/ed25519_boundary.rs'}:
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
    if set(hexane) != {'stockfoil/src/trusted/hexane_boundary.rs'}:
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
    mounted_verus = _mounted_verus_files(root, analyzed)
    for relative, source in sources.items():
        path = root / relative
        has_escape, _surf, has_unverified_item, _submods, path_attrs, has_include = analyzed[relative]
        if relative not in manifest and has_escape:
            raise ValueError(f'Unlisted trusted declaration in {relative}')
        if relative.startswith('stockfoil/src/'):
            is_test_file = path.name == 'tests.rs' or relative in TEST_ONLY_FILES
            if not is_test_file and relative not in manifest and relative != 'stockfoil/src/trusted/hexane_model.rs':
                if relative not in PURE_CARGO_FILES and relative not in mounted_verus:
                    raise ValueError(f'Production module not mounted in verification/main.rs: {relative}')
                if relative not in PUBLIC_API_WIRING and has_unverified_item:
                    raise ValueError(f'Unlisted unverified code outside verus! in {relative}')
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
                    cleaned_entry = entry.strip().split(' ', 1)[0].strip()
                    if cleaned_entry and not any(
                        cleaned_entry == allowed or cleaned_entry.startswith(allowed + '::')
                        for allowed in SPEC_ALLOWED_CRATE_PREFIXES
                    ):
                        raise ValueError(
                            f'Standalone spec imports implementation module in {relative}: {cleaned_entry}'
                        )
        # The harness must not silently import proofs from unaudited files.
        if has_include:
            raise ValueError(f'Unaudited include in {relative}')
        for target in path_attrs:
            if target == '.':
                continue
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
