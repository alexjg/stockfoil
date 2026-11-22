#!/usr/bin/env python3
"""Supply real pinned BLAKE3/Ed25519/Hexane artifacts (historical filename)."""
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent

def arguments():
    result = subprocess.run(
        ['cargo', '+1.99.1', 'build', '--manifest-path', str(ROOT / 'deps/Cargo.toml'),
         '--locked', '--message-format=json'], capture_output=True, text=True, check=True)
    artifacts = [json.loads(line) for line in result.stdout.splitlines() if line.startswith('{')]
    arguments = []
    directories = set()
    for crate in ('blake3', 'ed25519_dalek', 'hexane'):
        files = [Path(name) for item in artifacts if item.get('reason') == 'compiler-artifact'
                 and item['target']['name'] == crate for name in item['filenames'] if name.endswith('.rlib')]
        if len(files) != 1:
            raise RuntimeError(f'Expected exactly one pinned {crate} library artifact')
        arguments += ['--extern', crate + '=' + str(files[0])]
        directories.add(files[0].parent)
    for directory in sorted(directories):
        arguments += ['-L', 'dependency=' + str(directory)]
    return arguments

if __name__ == '__main__':
    print('\n'.join(arguments()))
