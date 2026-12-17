#!/usr/bin/env python3
"""Print the export identity expected by a revision or carried by a published generation: `MODULES/META`, the format
of the module exports (and CompPoly's snapshot, built from its exports) and that of the stock metadata (TermElab.lean `meta`), each
written into its directories as `export-format`. `meta REV` prints REV's metadata format alone (bench/lanes/export-snapshots.sh
stamps the metadata directories with it)."""
import argparse
from pathlib import Path
import re
import subprocess

_here = Path(__file__).resolve().parent
REPO = _here.parent
WRITER = 'bench/term-elab/export/LeapExport'
META = 'bench/term-elab/TermElab.lean'
PROJECTS = ('mathlib', 'comppoly', 'compstark', 'aeneas')


def fnv64(data):
    value = 0xcbf29ce484222325
    for byte in data:
        value = ((value ^ byte) * 0x100000001b3) & 0xffffffffffffffff
    return value


def module_revision(rev):
    if not subprocess.check_output(['git', '-C', REPO, 'ls-tree', rev, f'{WRITER}/Binary.lean']):
        return 'no-module-binary'

    def source(file):
        return subprocess.check_output(['git', '-C', REPO, 'show', f'{rev}:{WRITER}/{file}.lean'])

    # Same byte stream and FNV-1a as moduleFormat in the exporter's Main.lean.
    return f'fnv64-{fnv64(source("Basic") + b"\0" + source("Binary"))}'


def meta_revision(rev):
    return f'meta-fnv64-{fnv64(subprocess.check_output(["git", "-C", REPO, "show", f"{rev}:{META}"]))}'


def revision(rev):
    return f'{module_revision(rev)}/{meta_revision(rev)}'


def stamp(path, pattern, first):
    data = path.read_bytes()
    if not re.fullmatch(pattern, data):
        raise ValueError(f'{path}: invalid export format')
    identity = data.decode().strip()
    if first is not None and first != identity:
        raise ValueError(f'{path}: {identity} differs from {first}')
    return identity


def published(root):
    modules = meta = None
    exports = ['term-elab/mathlib-modules' if p == 'mathlib' else f'verif-elab/{p}-env/modules' for p in PROJECTS]
    for directory in [*exports, 'snap/comppoly']:
        modules = stamp(root / directory / 'export-format', rb'fnv64-(0|[1-9][0-9]{0,19})\n', modules)
    for project in PROJECTS:
        stock = 'term-elab/meta' if project == 'mathlib' else f'verif-elab/{project}-env/meta'
        meta = stamp(root / stock / 'export-format', rb'meta-fnv64-(0|[1-9][0-9]{0,19})\n', meta)
    return f'{modules}/{meta}'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('rev').add_argument('revision')
    commands.add_parser('published').add_argument('root', type=Path)
    commands.add_parser('meta').add_argument('revision')
    args = parser.parse_args()
    try:
        print({'rev': lambda: revision(args.revision), 'meta': lambda: meta_revision(args.revision),
               'published': lambda: published(args.root)}[args.command]())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f'{error}\n')
