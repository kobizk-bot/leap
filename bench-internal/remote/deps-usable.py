#!/usr/bin/env python3
"""deps-usable.py OUT: the modules a project's build over a set OUT made would find no usable artifact for, one
'PROJECT MODULE ORIGIN' line each, with exit status 1 when there are any. Reads deps_sets' 'NAME PART' lines on stdin;
NAME is a project's set when the shared data has the project's export (verif-elab/NAME-env/modules/modules.txt, its
import closure), and is checked when OUT has PART complete (OUT/PART.done, its set OUT/PART/set). A build loads the set's
modules its export lists (DependencySet::within) from their artifacts only when the stack built them (an artifact
header's origin Built; a stand-in's stock declarations are left out), unless the complete artifact toolchain set the
set names (its `toolchain` file) has them, all built. A module the export lists that neither set has is missing unless
it is the project's own (its source in the project's checkout, or under a library's srcDir of its lakefile.toml)."""
import os, sys, tomllib
from pathlib import Path

SCRATCH = Path(os.environ.get('SHARED', Path.home() / 'code/leap-scratch'))
VM_SCRATCH = '/home/agent/code/leap-scratch/'
MAGIC = b'leapmod\0'
# The origin byte follows the magic, the format version and header length (u32 each) and the Lean version (8 bytes).
ORIGIN_AT = 24
ORIGINS = {0: 'built', 1: 'stand-in', 2: 'bootstrap'}
CHECKOUTS = {'comppoly': SCRATCH / 'projects/CompPoly', 'compstark': SCRATCH / 'projects/CompStark',
             'aeneas': SCRATCH / 'aeneas-lib/backends/lean', 'strata': SCRATCH / 'projects/Strata', 'veil': SCRATCH / 'projects/veil'}


def source_dirs(checkout):
    """The directories the project's own modules' sources are under: the checkout, and its lakefile.toml's srcDirs."""
    toml = checkout / 'lakefile.toml'
    libs = tomllib.loads(toml.read_text()).get('lean_lib', []) if toml.is_file() else []
    return [checkout] + [checkout / lib['srcDir'] for lib in libs if 'srcDir' in lib]


def names(set_dir):
    return [line.split(' ', 1)[0] for line in (set_dir / 'modules.txt').read_text().splitlines()]


def main():
    out = Path(sys.argv[1])
    unusable = []
    for line in sys.stdin.read().splitlines():
        project, part = line.split()
        export = SCRATCH / f'verif-elab/{project}-env/modules/modules.txt'
        if not export.is_file() or not (out / f'{part}.done').exists():
            continue
        set_dir = out / part / 'set'
        listed = set(export.read_text().split())
        toolchain_file = set_dir / 'toolchain'
        if toolchain_file.exists():
            tc_raw = toolchain_file.read_text().strip()
            tc_path = SCRATCH / tc_raw[len(VM_SCRATCH):] if tc_raw.startswith(VM_SCRATCH) else Path(tc_raw)
            toolchain = set(names(tc_path))
        else:
            toolchain = set()
        in_set = set(names(set_dir))
        dirs = source_dirs(CHECKOUTS[project])
        for module in sorted(listed - in_set - toolchain):
            if not any((d / (module.replace('.', '/') + '.lean')).is_file() for d in dirs):
                unusable.append(f'{project} {module} missing')
        for entry in (set_dir / 'modules.txt').read_text().splitlines():
            module, hash_ = entry.split(' ')
            if module not in listed or module in toolchain:
                continue
            # An artifact's file is HASH.leap or HASH.oleap (the format's extension).
            artifact = next(p for p in (set_dir / 'artifacts' / f'{hash_}{ext}' for ext in ('.leap', '.oleap')) if p.exists())
            with open(artifact, 'rb') as f:
                head = f.read(ORIGIN_AT + 1)
            if head[:8] != MAGIC:
                unusable.append(f'{project} {module} not-an-artifact')
            elif head[ORIGIN_AT] != 0:
                unusable.append(f'{project} {module} {ORIGINS.get(head[ORIGIN_AT], head[ORIGIN_AT])}')
    print('\n'.join(unusable))
    sys.exit(1 if unusable else 0)


if __name__ == '__main__':
    main()
