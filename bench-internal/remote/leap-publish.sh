#!/usr/bin/env bash
# leap-publish.sh SET KEY: publish SET (leap-refresh.sh's OUT/leapmeta/set) as deps/leap/KEY in the working copy of the
# shared-data series of its LeapMeta revision (SET/leapmeta-revision; lib.sh's shared_series), under shared-write: its manifest, format, builtin data, tags (core-key among them) and programs (bin/: cadical), and every artifact its
# manifest names hard-linked from SET's store or a published set's, so that the published set is whole.
set -euo pipefail
set=$1 key=$2
source "$(dirname "$(readlink -f "$0")")/lib.sh"
shared_series "$HOME/code/leap" "$(cat "$set/leapmeta-revision")"
d=$SHARED/deps
python3 - "$set" "$d" "$key" <<'PY'
import os, shutil, sys
import glob, re
src, d, key = sys.argv[1:]
# KEY names one directory under deps/leap: a hex digest, never empty, so that the replacement below stays inside it.
if not re.fullmatch(r'[0-9a-f]{16,128}', key):
    sys.exit(f'leap-publish.sh: {key!r} is not a set key (a hex digest)')
new, dest = f'{d}/leap/{key}.new', f'{d}/leap/{key}'
shutil.rmtree(new, ignore_errors=True)
os.makedirs(f'{new}/artifacts')
for line in open(f'{src}/modules.txt'):
    module, h = line.split()
    # An artifact's file is HASH.leap or HASH.oleap (the format's extension); its link keeps the extension.
    found = next(p for ext in ('.leap', '.oleap') for p in [f'{src}/artifacts/{h}{ext}', *glob.glob(f'{d}/leap/*/artifacts/{h}{ext}'), f'{d}/ours/artifacts/{h}{ext}'] if os.path.exists(p))
    os.link(found, f'{new}/artifacts/{os.path.basename(found)}')
for f in ('modules.txt', 'format', 'head.jsonl', 'builtin-parser.jsonl', 'leapmeta-key', 'leapmeta-revision', 'producer-revision'):
    shutil.copy(f'{src}/{f}', f'{new}/{f}')
# The Lean core's key (leapmeta-key.py core): a refresh of a set seeded before sets had one has none.
if os.path.exists(f'{src}/core-key'):
    shutil.copy(f'{src}/core-key', f'{new}/core-key')
shutil.copytree(f'{src}/bin', f'{new}/bin')
shutil.rmtree(dest, ignore_errors=True)
os.rename(new, dest)
print(f'deps/leap/{key}:', sum(1 for _ in open(f'{dest}/modules.txt')), 'modules, LeapMeta of', open(f'{dest}/leapmeta-revision').read().strip())
PY
