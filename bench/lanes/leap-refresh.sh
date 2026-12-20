#!/usr/bin/env bash
# leap-refresh.sh OUT PREVIOUS: leap's complete toolchain set (deps/leap) for this checkout, inside a lane-run job.
# PREVIOUS is a complete toolchain set (Lean core, then LeapMeta) and its producer-revision a revision whose leap-elab
# runs on it: its LeapMeta.lean is PREVIOUS's (the runtime's pairing check, `Leap.sourceText`) and its loader reads
# complete sets. Builds
# PRODUCER's leap-elab in a worktree of its own under /tmp and its native library for PREVIOUS; with it, on PREVIOUS
# (LEAP_TOOLCHAIN), this checkout's LeapMeta over PREVIOUS's Lean core (dependencies.py's leapmeta part, --producer);
# then this checkout's leap-elab builds its native library from the new set, the pairing a later refresh relies on. OUT
# gets the part's directory (OUT/leapmeta: set, summary.json, statuses), OUT/native.log, and the set's tags:
# leapmeta-key (the digest of LeapMeta's sources the runtime checks), leapmeta-revision and producer-revision (both this checkout's
# HEAD: its leap-elab runs on the set, the next refresh's producer), written before that check, core-key (PREVIOUS's, whose
# Lean core the set keeps; a set seeded before sets had one has none), and the set's
# bin/cadical (cadical.sh, OUT/cadical.log). Exits nonzero when a step fails or a LeapMeta module is not
# compatible; the host publishes OUT/leapmeta/set as deps/leap/DIR (leapmeta-key.py dir).
set -euo pipefail
out=$1 previous=$2
producer=$(cat "$previous/producer-revision")
tree=$(git rev-parse --show-toplevel) p=/tmp/leap-producer
# OUT is made afresh: a VM keeps an earlier attempt's (lane-run copies a job's outputs back, and land removes the
# host's copy only), whose part directories dependencies.py would refuse.
case $out in /home/agent/code/leap-scratch/?*) ;; *) echo "leap-refresh.sh: OUT must be under ~/code/leap-scratch" >&2; exit 2 ;; esac
rm -rf "$out"
mkdir -p "$out"
# PREVIOUS's Lean core: the set without its LeapMeta modules, over PREVIOUS's store.
core=/tmp/leap-refresh-core
rm -rf "$core"; mkdir -p "$core"
grep -v '^LeapMeta' "$previous/modules.txt" > "$core/modules.txt"
for f in format head.jsonl builtin-parser.jsonl; do cp "$previous/$f" "$core/"; done
ln -s "$previous/artifacts" "$core/artifacts"
# The producer: its own worktree and target directory, kept across refreshes on the VM.
git -C "$tree" worktree remove --force "$p" 2> /dev/null || true
git -C "$tree" worktree add --detach "$p" "$producer"
(cd "$p/leap" && CARGO_TARGET_DIR=/tmp/leap-producer-target cargo build --release && (cd lean-meta && lake build) \
  && LEAP_TOOLCHAIN=$previous ./native.sh /tmp/leap-producer-target/release/leap-elab) > "$out/producer.log" 2>&1
LEAP_TOOLCHAIN=$previous python3 -B "$tree/bench/file-build/dependencies.py" --producer /tmp/leap-producer-target/release/leap-elab \
  --term-elab "$p/bench/term-elab/TermElab.lean" --deps "$core" "$out/leapmeta" leapmeta > "$out/leapmeta.log" 2>&1
git -C "$tree" worktree remove --force "$p"
python3 - "$out/leapmeta/summary.json" <<'PY'
import json, sys
s = json.load(open(sys.argv[1]))
if not (s.get('complete') and s.get('compatibleOnOwnImports') == s.get('expected')):
    sys.exit(f'LeapMeta not compatible: {s}')
PY
# The set's leapmeta-key: the digest of this checkout's LeapMeta sources (leapmeta-key.py rev), which the runtime
# compares with its own sources' before it runs on the set.
python3 -B "$tree/bench/leapmeta-key.py" rev HEAD > "$out/leapmeta/set/leapmeta-key"
[ ! -e "$previous/core-key" ] || cp "$previous/core-key" "$out/leapmeta/set/core-key"
bash "$tree/bench/cadical.sh" "$out/leapmeta/set" "$previous" > "$out/cadical.log" 2>&1
git -C "$tree" rev-parse HEAD > "$out/leapmeta/set/leapmeta-revision"
cp "$out/leapmeta/set/leapmeta-revision" "$out/leapmeta/set/producer-revision"
(cd "$tree/leap" && LEAP_TOOLCHAIN=$out/leapmeta/set ./native.sh target/release/leap-elab) > "$out/native.log" 2>&1
