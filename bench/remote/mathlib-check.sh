#!/usr/bin/env bash
# remote-run bench/remote/mathlib-check.sh OUT MODULE...: the closure check's build (mathlib-check-lane.py) of
# MODULE... with their import closures on own imports: the Init and Std ones from source over none, as the dependency
# lane's core part builds them, the others (Mathlib and the packages below it) over our own Lean core, the complete
# artifact toolchain set of this checkout's LeapMeta (deps/leap/DIR, leapmeta-key.py), as its mathlib part does.
# OUT/core and OUT/mathlib get each build's log, summary.json, status.jsonl, packages/P/status.jsonl,
# expected-modules.txt and owners.json, as deps-part.sh writes a part's, and OUT/status.jsonl both builds' statuses.
# remote-run gives the full check (an xlarge job) the closure VM; a probe runs in a large VM's slot, beside another
# job.
set -uo pipefail
out=$1
shift
core=() rest=()
for m in "$@"; do
  case $m in Init | Init.* | Std | Std.*) core+=("$m") ;; *) rest+=("$m") ;; esac
done
status=0
# build PART ARGS...: dependencies.py ARGS... into OUT/PART.
build() {
  local part=$1 w f p
  shift
  w=$(mktemp -u /tmp/mathlib-check.XXXXXX)
  python3 -B bench/file-build/dependencies.py "$w" "$@" > "$w.log" 2>&1 || status=1
  mkdir -p "$out/$part"
  cp "$w.log" "$out/$part/log"
  for f in summary.json build/status.jsonl inputs/expected-modules.txt inputs/owners.json; do [ ! -e "$w/$f" ] || cp "$w/$f" "$out/$part/"; done
  for f in "$w"/packages/*/status.jsonl; do
    [ -e "$f" ] || continue
    p=$(basename "$(dirname "$f")")
    mkdir -p "$out/$part/packages/$p"
    cp "$f" "$out/$part/packages/$p/"
  done
  rm -rf "$w" "$w.log"
}
[ "${#core[@]}" = 0 ] || build core core "${core[@]}"
if [ "${#rest[@]}" -gt 0 ]; then
  leap=$(python3 -B bench/remote/leapmeta-key.py dir HEAD)
  [[ $leap =~ ^[0-9a-f]{64}$ ]] && [ -s "$HOME/code/leap-scratch/deps/leap/$leap/format" ] ||
    { echo "mathlib-check: no artifact toolchain set deps/leap/$leap for this checkout" >&2; exit 1; }
  # It runs on that set too (LEAP_TOOLCHAIN), whose Lean core its modules import, with this checkout's native library for it.
  export LEAP_TOOLCHAIN=$HOME/code/leap-scratch/deps/leap/$leap
  (cd leap && ./native.sh target/release/leap-elab) > "$out/native.log" 2>&1 || { echo "mathlib-check: the native library did not build from $LEAP_TOOLCHAIN" >&2; exit 1; }
  build mathlib mathlib --deps "$LEAP_TOOLCHAIN" "${rest[@]}"
fi
cat "$out"/core/status.jsonl "$out"/mathlib/status.jsonl 2> /dev/null > "$out/status.jsonl"
exit $status
