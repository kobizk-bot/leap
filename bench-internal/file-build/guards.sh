#!/usr/bin/env bash
# REMOTE_VM=VM guards.sh [BASE [DEPS]]: the landing guard (guard-run.sh, guard-results.py), on VM, your own Boat VM:
# build the named guard modules and their import closures on this checkout, and run the Lean-test sample (and the
# sampled tests that fail here on BASE). BASE is by default the main this
# checkout last merged (its merge base with origin/main), as land's is (land passes the main it merged). This checkout's builds read the dependency sets in DEPS, by default the
# published ones (~/code/leap-scratch/deps); land passes the sets it made for a landing that changes the artifact
# format (deps-sets.sh's OUT/deps). With REMOTE_COMMIT=SHA (land's, run from the shared checkout) it guards commit SHA, which
# remote-run checks out on VM, instead of this checkout.
set -euo pipefail
: "${REMOTE_VM:?guards.sh runs on your own VM: REMOTE_VM=ID}"
here=$(cd "$(dirname "$0")" && pwd)
top=$(git -C "$here" rev-parse --show-toplevel)
cd "$top"
source "$HOME/code/leap-internal/bench-internal/remote/lib.sh"
base=$(git rev-parse --verify "${1:-$(git merge-base HEAD origin/main)}^{commit}")
deps=$(cd "${2:-$HOME/code/leap-scratch/deps}" && pwd)
head=$(git rev-parse --verify "${REMOTE_COMMIT:-HEAD}^{commit}")
unset REMOTE_SHARED_GENERATION
shared_pin
trap shared_unpin EXIT
export REMOTE_SHARED_GENERATION=$SHARED_PINNED
out=$HOME/code/leap-scratch/guards/${REMOTE_COMMIT:+commit-${head:0:12}}
[ -n "${REMOTE_COMMIT:-}" ] || out+=$(basename "$top")
mkdir -p "$(dirname "$out")"
exec 8>"$out.lock"
flock 8
# A commit is clean; a checkout is when it has nothing uncommitted.
clean=true
[ -n "${REMOTE_COMMIT:-}" ] || [ -z "$(git status --porcelain)" ] || clean=false
key="$head $base $SHARED_PINNED $deps $(cat "$deps"/*/format "$deps"/*/modules.txt | sha256sum | cut -c1-16)"
cached() {
  [ "$(cat "$out/key" 2>/dev/null)" = "$key" ] || return 1
  local project
  for project in comppoly compstark aeneas; do
    [ -s "$out/files/$project/status.jsonl" ] || return 1
  done
  [ -s "$out/lean-tests/ours-0.jsonl" ]
}
if [ "$clean" = true ] && cached; then
  echo "guard results: $out (same revisions and inputs)"
else
  # The Lean-test sample (bench/lean-tests/sample.sh).
  mapfile -t tests < <("$top/bench/lean-tests/sample.sh")
  stage=$(mktemp -d "$(dirname "$out")/.guard.XXXXXXXX")
  trap 'rm -rf "$stage"; shared_unpin' EXIT
  status=0
  # The published sets are in the shared data; a deps-sets.sh run's (its OUT/deps) come to the VM with the job.
  input=
  [ "$deps" = "$HOME/code/leap-scratch/deps" ] || input=$(dirname "$deps")
  env -u REMOTE_SHARED_WRITER -u RUSTFLAGS -u CARGO_ENCODED_RUSTFLAGS ${input:+REMOTE_INPUT="$input"} \
    "$HOME/code/leap-internal/bench-internal/remote/remote-run" bench/file-build/guard-run.sh "$stage" "$base" "$deps" "${tests[@]}" 8>&- || status=$?
  if [ "$status" = 0 ] && [ "$clean" = true ]; then printf '%s\n' "$key" > "$stage/key"; fi
  rm -rf "$out"
  mv "$stage" "$out"
  echo "guard results: $out"
  [ "$status" = 0 ] || exit "$status"
fi
python3 -B "$HOME/code/leap/bench/file-build/guard-results.py" "$out"
