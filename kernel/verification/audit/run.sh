#!/usr/bin/env bash
# Audit one checked-out commit. Usage: run.sh OUT PREV
set -uo pipefail

[[ $# == 2 && -n $1 ]] || exit 2
mkdir -p "$1" || exit 2
out=$(realpath "$1") || exit 2
previous=$2
if [[ -n $previous ]]; then
  previous=$(realpath -e "$previous") || exit 2
  [[ $out != "$previous" ]] || exit 2
fi
root=$(git rev-parse --show-toplevel) || exit 2
cd "$root/kernel/verification/refinement" || exit 2
mkdir -p "$out/build" || exit 2
# Preserve diagnostics when a cached target is replayed or a later fixture fails.
log="$out/build/lake.log"
fail() {
  echo "$1" | tee "$out/verdict"
  exit "$2"
}
# A retry may find an incomplete earlier run at the same SHA on the VM.
rm -f -- "$out"/{contracts.tsv,contracts.diff,review.diff,types.txt,premises.txt.gz,premises.diff,verdict} || exit 2
if [[ -n $previous ]]; then
  [[ -s $previous/contracts.tsv && -s $previous/premises.txt.gz ]] &&
    gzip -t -- "$previous/premises.txt.gz" || fail "Incomplete previous audit inventories" 2
fi
message=$(bash ../audit/prebuild.sh "$out/build")
status=$?
[[ $status == 0 ]] || fail "$message" "$status"
lake build >"$log" 2>&1
build_status=$?
fresh=.lake/build/release-audit/expected.tsv
if [[ $build_status == 0 ]]; then
  # The checked input equals the elaborated manifest even on an olean cache hit.
  cp audit/contracts/expected.tsv "$out/contracts.tsv" || exit 2
elif grep -Fq 'contract manifest changed; compare audit/contracts/expected.tsv' "$log"; then
  cp "$fresh" "$out/contracts.tsv" || exit 2
fi
if [[ -f $out/contracts.tsv ]]; then
  against=/dev/null
  if [[ -n $previous ]]; then against="$previous/contracts.tsv"; fi
  diff -u --label "${previous:+${previous##*/}/}contracts.tsv" --label "${out##*/}/contracts.tsv" \
    "$against" "$out/contracts.tsv" >"$out/contracts.diff"
  [[ $? -le 1 ]] || exit 2
  diff -u --label reviewed --label current audit/contracts/expected.tsv "$out/contracts.tsv" >"$out/review.diff"
  [[ $? -le 1 ]] || exit 2
fi
if [[ $build_status != 0 ]]; then
  # A changed contract can leave a complete report. A type error can stop Lean
  # before it emits one. In either case keep the original build verdict.
  if [[ -f $out/contracts.tsv ]]; then
    python3 ../audit/premises.py "$log" "$out" "$previous" >"$out/build/premises.log" 2>&1
  fi
  if grep -Eq '^error: .+\.lean:[0-9]+:[0-9]+:' "$log"; then
    fail "Refinement build or contract check failed" 1
  fi
  fail "Lake did not complete; see build/lake.log" 2
fi
python3 -I ../audit/check-imports.py HEAD --oleans .lake/build/lib/lean >>"$out/build/imports.log" 2>&1 ||
  fail "Proof import coverage failed after the build; see build/imports.log" 1
grep -Eq 'Checked [1-9][0-9]* refinement theorems against the library axiom boundary\.' "$log" &&
  grep -Eq 'Checked the semantic contracts of [1-9][0-9]* registered exports\.' "$log" ||
  fail "Lake did not report both the library and export checks" 2
grep -Eq '^info: audit/ReleaseAudit/TransferImports\.lean:[0-9]+:[0-9]+: 0 refinement theorems reach sorryAx\.$' "$log" ||
  fail "Refinement theorems reach sorryAx" 1
python3 ../audit/premises.py "$log" "$out" "$previous" || fail "Incomplete premise report" 2
if grep -Eq '^warning: (audit|layered|models|src|generated|theory)/' "$log"; then
  fail "Refinement emitted a warning" 1
fi
python3 -I ../audit/fixtures/pages-rel.py >"$out/build/pages-rel.log" 2>&1 ||
  fail "Page-relation generator output differs from the committed files; see build/pages-rel.log" 1
lake env python3 -B ../audit/fixtures/check.py "$out/build/fixtures" >"$out/build/fixtures.log" 2>&1 ||
  fail "Release-audit fixture failed" 1
replay_targets_out=$(
  python3 -I -c "import tomllib; print('\n'.join(tomllib.load(open('lakefile.toml', 'rb'))['defaultTargets']))"
) || fail "Could not read defaultTargets from lakefile.toml" 2
mapfile -t replay_targets <<< "$replay_targets_out"
[[ ${#replay_targets[@]} -gt 0 && -n ${replay_targets[0]} ]] || fail "No defaultTargets in lakefile.toml" 2
replay_pids=()
replay_names=()
for tgt in "${replay_targets[@]}"; do
  lake env leanchecker --fresh "$tgt" >"$out/build/leanchecker-$tgt.log" 2>&1 &
  replay_pids+=("$!")
  replay_names+=("$tgt")
done
(
  cd "$root/kernel/verification/metalean" &&
    lake build >"$out/build/metalean-build.log" 2>&1 &&
    lake env leanchecker --fresh Metalean >"$out/build/leanchecker-Metalean.log" 2>&1
) &
replay_pids+=("$!")
replay_names+=("Metalean")
replay_failed=()
for i in "${!replay_pids[@]}"; do
  if ! wait "${replay_pids[$i]}"; then
    replay_failed+=("${replay_names[$i]}")
  fi
done
if [[ ${#replay_failed[@]} -gt 0 ]]; then
  fail "Stock leanchecker replay failed (${replay_failed[*]}); see build/leanchecker-*.log and build/metalean-build.log" 1
fi
echo pass >"$out/verdict"
