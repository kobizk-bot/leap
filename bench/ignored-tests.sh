#!/usr/bin/env bash
# bench/ignored-tests.sh TREE OUT [TEST...]: the elaborator's tests that need the meta layer's Lean images, a snapshot or
# a test module, which a plain `cargo test` skips (#[ignore]), or with TESTs those of them so named. Each runs in a process
# of its own (the images and imports it loads are the process's), by its test executable from its package's directory as
# cargo runs it, over CompPoly: its shared snapshot as the imported environment, its packages' and the toolchain's
# libraries with TREE's LeapMeta build (RealizeTests built for the realization tests) as the Lean path, and Batteries'
# Lake build as the tree lean-rt's verifier reads. The test executables are cargo's release test builds of TREE/leap's
# leap-elab (library and binaries) and lean-rt, in cargo's target directory (CARGO_TARGET_DIR when set). Into OUT:
# ignored.txt (a line `DIR EXECUTABLE TEST` per test), ignored/TEST.log (each test's output in libtest's form: a test
# whose process ended without its result line, a crash or the 30-minute limit, failed) and ignored.jsonl (a row per
# test, and whether it passed).
set -uo pipefail
tree=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
shift 2
s=${SCRATCH:-$HOME/code/leap-scratch}
image=$tree/leap/lean-meta/.lake/build/lib/lean
lib=$(cat "$s/verif-elab/comppoly-env/lean-path.txt")
tmp=$(mktemp -d /tmp/leap-ignored.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
(cd "$tree/leap/lean-meta" && lake build RealizeTests) > "$out/realize-tests.log" 2>&1 || true
rm -rf "$out/ignored"
mkdir -p "$out/ignored"
(cd "$tree/leap" && { cargo test --release -q --lib --bins --no-run --message-format=json &&
  cargo test --release -q --manifest-path lean-rt/Cargo.toml --no-run --message-format=json; } |
  jq -r 'select(.executable != null and .profile.test) | (.manifest_path | rtrimstr("/Cargo.toml")) + " " + .executable') 2> "$out/ignored-build.log" |
  while read -r dir exe; do
    "$exe" --list --ignored 2> /dev/null | sed -n 's/: test$//p' |
      while read -r t; do
        if [ -z "${1:-}" ] || printf '%s\n' "$@" | grep -qxF -- "$t"; then echo "$dir $exe $t"; fi
      done
  done > "$out/ignored.txt"
snap=$s/snap/comppoly
want=$(python3 -B "$tree/bench/remote/snap-schema.py" tree "$tree")
have=$(python3 -B "$tree/bench/remote/snap-schema.py" published "$s")
if [ "$have" != "$want" ]; then
  bin=$(cd "$tree/leap" && cargo build --release -q --bin leap-elab --message-format=json 2>> "$out/ignored-build.log" |
    jq -r 'select(.executable != null and .target.name == "leap-elab" and .profile.test == false) | .executable' | tail -n 1)
  mkdir -p "$tmp/snap"
  if [ -n "$bin" ] && "$bin" build-env "$s/verif-elab/comppoly-env/modules" "$s/verif-elab/comppoly-env/meta" "$tmp/snap/comppoly" > "$out/snap-rebuild.log" 2>&1; then
    snap=$tmp/snap/comppoly
  else
    echo "ignored-tests: rebuilding CompPoly snapshot for schema $want (published $have) failed; see $out/snap-rebuild.log" >&2
    exit 1
  fi
fi
ignored_test() {
  local log=$out/ignored/$3.log status=0
  (cd "$1" && LEAP_LEAN_PATH="$lib:$image" LEAP_PROOF_SNAPSHOT=$snap LEAP_TEST_SNAPSHOT=$snap \
    LEAP_VERIFY_LIB=$s/projects/CompPoly/.lake/packages/batteries/.lake/build/lib/lean TMPDIR=$tmp timeout 1800 "$2" --ignored --exact "$3") > "$log" 2>&1 || status=$?
  grep -qE "^test $3 \.\.\. (ok|FAILED)$" "$log" ||
    { tail -40 "$log" > "$log.tail"; printf 'test %s ... FAILED\n---- %s stdout ----\nexit %s, no result:\n' "$3" "$3" "$status";
      cat "$log.tail"; echo 'failures:'; rm "$log.tail"; } >> "$log"
}
export -f ignored_test
export lib image s snap tmp out
xargs -a "$out/ignored.txt" -L 1 -P "$(( ($(nproc) + 1) / 2 ))" bash -c 'ignored_test "$@"' _
while read -r _ _ t; do
  if grep -qE "^test $t \.\.\. ok$" "$out/ignored/$t.log"; then pass=true; else pass=false; fi
  jq -nc --arg test "$t" --argjson pass "$pass" '{test: $test, pass: $pass}'
done < "$out/ignored.txt" > "$out/ignored.jsonl"
