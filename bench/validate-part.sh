#!/usr/bin/env bash
# validate-part.sh TREE OUT PART [MODULE...]: one part of validate.sh's suites, with the elaborator and the meta
# layer's image built in TREE (a leap checkout), into OUT:
#   files-P         the file build of project P (bench/file-build/board.sh's build): OUT/files/P, files/P.log; with
#                   MODULEs, of those modules and the project modules they import; after the same build's startup
#                   alone (`--startup-only`), which makes the VM-local caches the measured build reads; OUT/files/P/wall.json
#                   has its wall time. With STOCK_WALL=1, also stock's wall time on this machine: files/P.stock-wall.json.
#   guard-P MODULE... the landing guard's build of those modules of project P and the project modules they import,
#                   unmeasured (guard_build: its verdict is compatibility, speed and memory are validation's), so it
#                   needs no machine of its own (a CI container's will do): OUT/files/P, files/P.log.
#   full-memory-P   build all of P after its startup alone, for a paired probe of its peak memory and span.
#   perf-P          repeat the given guard closure for project P after a warm-up build of it:
#                   OUT/performance/files/P and its log. Uses the same release build as the landing guard.
#   rc-check        the elaborator built with lean-rt's `rc-check` feature (leap/target/rc), file-building for each
#                   project the modules of rc_modules below and the project modules they import, with native code
#                   (compiled checked, as rc-check's runtime is) and each function's ownership discipline checked
#                   before it first runs interpreted (LEAP_CHECK_OWNERSHIP): OUT/rc-check/P, rc-check/P.log, and
#                   rc-check/P.report when the run reported a reference-counting or ownership violation, a
#                   segmentation fault in the meta layer or a stack overflow (each ends the build), with its stack; a
#                   failed build of that elaborator is every project's report.
#   rc-check-interp the same with LEAP_NATIVE=off (the interpreter): OUT/rc-check-interp/...
#   heap-check      the same modules by the elaborator built with lean-rt's `heap-check` feature (leap/target/heap: the
#                   free lists' integrity checked where cells are freed and taken, native code's inline allocation
#                   included): OUT/heap-check/P, heap-check/P.log, and heap-check/P.report when the run reported a double
#                   free or a write to a freed cell (it aborts the build) or a segmentation fault in the meta layer
#   leap-build      leap's own build of a tiny workspace, a root package with one local dependency, both with a
#                   lakefile.lean, built cold and run (bench/leap-build/smoke.sh): OUT/leap-build/log, and
#                   OUT/leap-build/smoke.report when it did not pass. Standalone stock-accepted files and their
#                   Leap exit codes go in OUT/leap-build/regressions.tsv, with FILE.report for each failure.
#   selfhost [TEST...] the toolchain leap builds itself (deps/leap/DIR, leapmeta-key.py's, LEAP_TOOLCHAIN), and over
#                   it the Lean-test sample TESTs and Lean core's guard modules: OUT/selfhost/{tests,core}, or
#                   OUT/selfhost/report when the toolchain did not build.
#   interp          the interpreter as the reference tier: the file build of Aeneas's CoInd and its imports, with
#                   native code (the default) and with LEAP_NATIVE=off on the same VM: OUT/interp/{native,off}/files,
#                   and OUT/interp/files.report listing the outputs that differ between the two, measurements aside.
#   fixtures        the elaborator's fixture suite (leap/tests/checkpoints.rs) and its unit tests (`--lib --bins`), or
#                   with MODULEs the tests of them so named: OUT/fixtures/results.jsonl (a row per test run, and whether it passed), OUT/fixtures/TEST.report
#                   (a failed test's output), fixtures.log, and OUT/fixtures/build.report when the suite did not build.
set -euo pipefail
# Every part but the guard's takes the whole machine (a dropped page cache, a measured scope of the user's systemd).
case $3 in guard-*) ;; *) "$(dirname "$0")/vm-only.sh" validate-part.sh || exit 2 ;; esac
tree=$(cd "$1" && pwd)
mkdir -p "$2"
out=$(cd "$2" && pwd)
part=$3
shift 3
s=${SCRATCH:-$HOME/code/leap-scratch}
bin=$tree/leap/target/release/leap-elab
image=$tree/leap/lean-meta/.lake/build/lib/lean
# The modules the rc-check part builds: Aeneas's ITreeWP tests, and per project the five modules whose meta layer ran
# the largest share of their instructions in IR (metaRuns.irRuntime of a full file build under LEAP_PROFILE_BUILD)
# among those whose builds with their imports are short.
declare -A rc_modules=(
  [aeneas]="Aeneas.Data.Coinductive.ITreeWP.Tests"
  [comppoly]="CompPoly.Data.MvPolynomial.Notation CompPoly.Univariate.NTTFast.Packed.Unrolled CompPoly.Fields.PrattCertificate CompPoly.Multivariate.Unlawful CompPoly.Fields.Montgomery.Native32Field"
  [compstark]="CompStark.Poseidon2.Unrolled CompStark.Poseidon2.PackedCorrectness CompStark.KoalaBear.Field CompStark.Sound.Johnson CompStark.Stark.ProgGen"
)
source "$(dirname "$0")/validate-builds.sh"
# guard_build P DIR [MODULE...]: the file build of project P (of MODULEs and the project modules they import) into DIR,
# its log in DIR.log, over the same artifact toolchain set and dependency set as file_build's, but unmeasured: the page
# cache as it is, in this process's cgroup, on every CPU, with no counters of its own window, and the native code its
# home's cache holds kept (the guards run three at once under one home). Its setup is file_build's, repeated here:
# validate-builds.sh is the measurement validate.sh's performance-suite hash covers.
guard_build() {
  local p=$1 d=$2 src name deps
  shift 2
  src=$(readlink -f "$tree/leap/lean-meta/../..")
  name=$(python3 -B "$src/bench/leapmeta-key.py" dir "$(git -C "$src" rev-parse HEAD)")
  [[ $name =~ ^[0-9a-f]{64}$ ]] && [ -s "$s/deps/leap/$name/format" ] ||
    { echo "build failed: no artifact toolchain set deps/leap/$name for this checkout" > "$d.log"; return 0; }
  deps=$(SCRATCH=$s "$(dirname "$0")/project-set.sh" "$src" "$p" 2> "$d.log") ||
    { echo "build failed: no dependency set of $p over this checkout's Lean core" >> "$d.log"; return 0; }
  LEAP_TOOLCHAIN=$s/deps/leap/$name "$src/leap/native.sh" "$bin" > "$d.native.log" 2>&1 ||
    { { echo "build failed: the native library did not build from deps/leap/$name"; cat "$d.native.log"; } > "$d.log"; return 0; }
  LEAP_TOOLCHAIN=$s/deps/leap/$name LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$image" \
    "$bin" build "${checkout[$p]}" "$deps" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" \
    "$s/parse/stock/$p/export.jsonl" "$d" "$@" > "$d.log" 2>&1 || echo "build failed: $p" >> "$d.log"
}
case $part in
  guard-*)
    # The landing guard's build of project P's modules, unmeasured: no warm-up build.
    p=${part#guard-}
    mkdir -p "$out/files"
    guard_build "$p" "$out/files/$p" "$@"
    # A build that never ran (its setup failed) fails the part; the modules' own results are the verdict's.
    ! grep -q '^build failed: ' "$out/files/$p.log"
    ;;
  files-*) files_part "${part#files-}" "$@" ;;
  full-memory-*)
    p=${part#full-memory-}
    mkdir -p "$out/files"
    dest=$out/files/$p
    # Strata's and Veil's stock builds, which their stock environment reads, are this VM's own (as files_part's).
    case $p in strata|veil) bash "$(dirname "$0")/stock-deps.sh" "$p" > "$out/files/$p.stock-deps.log" 2>&1 ||
      { echo "build failed: stock's build of $p failed (files/$p.stock-deps.log)" > "$dest.log"; exit 1; } ;; esac
    warm=$(mktemp -d)
    trap 'rm -rf "$warm"' EXIT
    file_build "$bin" "$p" "$warm/$p" --startup-only
    if grep -q '^build failed: ' "$warm/$p.log"; then
      cp "$warm/$p.log" "$dest.log"
      exit 1
    fi
    rm -rf "$warm/$p"
    file_build "$bin" "$p" "$dest"
    grep -q '^file build: ' "$dest.log"
    ! grep -q '^build failed: ' "$dest.log"
    [ "$(wc -l < "$dest/status.jsonl")" = "$(wc -l < "$s/baseline-run/out/$p/files.txt")" ]
    [ -s "$dest/memory.json" ] && [ -s "$dest/memory-samples.jsonl" ]
    ;;
  perf-*) perf_part "${part#perf-}" "$@" ;;
  rc-check|rc-check-interp|heap-check)
    d=$out/$part
    mkdir -p "$d"
    if [ "$part" = rc-check-interp ]; then export LEAP_NATIVE=off; fi
    if [ "$part" = heap-check ]; then feature=heap-check target=heap; else feature=rc-check target=rc; export LEAP_CHECK_OWNERSHIP=1; fi
    if (cd "$tree/leap" && cargo build --release -q --features "lean-rt/$feature" --target-dir "target/$target") > "$d/build.log" 2>&1; then
      for p in aeneas comppoly compstark; do
        # shellcheck disable=SC2086
        file_build "$tree/leap/target/$target/release/leap-elab" "$p" "$d/$p" ${rc_modules[$p]}
        sed -nE '/^(rc-check: |heap-check: |ownership: |Stack overflow detected|\[segv\] )/,$p' "$d/$p.log" | head -80 > "$d/$p.report"
        [ -s "$d/$p.report" ] || rm "$d/$p.report"
      done
    else
      for p in aeneas comppoly compstark; do { echo "the $feature build failed:"; tail -40 "$d/build.log"; } > "$d/$p.report"; done
    fi
    ;;
  leap-build)
    d=$out/leap-build
    rm -rf "$d"
    mkdir -p "$d"
    (cd "$tree" && bash bench/leap-build/smoke.sh) > "$d/log" 2>&1 || true
    [ "$(tail -1 "$d/log")" = 'leap-build smoke: pass' ] || tail -40 "$d/log" > "$d/smoke.report"
    if [ -f "$tree/bench/leap-build/early-cutoff.sh" ]; then
      (cd "$tree" && bash bench/leap-build/early-cutoff.sh) > "$d/early-cutoff.log" 2>&1 || true
      [ "$(tail -1 "$d/early-cutoff.log")" = 'leap-build early-cutoff: pass' ] || tail -40 "$d/early-cutoff.log" > "$d/early-cutoff.report"
    fi
    # Standalone Lean regressions run against both CLIs, outside any workspace and with a fresh Leap cache.
    # A stock failure invalidates the reference. A Leap failure is a measured coverage miss.
    if [ -d "$tree/bench/leap-build/regressions" ]; then
      source "$tree/bench/lean-version.sh"
      export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
      export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
      export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
      stock=$ELAN_HOME/toolchains/$LEAN_ELAN/bin/lean
      export LEAP_TOOLCHAIN
      LEAP_TOOLCHAIN=$(bash "$tree/bench/leap-toolchain.sh" "$tree")
      tmp=$(mktemp -d)
      trap 'rm -rf "$tmp"' EXIT
      unset LEAN_PATH LEAP_LEAN_PATH LEAP_BUILD_CACHE
      cd "$tmp"
      mkdir home
      ln -s "$bin" leap
      for src in "$tree"/bench/leap-build/regressions/*.lean; do
        file=${src##*/}
        cp "$src" "$file"
        timeout -k 5 120 "$stock" "$file"
        status=0
        HOME="$tmp/home" timeout -k 5 120 ./leap lean "$file" > "$d/$file.log" 2>&1 || status=$?
        if [ "$status" != 0 ]; then
          { echo "leap lean $file exited $status"; tail -40 "$d/$file.log"; } > "$d/$file.report"
        fi
        printf '%s\t%s\n' "$file" "$status" >> "$d/regressions.tsv.tmp"
      done
      mv "$d/regressions.tsv.tmp" "$d/regressions.tsv"
    fi
    ;;
  selfhost)
    # The complete toolchain from this run's pinned data supplies the runtime and the parser bootstrap.
    d=$out/selfhost
    rm -rf "$d"
    mkdir -p "$d"
    # The set of this checkout's LeapMeta and artifact format (leapmeta-key.py dir).
    name=$(python3 -B "$tree/bench/leapmeta-key.py" dir "$(git -C "$tree" rev-parse HEAD)")
    [[ $name =~ ^[0-9a-f]{64}$ ]]
    set=$s/deps/leap/$name
    if [ ! -s "$set/format" ]; then
      echo "no published artifact toolchain for this checkout ($set)" > "$d/report"
      exit 0
    fi
    export LEAP_TOOLCHAIN=$set
    if ! (cd "$tree/leap" && ./native.sh "$bin") > "$d/native.log" 2>&1; then
      echo "the native library did not build from the set (native.log)" > "$d/report"
      exit 0
    fi
    # Both Lean test runners use the same toolchain's declarations as the runtime.
    view=$(mktemp -d)
    trap 'rm -rf "$view"' EXIT
    for e in "$s"/*; do [ "${e##*/}" = deps ] || ln -s "$e" "$view/"; done
    mkdir "$view/deps"
    for e in "$s"/deps/*; do
      case ${e##*/} in lean|ours) ;; *) ln -s "$e" "$view/deps/" ;; esac
    done
    for name in lean ours; do ln -s "$LEAP_TOOLCHAIN" "$view/deps/$name"; done
    SCRATCH=$view python3 -B "$tree/bench/lean-tests/run.py" build "$d/tests" 0/1 "$@" > "$d/tests.log" 2>&1 || true
    mapfile -t core < <(grep -v '^#' "$tree/bench/file-build/core-guards.txt")
    python3 -B "$tree/bench/file-build/dependencies.py" "$d/core" core "${core[@]}" > "$d/core.log" 2>&1 || true
    ;;
  fixtures)
    d=$out/fixtures
    rm -rf "$d"
    mkdir -p "$d"
    # A target directory of its own: cargo's release build of leap-elab for the tests would replace the measured one in
    # target/release.
    # lean-rt's own unit tests (its verified .olean reader's among them) run with the suite.
    if (cd "$tree/leap" && cargo test --release -q --test checkpoints --lib --bins --no-run --target-dir target/fixtures &&
        cargo test --release -q --manifest-path lean-rt/Cargo.toml --no-run --target-dir target/fixtures &&
        ./native.sh target/fixtures/release/leap-elab) > "$d/build.log" 2>&1; then
      # The suite's temporary files (its fixture projects, and its run cache of a dependency snapshot per fixture module
      # set, tens of GB) in a directory of its own, removed when the part ends or is stopped (run_part's limit), and
      # before it starts after a part that was killed outright.
      # The tests this revision has (the fixture suite's and the unit tests'): a test the previous run had and this
      # one lacks was removed, not lost (validate-board.sh).
      (cd "$tree/leap" && cargo test --release -q --test checkpoints --lib --bins --target-dir target/fixtures -- --list &&
        cargo test --release -q --manifest-path lean-rt/Cargo.toml --target-dir target/fixtures -- --list) 2> /dev/null |
        sed -n 's/: test$//p' | sort -u > "$d/tests.txt"
      tmp=/tmp/leap-fixtures-part
      rm -rf "$tmp"
      mkdir "$tmp"
      # The part's process tree ends with it: a test that hung, or a child a test forked and left behind, would outlive
      # its runner, keep the VM busy (vm-busy.sh) and hold its memory. Every process running one of the suite's binaries
      # (target/fixtures) goes when the part ends or is stopped.
      fixture_leftovers() {
        local e
        for e in /proc/[0-9]*/exe; do
          case $(readlink "$e" 2> /dev/null) in "$tree/leap/target/fixtures/"*) e=${e#/proc/}; kill -9 "${e%/exe}" 2> /dev/null ;; esac
        done
      }
      trap 'fixture_leftovers; rm -rf "$tmp"' EXIT
      trap 'exit 143' TERM INT HUP
      # Stock's exports of the fixture modules are the references the fixtures are compared with: a test whose export
      # the shared data lacks fails and records it (LEAP_FIXTURE_STOCK_REQUESTS); fixture-stock.py makes those in the
      # shared data for this run and in OUT/fixture-stock for the lane to publish, and the tests run again, until no
      # test asks for one more (a test can ask anew past a first build).
      requests=$d/stock-requests.jsonl
      : > "$out/fixtures.log"
      : > "$requests"
      suite() {
        (cd "$tree/leap" && LEAP_FIXTURE_STOCK_REQUESTS=$requests TMPDIR=$tmp cargo test --release --no-fail-fast --test checkpoints \
          --target-dir target/fixtures -- "$@") >> "$out/fixtures.log" 2>&1 || true
      }
      # Every test binary runs whatever another one's tests did (--no-fail-fast): a failing binary stops none after it.
      suite ${1:+--exact} "$@"
      (cd "$tree/leap" && cargo test --release --no-fail-fast --lib --bins --target-dir target/fixtures -- ${1:+--exact} "$@") >> "$out/fixtures.log" 2>&1 || true
      (cd "$tree/leap" && cargo test --release --no-fail-fast --manifest-path lean-rt/Cargo.toml --target-dir target/fixtures -- ${1:+--exact} "$@") >> "$out/fixtures.log" 2>&1 || true
      # A test stops at its first missing export, so a fixture of N modules asks for one more each round: the rounds go
      # on while a round asks for an export not tried yet. One that asks only for exports already tried (stock could not
      # make them) ends them, and those tests' failures stand.
      seen=0
      tried=$d/stock-tried.txt
      : > "$tried"
      while :; do
        new=$(tail -n +$((seen + 1)) "$requests")
        seen=$(wc -l < "$requests")
        [ -n "$new" ] || break
        fresh=$(comm -23 <(echo "$new" | python3 -c 'import json, sys; [print(json.loads(l)["key"]) for l in sys.stdin]' | sort -u) <(sort -u "$tried"))
        [ -n "$fresh" ] || break
        echo "$fresh" >> "$tried"
        python3 -B "$tree/bench/file-build/fixture-stock.py" "$requests" "$s/fixture-stock" >> "$d/stock.log" 2>&1 || true
        mkdir -p "$out/fixture-stock"
        echo "$fresh" | while read -r key; do [ ! -d "$s/fixture-stock/$key" ] || cp -a "$s/fixture-stock/$key" "$out/fixture-stock/"; done
        mapfile -t again < <(echo "$new" | python3 -c 'import json, sys; [print(json.loads(l)["test"]) for l in sys.stdin]' | sort -u)
        suite --exact "${again[@]}"
      done
      # The tests a plain `cargo test` skips (#[ignore]), each in a process of its own (bench/ignored-tests.sh), built in
      # the suite's target directory. Each test's output follows the rest of the suite's, whole.
      CARGO_TARGET_DIR=target/fixtures bash "$tree/bench/ignored-tests.sh" "$tree" "$d" "$@"
      cat "$d"/ignored/*.log >> "$out/fixtures.log" 2> /dev/null || true
      python3 - "$out/fixtures.log" "$d" <<'EOF'
# libtest's output: each test's line (`test NAME ... ok` or FAILED), then a failed test's captured output under
# `---- NAME stdout ----`, up to the next such header or the list of failures.
import json, re, sys
from pathlib import Path
log, d = Path(sys.argv[1]).read_text(errors='replace').splitlines(), Path(sys.argv[2])
results, output, current = {}, {}, None
for line in log:
    if m := re.fullmatch(r'test (\S+)(?: - should panic)? \.\.\. (ok|FAILED)', line):
        results[m.group(1)] = m.group(2) == 'ok'
    elif m := re.fullmatch(r'---- (\S+) stdout ----', line):
        current = output.setdefault(m.group(1), [])
    elif line in ('failures:', 'successes:') or line.startswith('test result: '):
        current = None
    elif current is not None:
        current.append(line)
(d / 'results.jsonl').write_text(''.join(json.dumps({'test': t, 'pass': ok}) + '\n' for t, ok in sorted(results.items())))
for t, ok in results.items():
    if not ok:
        (d / f'{t}.report').write_text('\n'.join(output.get(t, ['(no output)'])[:80]).strip() + '\n')
EOF
    else
      { echo "the fixture suite did not build:"; tail -40 "$d/build.log"; } > "$d/build.report"
    fi
    ;;
  interp)
    for side in native off; do
      d=$out/interp/$side
      mkdir -p "$d"
      (
        if [ "$side" = off ]; then export LEAP_NATIVE=off; fi
        file_build "$bin" aeneas "$d/files" Aeneas.Data.Coinductive.CoInd
      )
    done
    python3 - "$out/interp/native/files" "$out/interp/off/files" > "$out/interp/files.report" <<'EOF'
# Every output file of the native run A and the interpreted run B byte for byte, but the measurements: measurement
# fields in the build status, a build's run reports, logs, and the build's dependency cache (deps/).
import json, os, sys
a, b = sys.argv[1:]
lines = lambda p, drop: [json.dumps({k: v for k, v in json.loads(l).items() if k not in drop}, sort_keys=True) for l in open(p)]
measured = {
    'status.jsonl': ('countersSound', 'instructions', 'instructionParts', 'coreTactics', 'metaRuns', 'compileRuns', 'elaborationRuns', 'memory'),
}
files = lambda d: {os.path.relpath(os.path.join(r, f), d) for r, _, fs in os.walk(d) if not os.path.relpath(r, d).startswith('deps')
                   for f in fs if f not in ('memory.json', 'memory-samples.jsonl', 'trace.jsonl', 'externs.json') and not f.endswith('.log')}
fa, fb = files(a), files(b)
for f in sorted(fa ^ fb):
    print(f'{f}: only in the {"native" if f in fa else "interpreted"} run')
for f in sorted(fa & fb):
    pa, pb = os.path.join(a, f), os.path.join(b, f)
    name = os.path.basename(f)
    same = lines(pa, measured[name]) == lines(pb, measured[name]) if name in measured else open(pa, 'rb').read() == open(pb, 'rb').read()
    if not same:
        print(f'{f}: differs')
if not fa:
    print('no outputs')
EOF
    [ -s "$out/interp/files.report" ] || rm "$out/interp/files.report"
    ;;
  *) echo "validate-part.sh: unknown part $part" >&2; exit 2 ;;
esac
