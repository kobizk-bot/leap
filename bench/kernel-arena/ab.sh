#!/usr/bin/env bash
# kernel-arena/ab.sh OUT [ROUNDS] [BASE]: the speed A/B every kernel change lands with, run on one VM from the
# candidate's checkout as `bench/kernel-arena/ab.sh OUT [ROUNDS] [BASE]`. The base
# is BASE when given (e.g. `$(git merge-base HEAD origin/main)` computed on the host where `origin/main` is current, or
# `HEAD` for a same-SHA A/A), else `git merge-base HEAD origin/main`; the candidate is the checkout as synced. Both are
# built from scratch in the same fixed directories (`/var/tmp/kernel-ab/work`, `/var/tmp/kernel-ab/pgo`,
# `/var/tmp/kernel-ab/target`, outside /home/agent, so nothing of it is copied back and RUSTFLAGS stay identical across
# builds) with the arena's PGO recipe (`kernel/build.sh`: `-Ctarget-cpu=native`, Init prelude profile, build-script
# `.profraw`s discarded before training, corrupted LLVM-23 >1e9 counter blocks filtered), differing from
# `kernel/build.sh` only by single-threaded training (`KERNEL_THREADS=1`) for repeatable profiles. The cached base
# binary is stored at `/var/tmp/kernel-ab/base-$base-$recipe`, keyed by both the base SHA and this script's hash (and
# rebuilt fresh whenever `base == cand`). Then:
# - the Mathlib export is read once into page cache to eliminate round-1 cold-cache skew;
# - ROUNDS (5 by default) rounds of the arena's Mathlib test (run.sh's export, KERNEL_THREADS=4), alternating order
#   (`base cand` on odd rounds, `cand base` on even rounds), under perf stat (instructions:u, instructions, task-clock,
#   wall), GNU time (peak RSS), and `/proc/stat` CPU steal (`st` delta): OUT/{base,cand}-R.{perf,time,log,stat}. A run
#   whose hypervisor steal exceeds STEAL_MAX% (default 15) is retried up to STEAL_RETRIES times (default 2), keeping the
#   lowest-steal attempt;
# - the Lean Kernel Arena's test archive with both binaries, every good/ test to be accepted and every bad/ test
#   rejected: OUT/{base,cand}-tests.tsv (expected, exit, verdict, seconds, test, instructions:u) and OUT/tests.sha256;
# - the candidate's unit tests (`cargo test --release`) and the regression oracle (tests/regress.py) on both binaries:
#   OUT/test.txt, OUT/{base,cand}-regress.log, OUT/{base,cand}-regress.tsv, OUT/regress-confirm.tsv, OUT/regress.txt;
# - OUT/summary.json and OUT/summary.txt (plus OUT/lscpu.txt and OUT/binaries.sha256): per side the median instructions,
#   median CPU time (task-clock), median and minimum wall time, median/max steal %, and median peak RSS, the candidate's
#   changes in each, the test counts, every test whose verdict differs between the sides, and the verdict (exits 0 on
#   pass, 1 on fail): pass when the candidate accepted Mathlib in every round, its unit tests passed, both regression
#   oracle runs completed with no new or changed failures over base and no expected-pass/reject cases timing out or
#   OOMing on both sides, the arena test list is non-empty and matches base with no wrong or
#   worsened tests, user instructions rose at most 0.1% (primary gate), every arena test and completed regress case
#   recorded a positive instructions:u count and no arena test or regress case with >= 50M base user instructions rose
#   more than 2% (or regressed from a completed base verdict to timeout/OOM on candidate; flagged cases are rerun over
#   3 alternating rounds comparing medians before failing), and median peak RSS at most 3%. CPU time
#   (task-clock), steal % and wall time are recorded next to each round and in the summary, not gated.
#
# Measurement policy:
# 1. Every kernel item runs this VM gate (instructions:u <= 0.1%, per-test >= 50M instructions:u <= 2%, peak RSS <= 3%;
#    task-clock, steal and wall recorded per round, not gated).
# 2. Host wall-time runs only where an item changes parallelism or I/O overlap (e.g. checking-while-reading) and for one
#    final comparison before freeze: under a dedicated systemd user slice (`systemd-run --user --unit=kernel-ab-host
#    --slice=kernel-ab.slice -p CPUWeight=1000 ...`), only when host load < 2 and outside the midnight CET nightly
#    window, with build/outputs under ~/scratch/kernel-ab-host cleaned up afterwards; never compare host and VM counts.
# 3. Standing against the Lean Kernel Arena leaderboard comes from VM runs only.
set -uo pipefail
mkdir -p "$1"
out=$(cd "$1" && pwd)
rounds=${2:-5}
tree=$(git rev-parse --show-toplevel)
cache=$HOME/.cache/kernel-arena
in=$cache/mathlib.ndjson
want=$(cut -d' ' -f1 "$tree/bench/kernel-arena/mathlib.ndjson.sha256")
digest() { [ -s "$in" ] && sha256sum "$in" | cut -d' ' -f1; }
[ "$(digest)" = "$want" ] || "$tree/bench/kernel-arena/export.sh" "$cache" > "$out/export.log" 2>&1
[ "$(digest)" = "$want" ] || { echo "ab: the Mathlib export's sha256 is not $want (see $out/export.log)" >&2; exit 1; }
sudo sysctl -q kernel.perf_event_paranoid=1
lscpu > "$out/lscpu.txt" 2>&1 || true

if [ -n "${3:-}" ]; then
  base=$(git -C "$tree" rev-parse --verify "${3}^{commit}") || { echo "ab: invalid base commit $3" >&2; exit 1; }
else
  base=$(git -C "$tree" merge-base HEAD origin/main)
fi
cand=$(git -C "$tree" rev-parse HEAD)
echo "$base" > "$out/base"
echo "$cand" > "$out/cand"
recipe=$(sha256sum "$(readlink -f "$0")" | cut -c1-12)
bin=/var/tmp/kernel-ab/bin
work=/var/tmp/kernel-ab/work
pwork=/var/tmp/kernel-ab/pgo
target=/var/tmp/kernel-ab/target
mkdir -p "$bin"

host=$(rustc -vV | sed -n 's/^host: //p')
profdata="$(rustc --print sysroot)/lib/rustlib/$host/bin/llvm-profdata"
[ -x "$profdata" ] || { echo "ab: llvm-profdata not found" >&2; exit 1; }

build_pgo() {
  local src=$1 dest=$2 log=$3
  (
    set -euo pipefail
    cd "$src"
    rm -rf "$pwork" "$target"
    mkdir -p "$pwork/profile"
    trap 'rm -rf "$pwork"' EXIT
    local profile=$pwork/profile
    RUSTFLAGS="-Ctarget-cpu=native -Cprofile-generate=$profile" cargo build --release --locked --target-dir "$target/pgo-generate"
    # Drop build-script profiles written during cargo build so only the kernel's training run enters merged.profdata.
    rm -f "$profile"/*.profraw
    elan run --install "$(cat verification/refinement/lean-toolchain)" leanexport Init.Prelude > "$pwork/init-prelude.ndjson"
    KERNEL_THREADS=1 "$target/pgo-generate/release/leap-kernel" < "$pwork/init-prelude.ndjson" >/dev/null
    "$profdata" merge --text -o "$pwork/merged.txt" "$profile"
    # Work around corrupted >1e9 IR-PGO counter blocks (log each dropped block and the max surviving counter).
    awk 'BEGIN{RS=""; FS="\n"; ORS="\n\n"; kept_max=0; kept_str="0"; dropped=0} /^#/ {print; next} {vals=0; bad=0; bmax=0; bstr="0"; for (i=1; i<=NF; i++) {if ($i == "# Counter Values:") {vals=1; continue} if (vals && $i ~ /^[0-9]+$/) {v=$i+0; if (v > bmax) {bmax=v; bstr=$i} if (v > 1000000000) bad=1}} if (bad) {dropped++; printf "pgo-filter: dropped %s (max counter %s)\n", $1, bstr > "/dev/stderr"} else {if (bmax > kept_max) {kept_max=bmax; kept_str=bstr} print}} END{printf "pgo-filter: dropped %d block(s), max surviving counter %s\n", dropped, kept_str > "/dev/stderr"}' \
      "$pwork/merged.txt" > "$pwork/clean.txt"
    "$profdata" merge -o "$pwork/merged.profdata" "$pwork/clean.txt"
    RUSTFLAGS="-Ctarget-cpu=native -Cprofile-use=$pwork/merged.profdata" cargo build --release --locked --target-dir "$target"
    cp "$target/release/leap-kernel" "$dest"
  ) > "$log" 2>&1 || return 1
  local compiles
  compiles=$(grep -c 'Compiling leap-kernel ' "$log" || true)
  if [ "$compiles" -ne 2 ]; then
    echo "ab: expected 2 'Compiling leap-kernel' builds in $log, found $compiles" >&2
    return 1
  fi
}

b=/var/tmp/kernel-ab/base-$base-$recipe
if [ "$base" = "$cand" ] || [ ! -x "$b/leap-kernel" ]; then
  rm -rf "$work" "$b"
  mkdir -p "$work" "$b"
  git -C "$tree" archive "$base" kernel | tar -x -C "$work"
  build_pgo "$work/kernel" "$b/leap-kernel" "$out/build-base.log" || { echo "ab: the base does not build" >&2; exit 1; }
fi
cp "$b/leap-kernel" "$bin/base"

rm -rf "$work"
mkdir -p "$work/kernel"
rsync -a --exclude target "$tree/kernel/" "$work/kernel/"
build_pgo "$work/kernel" "$bin/cand" "$out/build-cand.log" || { echo "ab: the candidate does not build" >&2; exit 1; }
rm -rf "$work"

sha256sum "$bin/base" "$bin/cand" > "$out/binaries.sha256"

# Warm the Mathlib export in page cache once so round 1 has no cold-cache skew.
cat "$in" > /dev/null

steal_max=${STEAL_MAX:-15}
steal_retries=${STEAL_RETRIES:-2}

run_one() {
  local side=$1 r=$2
  local best_steal=999999 attempt=0
  while :; do
    local s0 s1 steal code is_better ok_steal
    s0=$(head -n1 /proc/stat)
    KERNEL_THREADS=4 perf stat -j -o "$out/$side-$r.perf.try" -e duration_time,task-clock,instructions:u,instructions -- \
      /usr/bin/time -f '%e %M' -o "$out/$side-$r.time.try" "$bin/$side" < "$in" > "$out/$side-$r.log.try" 2>&1
    code=$?
    s1=$(head -n1 /proc/stat)
    steal=$(awk -v a="$s0" -v b="$s1" 'BEGIN{
      split(a,x); split(b,y); tot=0;
      for(i=2;i<=9;i++) tot += (y[i]-x[i]);
      st = (y[9]-x[9]);
      printf "%.2f", (tot>0 ? 100.0*st/tot : 0.0)
    }')
    is_better=$(awk -v s="$steal" -v b="$best_steal" 'BEGIN{print (s+0 < b+0) ? 1 : 0}')
    if [ "$code" -ne 0 ] || [ "$is_better" -eq 1 ]; then
      best_steal=$steal
      mv "$out/$side-$r.perf.try" "$out/$side-$r.perf"
      mv "$out/$side-$r.time.try" "$out/$side-$r.time"
      mv "$out/$side-$r.log.try" "$out/$side-$r.log"
      echo "$code" > "$out/$side-$r.exit"
      printf '%s\n%s\n%s %s\n' "$s0" "$s1" "$steal" "$attempt" > "$out/$side-$r.stat"
    else
      rm -f "$out/$side-$r.perf.try" "$out/$side-$r.time.try" "$out/$side-$r.log.try"
    fi
    ok_steal=$(awk -v s="$steal" -v m="$steal_max" 'BEGIN{print (s+0 <= m+0) ? 1 : 0}')
    if [ "$code" -ne 0 ] || [ "$ok_steal" -eq 1 ] || [ "$attempt" -ge "$steal_retries" ]; then
      break
    fi
    attempt=$((attempt + 1))
  done
}

for r in $(seq 1 "$rounds"); do
  if [ $((r % 2)) -eq 1 ]; then pair="base cand"; else pair="cand base"; fi
  for side in $pair; do
    run_one "$side" "$r"
  done
done

tests=$cache/tests
curl -sSfL -o "$cache/tests.tar.gz.tmp" https://arena.lean-lang.org/lean-arena-tests.tar.gz \
  || { rm -f "$cache/tests.tar.gz.tmp"; echo "ab: failed to download arena tests" >&2; exit 1; }
sha=$(sha256sum "$cache/tests.tar.gz.tmp" | cut -d' ' -f1)
[ -n "$sha" ] || { rm -f "$cache/tests.tar.gz.tmp"; echo "ab: empty sha256 for arena tests" >&2; exit 1; }
if [ "$(cat "$tests/sha256" 2>/dev/null)" != "$sha" ]; then
  rm -rf "$tests.tmp"
  mkdir -p "$tests.tmp"
  tar -xzf "$cache/tests.tar.gz.tmp" -C "$tests.tmp" \
    || { rm -rf "$tests.tmp" "$cache/tests.tar.gz.tmp"; echo "ab: failed to extract arena tests" >&2; exit 1; }
  echo "$sha" > "$tests.tmp/sha256"
  rm -rf "$tests"
  mv "$tests.tmp" "$tests"
fi
rm -f "$cache/tests.tar.gz.tmp"
echo "$sha" > "$out/tests.sha256"
for side in base cand; do
  : > "$out/$side-tests.tsv"
  (cd "$tests" && find good bad -name '*.ndjson' | sort) | while read -r f; do
    start=$(date +%s.%N)
    rm -f "$out/test.perf"
    KERNEL_THREADS=4 perf stat -x, -e instructions:u -o "$out/test.perf" -- \
      timeout 600 "$bin/$side" < "$tests/$f" > /dev/null 2>&1
    code=$?
    secs=$(echo "$(date +%s.%N) - $start" | bc)
    insns=$(awk -F, '$3 == "instructions:u" && $1 ~ /^[0-9]+$/ { print $1; exit }' "$out/test.perf" 2>/dev/null || true)
    [ -n "$insns" ] || insns=0
    expect=${f%%/*}
    case $code in 0) got=good ;; 1) got=bad ;; 2) got=declined ;; 124) got=timeout ;; *) got=error ;; esac
    if [ "$got" = "$expect" ]; then v=correct; elif [ "$got" = declined ]; then v=declined; else v=wrong; fi
    printf '%s\t%s\t%s\t%.2f\t%s\t%s\n' "$expect" "$code" "$v" "$secs" "$f" "$insns" >> "$out/$side-tests.tsv"
  done
done
rm -f "$out/test.perf"

# Confirm any single arena test (>= 50M base instructions:u) that exceeded +2% on the first pass by rerunning
# just that test for 3 alternating rounds and comparing median instructions:u, eliminating 4-thread single-run jitter.
: > "$out/tests-confirm.tsv"
python3 - "$out" <<'PY' | while read -r f; do
import sys
out = sys.argv[1]
def load(side):
    d = {}
    for l in open(f'{out}/{side}-tests.tsv'):
        r = l.rstrip('\n').split('\t')
        if len(r) > 5:
            try:
                d[r[4]] = float(r[5])
            except ValueError:
                pass
    return d
bt, ct = load('base'), load('cand')
for k in sorted(ct):
    b, c = bt.get(k, 0.0), ct.get(k, 0.0)
    if b >= 50_000_000 and c > 0 and c / b - 1 > 0.02:
        print(k)
PY
  for r in 1 2 3; do
    if [ $((r % 2)) -eq 1 ]; then pair="base cand"; else pair="cand base"; fi
    for side in $pair; do
      rm -f "$out/test.perf"
      KERNEL_THREADS=4 perf stat -x, -e instructions:u -o "$out/test.perf" -- \
        timeout 600 "$bin/$side" < "$tests/$f" > /dev/null 2>&1 || true
      insns=$(awk -F, '$3 == "instructions:u" && $1 ~ /^[0-9]+$/ { print $1; exit }' "$out/test.perf" 2>/dev/null || true)
      [ -n "$insns" ] || insns=0
      printf '%s\t%s\t%s\t%s\n' "$f" "$r" "$side" "$insns" >> "$out/tests-confirm.tsv"
    done
  done
done
rm -f "$out/test.perf"

(cd "$tree/kernel" && cargo test --release 2>&1 | grep -E 'test result|FAILED|panicked|^error' | sort | uniq -c) \
  > "$out/test.txt"
for side in base cand; do
  : > "$out/$side-regress.tsv"
  (cd "$tree/kernel" && CHECKER=$bin/$side CONLECHE=/home/agent/code/con-leche REGRESS_PERF_TSV="$out/$side-regress.tsv" \
    python3 tests/regress.py > "$out/$side-regress.log" 2>&1;
    echo "exit $?" >> "$out/$side-regress.log")
done
tail -4 "$out/cand-regress.log" > "$out/regress.txt"

# Confirm any regress case that exceeded +2% on the first pass (when >= 50M base instructions:u),
# or regressed from any completed base verdict to timeout/out-of-memory on the candidate, by
# rerunning just that exact case for 3 alternating rounds and comparing median instructions:u.
: > "$out/regress-confirm.tsv"
python3 - "$out" <<'PY' | while read -r name; do
import sys
out = sys.argv[1]
def load(side):
    d = {}
    for l in open(f'{out}/{side}-regress.tsv'):
        r = l.rstrip('\n').split('\t')
        if len(r) >= 3:
            try:
                v = float(r[2])
            except ValueError:
                v = 0.0
            d[r[0]] = (r[1], v)
    return d
br, cr = load('base'), load('cand')
for k in sorted(cr):
    if k not in br:
        continue
    b_act, b = br[k]
    c_act, c = cr[k]
    if b_act in ('timeout', 'out-of-memory'):
        continue
    if c_act in ('timeout', 'out-of-memory') or (b >= 50_000_000 and c > 0 and c / b - 1 > 0.02):
        print(k)
PY
  for r in 1 2 3; do
    if [ $((r % 2)) -eq 1 ]; then pair="base cand"; else pair="cand base"; fi
    for side in $pair; do
      rm -f "$out/regress-confirm-one.tsv"
      (cd "$tree/kernel" && CHECKER=$bin/$side CONLECHE=/home/agent/code/con-leche \
        REGRESS_JOBS=1 REGRESS_EXACT=1 REGRESS_PERF_TSV="$out/regress-confirm-one.tsv" \
        python3 tests/regress.py "$name" > /dev/null 2>&1 || true)
      insns=$(awk -F'\t' -v k="$name" '$1 == k && $2 != "timeout" && $2 != "out-of-memory" { print $3; exit }' "$out/regress-confirm-one.tsv" 2>/dev/null || true)
      [ -n "$insns" ] || insns=0
      printf '%s\t%s\t%s\t%s\n' "$name" "$r" "$side" "$insns" >> "$out/regress-confirm.tsv"
    done
  done
done
rm -f "$out/regress-confirm-one.tsv"

python3 - "$out" "$rounds" <<'PY'
import json, re, statistics, sys
out, rounds = sys.argv[1], int(sys.argv[2])
def counters(side, r):
    c = {}
    for line in open(f'{out}/{side}-{r}.perf'):
        if line.startswith('{'):
            e = json.loads(line)
            if e.get('counter-value') not in (None, '<not counted>', '<not supported>'):
                c[e['event']] = float(e['counter-value'])
    wall, rss = open(f'{out}/{side}-{r}.time').read().split()[-2:]
    stat_lines = open(f'{out}/{side}-{r}.stat').read().splitlines()
    s0 = [int(x) for x in stat_lines[0].split()[1:9]]
    s1 = [int(x) for x in stat_lines[1].split()[1:9]]
    d_tot = sum(b - a for a, b in zip(s0, s1))
    d_steal = s1[7] - s0[7] if len(s0) >= 8 and len(s1) >= 8 else 0
    steal_pct = round(100.0 * d_steal / d_tot, 2) if d_tot > 0 else 0.0
    retries = int(stat_lines[2].split()[1]) if len(stat_lines) >= 3 else 0
    return {'instructions:u': c['instructions:u'], 'instructions': c['instructions'], 'cpu': c['task-clock'] / 1e3,
            'wall': float(wall), 'rss_kib': int(rss), 'steal_pct': steal_pct, 'steal_retries': retries,
            'exit': int(open(f'{out}/{side}-{r}.exit').read())}
def tests(side):
    rows = [l.rstrip('\n').split('\t') for l in open(f'{out}/{side}-tests.tsv')]
    return {r[4]: r for r in rows}
def regress_fails(side):
    text = open(f'{out}/{side}-regress.log').read()
    # Map case -> (expected, got) so even a changed outcome on a base-failing case is caught.
    fails = {}
    for m in re.finditer(r'^FAIL (\S+): expected (\S+), got (\S+)', text, re.M):
        fails[m.group(1)] = f'expected {m.group(2)}, got {m.group(3)}'
    done = bool(re.search(r'^\d+/\d+ as expected$', text, re.M))
    return done, fails
def test_insns(row):
    try:
        v = float(row[5]) if len(row) > 5 else 0.0
        return v if v > 0 else None
    except ValueError:
        return None
def regress_perf(side):
    rows = {}
    for l in open(f'{out}/{side}-regress.tsv'):
        r = l.rstrip('\n').split('\t')
        if len(r) >= 3:
            try:
                v = float(r[2])
            except ValueError:
                v = 0.0
            rows[r[0]] = (r[1], v if v > 0 else None)
    return rows
s = {}
for side in ('base', 'cand'):
    runs = [counters(side, r) for r in range(1, rounds + 1)]
    t = tests(side)
    verdicts = [r[2] for r in t.values()]
    s[side] = {'runs': runs, 'instructions:u': statistics.median(r['instructions:u'] for r in runs),
               'instructions': statistics.median(r['instructions'] for r in runs),
               'cpu': statistics.median(r['cpu'] for r in runs),
               'wall': statistics.median(r['wall'] for r in runs),
               'wall_min': min(r['wall'] for r in runs),
               'steal_pct': statistics.median(r['steal_pct'] for r in runs),
               'steal_max': max(r['steal_pct'] for r in runs),
               'rss_kib': statistics.median(r['rss_kib'] for r in runs),
               'accepted': all(r['exit'] == 0 for r in runs),
               'tests': {v: verdicts.count(v) for v in sorted(set(verdicts))},
               'test_seconds': sum(float(r[3]) for r in t.values()),
               'test_instructions:u': sum(test_insns(r) or 0.0 for r in t.values())}
bt, ct = tests('base'), tests('cand')
rank = {'correct': 2, 'declined': 1, 'wrong': 0}
changed = [f'{k}: {bt[k][2]} -> {ct[k][2]}' for k in sorted(ct) if k in bt and bt[k][2] != ct[k][2]]
worse = [f'{k}: {bt[k][2]} -> {ct[k][2]}' for k in sorted(ct)
         if k in bt and rank.get(ct[k][2], 0) < rank.get(bt[k][2], 0)]
slower = [f'{k}: {bt[k][3]} s -> {ct[k][3]} s' for k in sorted(ct)
          if k in bt and float(ct[k][3]) > 1 and float(ct[k][3]) > 2 * float(bt[k][3])]
missing_insns = [f'{side}:{k}' for side, tbl in (('base', bt), ('cand', ct))
                 for k in sorted(tbl) if test_insns(tbl[k]) is None]
# Gate single arena tests >= 50M base user instructions (above ~3ms startup noise) at +2%,
# using 3-round confirmation medians when a test exceeded +2% on the first pass.
confirm = {}
for line in open(f'{out}/tests-confirm.tsv'):
    k, _r, side, val = line.rstrip('\n').split('\t')
    try:
        v = float(val)
    except ValueError:
        v = 0.0
    confirm.setdefault(k, {'base': [], 'cand': []})[side].append(v)
more_insns = []
for k in sorted(ct):
    if k not in bt:
        continue
    bi, ci = test_insns(bt[k]), test_insns(ct[k])
    if bi is None or ci is None or bi < 50_000_000 or ci / bi - 1 <= 0.02:
        continue
    if k in confirm and confirm[k]['base'] and confirm[k]['cand']:
        if any(v <= 0 for v in confirm[k]['base']) or any(v <= 0 for v in confirm[k]['cand']):
            missing_insns.append(f'confirm:{k}')
            continue
        bi = statistics.median(confirm[k]['base'])
        ci = statistics.median(confirm[k]['cand'])
    if bi >= 50_000_000 and ci / bi - 1 > 0.02:
        more_insns.append(f'{k}: {bi/1e6:.1f} M -> {ci/1e6:.1f} M ({ci/bi - 1:+.2%})')
br, cr = regress_perf('base'), regress_perf('cand')
for side, tbl in (('base', br), ('cand', cr)):
    s[side]['regress_instructions:u'] = sum(
        v for act, v in tbl.values() if act not in ('timeout', 'out-of-memory') and v is not None
    )
missing_reg_insns = [
    f'{side}:{k}'
    for side, tbl in (('base', br), ('cand', cr))
    for k, (actual, val) in sorted(tbl.items())
    if actual not in ('timeout', 'out-of-memory') and val is None
]
reg_confirm = {}
for line in open(f'{out}/regress-confirm.tsv'):
    k, _r, side, val = line.rstrip('\n').split('\t')
    try:
        v = float(val)
    except ValueError:
        v = 0.0
    reg_confirm.setdefault(k, {'base': [], 'cand': []})[side].append(v)
more_reg_insns = []
for k in sorted(cr):
    if k not in br:
        continue
    b_act, bi = br[k]
    c_act, ci = cr[k]
    if b_act in ('timeout', 'out-of-memory') or bi is None:
        continue
    cand_no_verdict = c_act in ('timeout', 'out-of-memory')
    if not cand_no_verdict and (bi < 50_000_000 or ci is None or ci / bi - 1 <= 0.02):
        continue
    if k in reg_confirm and reg_confirm[k]['base'] and reg_confirm[k]['cand']:
        if any(v <= 0 for v in reg_confirm[k]['base']) or any(v <= 0 for v in reg_confirm[k]['cand']):
            missing_reg_insns.append(f'confirm:{k}')
            continue
        bi = statistics.median(reg_confirm[k]['base'])
        ci = statistics.median(reg_confirm[k]['cand'])
    elif cand_no_verdict:
        missing_reg_insns.append(f'cand:{k}({c_act})')
        continue
    if bi >= 50_000_000 and ci / bi - 1 > 0.02:
        more_reg_insns.append(f'{k}: {bi/1e6:.1f} M -> {ci/1e6:.1f} M ({ci/bi - 1:+.2%})')
delta = {k: s['cand'][k] / s['base'][k] - 1 for k in ('instructions:u', 'instructions', 'cpu', 'rss_kib', 'wall', 'wall_min')}
delta['wall_paired'] = statistics.median(
    c['wall'] / b['wall'] - 1 for b, c in zip(s['base']['runs'], s['cand']['runs'])
)
test_txt = open(f'{out}/test.txt').read()
base_reg_ok, base_reg_fails = regress_fails('base')
cand_reg_ok, cand_reg_fails = regress_fails('cand')
new_or_changed_reg = sorted(
    f'{k} ({base_reg_fails.get(k, "pass")} -> {v})'
    for k, v in cand_reg_fails.items()
    if base_reg_fails.get(k) != v
)
both_no_verdict_reg = sorted(
    f'{k} ({v})'
    for k, v in cand_reg_fails.items()
    if base_reg_fails.get(k) == v and (v.endswith(', got timeout') or v.endswith(', got out-of-memory'))
)
failures = []
if not s['base']['accepted']: failures.append('the base did not accept Mathlib in every round')
if not s['cand']['accepted']: failures.append('the candidate did not accept Mathlib in every round')
if 'FAILED' in test_txt or 'panicked' in test_txt or 'error' in test_txt or 'test result' not in test_txt: failures.append('unit tests')
if not base_reg_ok or not cand_reg_ok or new_or_changed_reg or both_no_verdict_reg:
    reg_parts = []
    if not base_reg_ok: reg_parts.append('base did not complete')
    if not cand_reg_ok: reg_parts.append('cand did not complete')
    if new_or_changed_reg: reg_parts.append(f"{len(new_or_changed_reg)} regressed: {', '.join(new_or_changed_reg[:5])}")
    if both_no_verdict_reg: reg_parts.append(f"{len(both_no_verdict_reg)} timed out/OOM on both sides: {', '.join(both_no_verdict_reg[:5])}")
    failures.append(f"regression oracle ({'; '.join(reg_parts)})")
if not ct: failures.append('no arena tests ran')
elif set(ct) != set(bt): failures.append(f"arena test list mismatch (base {len(bt)}, cand {len(ct)})")
if s['cand']['tests'].get('wrong'): failures.append(f"{s['cand']['tests']['wrong']} wrong arena tests")
if worse: failures.append(f"{len(worse)} worse arena tests: {', '.join(worse[:5])}")
if delta['instructions:u'] > 0.001: failures.append(f"instructions:u {delta['instructions:u']:+.3%}")
if missing_insns: failures.append(f"{len(missing_insns)} arena test(s) missing instructions:u: {', '.join(missing_insns[:5])}")
if more_insns: failures.append(f"{len(more_insns)} arena test(s) >+2% instructions:u: {', '.join(more_insns[:5])}")
if not cr: failures.append('no regress perf rows recorded')
elif set(cr) != set(br): failures.append(f"regress perf list mismatch (base {len(br)}, cand {len(cr)})")
if missing_reg_insns: failures.append(f"{len(missing_reg_insns)} regress case(s) missing instructions:u: {', '.join(missing_reg_insns[:5])}")
if more_reg_insns: failures.append(f"{len(more_reg_insns)} regress case(s) >+2% instructions:u: {', '.join(more_reg_insns[:5])}")
if delta['rss_kib'] > 0.03: failures.append(f"peak RSS {delta['rss_kib']:+.2%}")
summary = {'base': open(f'{out}/base').read().strip(), 'cand': open(f'{out}/cand').read().strip(), 'rounds': rounds,
           'sides': s, 'delta': delta, 'verdict_changes': changed, 'worse_verdicts': worse, 'much_slower_tests': slower,
           'missing_instructions_tests': missing_insns, 'more_instructions_tests': more_insns,
           'missing_instructions_regress': missing_reg_insns, 'more_instructions_regress': more_reg_insns,
           'regress': {'base_fails': base_reg_fails, 'cand_fails': cand_reg_fails, 'regressed': new_or_changed_reg,
                       'both_no_verdict': both_no_verdict_reg},
           'verdict': 'pass' if not failures else 'fail', 'failures': failures}
json.dump(summary, open(f'{out}/summary.json', 'w'), indent=1)
lines = [f"base {summary['base'][:10]}  cand {summary['cand'][:10]}  {rounds} rounds, arena Mathlib, 4 threads"]
for side in ('base', 'cand'):
    x = s[side]
    lines.append(f"{side}: instructions:u {x['instructions:u']/1e9:.1f} G  instructions {x['instructions']/1e9:.1f} G  "
                 f"cpu {x['cpu']:.1f} s  wall {x['wall']:.1f} s (min {x['wall_min']:.1f} s, steal med {x['steal_pct']:.1f}% max {x['steal_max']:.1f}%)  "
                 f"RSS {x['rss_kib']/2**20:.2f} GiB  arena tests {x['tests']} in {x['test_seconds']:.0f} s")
lines.append('delta: ' + '  '.join(f'{k} {v:+.2%}' for k, v in delta.items()))
if new_or_changed_reg:
    lines.append(f"regress regressed: {', '.join(new_or_changed_reg)}")
if both_no_verdict_reg:
    lines.append(f"regress both timeout/oom: {', '.join(both_no_verdict_reg)}")
lines += [f'verdict change: {c}' for c in changed] + [f'much slower: {c}' for c in slower] + [f'more instructions: {c}' for c in more_insns] + [f'regress more instructions: {c}' for c in more_reg_insns]
lines.append(f"verdict: {summary['verdict']}" + (f" ({'; '.join(failures)})" if failures else ''))
open(f'{out}/summary.txt', 'w').write('\n'.join(lines) + '\n')
print('\n'.join(lines))
sys.exit(0 if not failures else 1)
PY
