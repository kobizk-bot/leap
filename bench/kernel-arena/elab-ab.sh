#!/usr/bin/env bash
# kernel-arena/elab-ab.sh OUT [ROUNDS] [BASE]: leap-side elaboration + kernel-worker A/B gate for
# kernel changes that touch memory, stores, caches, the evaluator, the term store, or the ingest path.
# Run on a pool VM from a checkout outside ~/code/leap-kernel-worktrees/:
#   bench/remote/remote-run submit -- bash bench/kernel-arena/elab-ab.sh OUT [ROUNDS] [BASE]
#
# Fixed workload (two suites, both built over the published CompPoly dependency set with cold page cache
# into per-side isolated LEAP_BUILD_CACHE and HOME/.cache/leap directories):
#   1. comppoly (46 modules): heavy kernel-check/memory modules (BF64.Basic, BF128Ghash.Fast.Kernel,
#      Montgomery Native64x4) plus the 4 CompPoly guard modules.
#   2. mathlib (29 modules): multi-domain Mathlib slice from bench/mathlib-slices/check-files.txt
#      sitting directly above deps/comppoly (Algebra, Analysis/Complex, RingTheory, Topology).
#
# Per suite, runs one measured cold build per binary (capturing the cold dependency-snapshot / ingest /
# cache-population path with symmetric empty caches per side), one unmeasured full warm build so two-stage
# driver/learned caches settle before round 1, and ROUNDS alternating measured rounds. Each measured build records total user instructions (`perf stat -e instructions:u,task-clock`),
# kernel check-phase instructions summed from per-module `status.jsonl` (`instructions.check`), cgroup peak
# anonymous memory (`bench/cgroup-anon-peak.py`), kernel-worker peak PSS (max PSS of `name == "exe"` in
# `memory-samples.jsonl`), peak RSS (`/usr/bin/time`), and wall time.
#
# Verdict (exits 0 on pass, 1 on fail): pass when for both suites every cold and measured round builds cleanly
# with every module's `status == "built"`, matching non-zero module counts, positive instructions:u /
# check_instructions / peakCgroup / kernelWorkerPeakPss (including positive cold peakCgroup and
# kernelWorkerPeakPss), within-side instructions:u spread <= 5.0% and check_instructions spread <= 2.0%,
# median check_instructions rose at most 0.5% (observed noise ~0.06-0.12%), median total instructions:u
# rose at most 1.0%, peakCgroup rose at most 5.0% in both the cold build and the warm median (matching
# bench/gate/verdict.py), and kernelWorkerPeakPss rose at most max(5.0%, 50 MiB) in both the cold build
# and the warm median (avoiding 250 ms sampling jitter on small workers; note a 500 MiB worker may therefore
# grow by up to 10%). The cold line also reports the sum of `dependency snapshot prepared:` and
# `dependencies loaded:` instructions per side.
set -euo pipefail
"$(dirname "$(readlink -f "$0")")/../vm-only.sh" kernel-arena/elab-ab.sh || exit 2
mkdir -p "$1"
out=$(cd "$1" && pwd)
rounds=${2:-3}
tree=$(git rev-parse --show-toplevel)
base=$(git -C "$tree" rev-parse "${3:-$(git -C "$tree" merge-base HEAD origin/main)}")
cand=$(git -C "$tree" rev-parse HEAD)
s=${SCRATCH:-$HOME/code/leap-scratch}
image=$tree/leap/lean-meta/.lake/build/lib/lean

source "$tree/bench/lean-version.sh"
LEAN="$HOME/.elan/toolchains/$LEAN_ELAN/bin/lean"

comppoly_modules=(
  CompPoly.Fields.Binary.BF64.Basic
  CompPoly.Fields.Binary.BF128Ghash.Fast.Kernel
  CompPoly.Fields.Montgomery.Native64x4
  CompPoly.Univariate.Raw.Proofs
  CompPoly.Fields.Binary.Tower.Concrete.Field
  CompPoly.Data.ExtTreeMap.ExtTreeMap
  CompPoly.LinearAlgebra.Dense.KernelInPlaceCorrectness
)

mathlib_modules=(
  Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
  Mathlib.RingTheory.PowerSeries.NoZeroDivisors
  Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
  Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
  Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Positive
  Mathlib.Topology.Algebra.RestrictedProduct.Units
)

echo "$base" > "$out/base"
echo "$cand" > "$out/cand"
printf '%s\n' "${comppoly_modules[@]}" > "$out/comppoly-modules.txt"
printf '%s\n' "${mathlib_modules[@]}" > "$out/mathlib-modules.txt"
lscpu > "$out/lscpu.txt"

work=/var/tmp/elab-ab
rm -rf "$work"
mkdir -p "$work/bin" "$work/base-src" "$work/base-target"

# Build candidate (ensure up-to-date)
(cd "$tree/leap" && cargo build --release -q) > "$out/build-cand.log" 2>&1
cp "$tree/leap/target/release/leap-elab" "$work/bin/cand"

# Build base from scratch with identical release profile in /var/tmp
git -C "$tree" archive "$base" | tar -x -C "$work/base-src"
base_crate=$([ -f "$work/base-src/leap/Cargo.toml" ] && echo leap || echo elab)
(cd "$work/base-src/$base_crate" && CARGO_TARGET_DIR="$work/base-target" cargo build --release -q) > "$out/build-base.log" 2>&1
cp "$work/base-target/release/leap-elab" "$work/bin/base"
rm -rf "$work/base-src" "$work/base-target"
sha256sum "$work/bin/base" "$work/bin/cand" > "$out/binaries.sha256"

# Resolve published CompPoly toolchain + dependency set (identical to bench/validate-builds.sh)
tc_name=$(python3 -B "$tree/bench/remote/leapmeta-key.py" dir "$cand")
[ -s "$s/deps/leap/$tc_name/format" ] || { echo "elab-ab: missing toolchain deps/leap/$tc_name" >&2; exit 1; }
deps=$(SCRATCH=$s "$tree/bench/project-set.sh" "$tree" comppoly)
stock_lean_path=$(cat "$s/verif-elab/comppoly-env/lean-path.txt")
lean_path="$stock_lean_path:$image"
proj_checkout="$s/projects/CompPoly"
sampler="$tree/bench/cgroup-anon-peak.py"

# Prepare Mathlib slice inputs once (outside measured rounds) using bench/file-build/dependencies.py
ml_inputs="$work/mathlib-inputs"
python3 -B - "$tree" "$s" "$deps" "$ml_inputs" "${mathlib_modules[@]}" <<'PY' > "$out/mathlib-prep.log" 2>&1
import os, sys
from pathlib import Path

tree, scratch, deps, dest = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])
targets = sys.argv[5:]
os.environ['SCRATCH'] = str(scratch)
sys.path.insert(0, str(tree / 'bench/file-build'))
import dependencies as d

dest.mkdir(parents=True, exist_ok=True)
in_set = {line.split(' ')[0] for line in (deps / 'modules.txt').read_text().splitlines()}
export, meta = scratch / 'term-elab/mathlib-modules', scratch / 'term-elab/meta'
names, _imports = d.filter_inputs(export, meta, dest, targets, include_core_bootstrap=True)
checkout = dest / 'source'
checkout.mkdir()
ml_root = scratch / 'projects/CompPoly/.lake/packages/mathlib'
count = 0
for name in names:
    if name in in_set:
        continue
    src = d.source(ml_root, name)
    if not src.is_file():
        raise ValueError(f'missing Mathlib source for {name}: {src}')
    dst = d.source(checkout, name)
    dst.parent.mkdir(parents=True, exist_ok=True)
    dst.symlink_to(src)
    count += 1
print(f'prepared {count} Mathlib slice modules')
PY
LEAN_PATH="$stock_lean_path" "$LEAN" --run "$tree/bench/file-build/ParseExport.lean" \
  "$ml_inputs/parse.jsonl" "${mathlib_modules[@]}" >> "$out/mathlib-prep.log" 2>&1

run_one() {
  local suite=$1 side=$2 tag=$3
  local d="$work/run-${suite}-${side}-${tag}"
  rm -rf "$d"
  local prefix="$out/${suite}-${side}-${tag}"
  local perf_out="${prefix}.perf"
  local time_out="${prefix}.time"
  local peak_out="${prefix}.peak"
  local log_out="${prefix}.log"
  local status_out="${prefix}.status.jsonl"
  local samples_out="${prefix}.memory-samples.jsonl"

  sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null
  rm -f "$perf_out" "$time_out" "$peak_out" "$log_out" "$status_out" "$samples_out"

  local cmd=()
  if [ "$suite" = comppoly ]; then
    cmd=(
      "$work/bin/$side" build "$proj_checkout" "$deps"
      "$s/verif-elab/comppoly-env/modules" "$s/verif-elab/comppoly-env/meta"
      "$s/parse/stock/comppoly/export.jsonl" "$d" "${comppoly_modules[@]}"
    )
  else
    cmd=(
      "$work/bin/$side" build "$ml_inputs/source" "$deps"
      "$ml_inputs/modules" "$ml_inputs/meta" "$ml_inputs/parse.jsonl" "$d"
      --lake-workspace "$proj_checkout" "${mathlib_modules[@]}"
    )
  fi

  local rc=0
  local side_home="$work/home-$side"
  PEAK="$peak_out" SAMPLER="$sampler" XDG_RUNTIME_DIR="/run/user/$(id -u)" \
    RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}" CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}" \
    LEAP_LOG_STARTUP=1 LEAP_BUILD_CACHE="$work/cache-$side" LEAP_TOOLCHAIN="$s/deps/leap/$tc_name" LEAP_LEAN_PATH="$lean_path" \
    taskset -c 0-7 /usr/bin/systemd-run --user --scope -q --collect -p MemoryAccounting=yes bash -c \
    'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
     perf stat -x, -e instructions:u,task-clock -o "$1" -- env HOME="$3" /usr/bin/time -f "TIME %e %M" -o "$2" "${@:4}"
     status=$?
     kill $sampler 2>/dev/null || true
     wait $sampler 2>/dev/null || true
     exit $status' _ "$perf_out" "$time_out" "$side_home" "${cmd[@]}" \
    > "$log_out" 2>&1 || rc=$?

  echo "$rc" > "${prefix}.exit"
  if [ -s "$d/status.jsonl" ]; then
    cp "$d/status.jsonl" "$status_out"
  else
    : > "$status_out"
  fi
  if [ -s "$d/memory-samples.jsonl" ]; then
    cp "$d/memory-samples.jsonl" "$samples_out"
  else
    : > "$samples_out"
  fi
  rm -rf "$d"
}

# Build per-side native libraries (reusing the host's toolchain object cache in real $HOME), then
# pre-warm Lake's workspace-local lakefile cache under $proj_checkout/.lake once in a throwaway HOME
# so base-cold and cand-cold start from symmetric empty per-side HOME/.cache/leap and LEAP_BUILD_CACHE.
for side in base cand; do
  mkdir -p "$work/cache-$side" "$work/home-$side/.cache"
  [ -d "$HOME/.elan" ] && ln -sfn "$HOME/.elan" "$work/home-$side/.elan"
  LEAP_TOOLCHAIN="$s/deps/leap/$tc_name" "$tree/leap/native.sh" "$work/bin/$side" > "$out/native-$side.log" 2>&1
done
mkdir -p "$work/home-prep/.cache"
[ -d "$HOME/.elan" ] && ln -sfn "$HOME/.elan" "$work/home-prep/.elan"
HOME="$work/home-prep" RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}" CARGO_HOME="${CARGO_HOME:-$HOME/.cargo}" \
  LEAP_TOOLCHAIN="$s/deps/leap/$tc_name" "$work/bin/base" lake-options "$proj_checkout" \
  "${comppoly_modules[@]}" "${mathlib_modules[@]}" > "$out/lake-options-prep.log" 2>&1
rm -rf "$work/home-prep"

# Run one measured cold build + one unmeasured full warm build per binary/suite into per-side isolated
# LEAP_BUILD_CACHE and HOME/.cache/leap directories (preventing cache.rs's PROJECT retention keep:2 and
# shared ~/.cache/leap/{startup,region-packs,learned,native/precompiled} from leaking across base/cand,
# and settling two-stage startup/learned caches before measured round 1).
for side in base cand; do
  for suite in comppoly mathlib; do
    run_one "$suite" "$side" cold
    run_one "$suite" "$side" warm
  done
done

for r in $(seq 1 "$rounds"); do
  if [ $((r % 2)) -eq 1 ]; then pair="base cand"; else pair="cand base"; fi
  for suite in comppoly mathlib; do
    for side in $pair; do
      run_one "$suite" "$side" "$r"
    done
  done
done

rm -rf "$work"

python3 - "$out" "$rounds" <<'PY'
import json, re, statistics, sys
out, rounds = sys.argv[1], int(sys.argv[2])
suites = ('comppoly', 'mathlib')

def read_round(suite, side, r):
    prefix = f'{out}/{suite}-{side}-{r}'
    vals = {}
    for line in open(f'{prefix}.perf'):
        p = line.strip().split(',')
        if len(p) >= 3:
            try:
                vals[p[2]] = float(p[0])
            except ValueError:
                pass
    iu = vals.get('instructions:u')
    cpu = vals.get('task-clock', 0.0) / 1000.0
    m = re.search(r'TIME\s+([0-9.]+)\s+(\d+)', open(f'{prefix}.time').read())
    wall = float(m.group(1)) if m else -1.0
    rss_kib = int(m.group(2)) if m else 0
    peak_txt = open(f'{prefix}.peak').read().strip()
    peak_parts = peak_txt.split() if peak_txt else []
    peak_cgroup = int(peak_parts[0]) if len(peak_parts) >= 1 else 0
    peak_memory = int(peak_parts[2]) if len(peak_parts) >= 3 else 0
    # BuildKernel::start spawns /proc/self/exe, whose /proc/<pid>/comm is "exe".
    kw_peak_pss = 0
    for line in open(f'{prefix}.memory-samples.jsonl'):
        line = line.strip()
        if not line:
            continue
        row = json.loads(line)
        for pr in row.get('processes', []):
            if pr.get('name') == 'exe':
                pss = pr.get('pss') or 0
                if pss > kw_peak_pss:
                    kw_peak_pss = pss
    log = open(f'{prefix}.log').read()
    dep_prep = [float(x) for x in re.findall(r'dependency snapshot prepared:\s+([0-9.]+)\s+G instructions', log)]
    dep_load = [float(x) for x in re.findall(r'dependencies loaded:\s+\d+\s+constants,\s+([0-9.]+)\s+G instructions', log)]
    dep_insns = (sum(dep_prep) + sum(dep_load)) * 1e9 if (dep_prep and dep_load) else None
    ok = (
        int(open(f'{prefix}.exit').read().strip()) == 0
        and 'file build: ' in log
        and 'build failed: ' not in log
    )
    status_lines = [l for l in open(f'{prefix}.status.jsonl').read().splitlines() if l.strip()]
    built = 0
    non_built = 0
    check_sum = 0.0
    check_missing = False
    for line in status_lines:
        row = json.loads(line)
        if row.get('status') == 'built':
            built += 1
        else:
            non_built += 1
        chk = (row.get('instructions') or {}).get('check')
        if chk is None:
            check_missing = True
        else:
            check_sum += float(chk)
    check_insns = None if (check_missing or not status_lines or check_sum <= 0) else check_sum
    return {
        'instructions:u': iu,
        'check_instructions': check_insns,
        'dep_instructions': dep_insns,
        'cpu': cpu,
        'wall': wall,
        'rss_kib': rss_kib,
        'peak_cgroup_bytes': peak_cgroup,
        'peak_memory_bytes': peak_memory,
        'kernel_worker_peak_pss_bytes': kw_peak_pss,
        'ok': ok,
        'modules': len(status_lines),
        'built_modules': built,
        'non_built_modules': non_built,
    }

suite_data = {}
failures = []
lines = [f"elab-ab base {open(f'{out}/base').read().strip()[:10]}  cand {open(f'{out}/cand').read().strip()[:10]}  {rounds} rounds"]

for suite in suites:
    sides = {}
    cold = {}
    for side in ('base', 'cand'):
        c = read_round(suite, side, 'cold')
        cold[side] = c
        if not c['ok'] or c['non_built_modules'] > 0 or c['modules'] == 0:
            failures.append(f'{suite}:{side} cold build failed (ok={c["ok"]}, built={c["built_modules"]}/{c["modules"]})')
        if c['peak_cgroup_bytes'] <= 0:
            failures.append(f'{suite}:{side} cold missing peak_cgroup_bytes')
        if c['kernel_worker_peak_pss_bytes'] <= 0:
            failures.append(f'{suite}:{side} cold missing kernel_worker_peak_pss_bytes')
        runs = [read_round(suite, side, r) for r in range(1, rounds + 1)]
        if not all(x['ok'] for x in runs):
            failures.append(f'{suite}:{side} failed a build round')
        if any(x['non_built_modules'] > 0 for x in runs):
            bad = [f"{x['built_modules']}/{x['modules']}" for x in runs]
            failures.append(f'{suite}:{side} non-built module rows ({", ".join(bad)})')
        if any(x['instructions:u'] is None or x['instructions:u'] <= 0 for x in runs):
            failures.append(f'{suite}:{side} missing instructions:u')
        if any(x['check_instructions'] is None or x['check_instructions'] <= 0 for x in runs):
            failures.append(f'{suite}:{side} missing check_instructions')
        if any(x['peak_cgroup_bytes'] <= 0 for x in runs):
            failures.append(f'{suite}:{side} missing peak_cgroup_bytes')
        if any(x['kernel_worker_peak_pss_bytes'] <= 0 for x in runs):
            failures.append(f'{suite}:{side} missing kernel_worker_peak_pss_bytes')
        mod_counts = {x['modules'] for x in runs}
        if len(mod_counts) != 1 or next(iter(mod_counts)) == 0:
            failures.append(f'{suite}:{side} inconsistent/empty module counts: {sorted(mod_counts)}')
        ius = [x['instructions:u'] for x in runs if x['instructions:u'] is not None and x['instructions:u'] > 0]
        spread = (max(ius) / min(ius) - 1.0) if len(ius) >= 2 else 0.0
        if spread > 0.05:
            per = ', '.join(f'{v/1e9:.2f}G' for v in ius)
            failures.append(f'{suite}:{side} inconsistent round instructions ({spread:+.2%}: {per})')
        chks = [x['check_instructions'] for x in runs if x['check_instructions'] is not None and x['check_instructions'] > 0]
        check_spread = (max(chks) / min(chks) - 1.0) if len(chks) >= 2 else 0.0
        if check_spread > 0.02:
            per = ', '.join(f'{v/1e9:.2f}G' for v in chks)
            failures.append(f'{suite}:{side} inconsistent round check instructions ({check_spread:+.2%}: {per})')
        sides[side] = {
            'runs': runs,
            'instructions:u': statistics.median(x['instructions:u'] or 0.0 for x in runs),
            'instructions_spread': spread,
            'check_instructions': statistics.median(x['check_instructions'] or 0.0 for x in runs),
            'check_spread': check_spread,
            'cpu': statistics.median(x['cpu'] for x in runs),
            'wall': statistics.median(x['wall'] for x in runs),
            'rss_kib': statistics.median(x['rss_kib'] for x in runs),
            'peak_cgroup_bytes': statistics.median(x['peak_cgroup_bytes'] for x in runs),
            'peak_memory_bytes': statistics.median(x['peak_memory_bytes'] for x in runs),
            'kernel_worker_peak_pss_bytes': statistics.median(x['kernel_worker_peak_pss_bytes'] for x in runs),
            'modules': runs[0]['modules'],
        }
    if sides['base']['modules'] != sides['cand']['modules']:
        failures.append(f"{suite} module count mismatch (base {sides['base']['modules']}, cand {sides['cand']['modules']})")
    delta = {}
    for k in ('instructions:u', 'check_instructions', 'cpu', 'wall', 'rss_kib', 'peak_cgroup_bytes', 'peak_memory_bytes', 'kernel_worker_peak_pss_bytes'):
        b, c = sides['base'][k], sides['cand'][k]
        delta[k] = (c / b - 1.0) if b > 0 else 0.0
    cold_delta = {}
    for k in ('instructions:u', 'check_instructions', 'dep_instructions', 'peak_cgroup_bytes', 'kernel_worker_peak_pss_bytes'):
        b, c = (cold['base'][k] or 0.0), (cold['cand'][k] or 0.0)
        cold_delta[k] = (c / b - 1.0) if b > 0 else 0.0
    if delta['check_instructions'] > 0.005:
        failures.append(f"{suite} check_instructions {delta['check_instructions']:+.2%}")
    if delta['instructions:u'] > 0.01:
        failures.append(f"{suite} instructions:u {delta['instructions:u']:+.2%}")
    if delta['peak_cgroup_bytes'] > 0.05:
        failures.append(f"{suite} peak_cgroup {delta['peak_cgroup_bytes']:+.2%}")
    if delta['kernel_worker_peak_pss_bytes'] > 0.05 and (
        sides['cand']['kernel_worker_peak_pss_bytes'] - sides['base']['kernel_worker_peak_pss_bytes']
    ) > 50 * 2**20:
        failures.append(f"{suite} kernel_worker_peak_pss {delta['kernel_worker_peak_pss_bytes']:+.2%}")
    if cold_delta['peak_cgroup_bytes'] > 0.05:
        failures.append(f"{suite} cold peak_cgroup {cold_delta['peak_cgroup_bytes']:+.2%}")
    if cold_delta['kernel_worker_peak_pss_bytes'] > 0.05 and (
        cold['cand']['kernel_worker_peak_pss_bytes'] - cold['base']['kernel_worker_peak_pss_bytes']
    ) > 50 * 2**20:
        failures.append(f"{suite} cold kernel_worker_peak_pss {cold_delta['kernel_worker_peak_pss_bytes']:+.2%}")
    suite_data[suite] = {'sides': sides, 'delta': delta, 'cold': cold, 'cold_delta': cold_delta}
    lines.append(f"[{suite}: {sides['cand']['modules']} modules]")
    for side in ('base', 'cand'):
        x = sides[side]
        lines.append(
            f"  {side}: instructions:u {x['instructions:u']/1e9:.2f} G  check {x['check_instructions']/1e9:.2f} G  cpu {x['cpu']:.1f} s  wall {x['wall']:.1f} s  "
            f"peakCgroup {x['peak_cgroup_bytes']/2**20:.0f} MiB  kernelWorkerPss {x['kernel_worker_peak_pss_bytes']/2**20:.0f} MiB  RSS {x['rss_kib']/1024:.0f} MiB"
        )
    lines.append(
        f"  delta: instructions:u {delta['instructions:u']:+.2%}  check {delta['check_instructions']:+.2%}  cpu {delta['cpu']:+.2%}  wall {delta['wall']:+.2%}  "
        f"peakCgroup {delta['peak_cgroup_bytes']:+.2%}  kernelWorkerPss {delta['kernel_worker_peak_pss_bytes']:+.2%}  rss_kib {delta['rss_kib']:+.2%}"
    )
    cb, cc = cold['base'], cold['cand']
    def fmt_dep(v):
        return f"{v/1e9:.2f} G" if v is not None else "n/a"
    dep_delta_str = (
        f", dep {cold_delta['dep_instructions']:+.2%}"
        if (cb['dep_instructions'] and cc['dep_instructions'])
        else ""
    )
    lines.append(
        f"  cold (1 sample): base {(cb['instructions:u'] or 0)/1e9:.2f} G (check {(cb['check_instructions'] or 0)/1e9:.2f} G, "
        f"dep {fmt_dep(cb['dep_instructions'])}, peakCgroup {cb['peak_cgroup_bytes']/2**20:.0f} MiB, kwPss {cb['kernel_worker_peak_pss_bytes']/2**20:.0f} MiB)  "
        f"cand {(cc['instructions:u'] or 0)/1e9:.2f} G (check {(cc['check_instructions'] or 0)/1e9:.2f} G, "
        f"dep {fmt_dep(cc['dep_instructions'])}, peakCgroup {cc['peak_cgroup_bytes']/2**20:.0f} MiB, kwPss {cc['kernel_worker_peak_pss_bytes']/2**20:.0f} MiB)  "
        f"delta {cold_delta['instructions:u']:+.2%} (check {cold_delta['check_instructions']:+.2%}{dep_delta_str}, "
        f"peakCgroup {cold_delta['peak_cgroup_bytes']:+.2%}, kwPss {cold_delta['kernel_worker_peak_pss_bytes']:+.2%})"
    )

summary = {
    'base': open(f'{out}/base').read().strip(),
    'cand': open(f'{out}/cand').read().strip(),
    'rounds': rounds,
    'suites': suite_data,
    'verdict': 'pass' if not failures else 'fail',
    'failures': failures,
}
json.dump(summary, open(f'{out}/summary.json', 'w'), indent=1)
lines.append(f"verdict: {summary['verdict']}" + (f" ({'; '.join(failures)})" if failures else ''))
txt = '\n'.join(lines) + '\n'
open(f'{out}/summary.txt', 'w').write(txt)
print(txt, end='')
sys.exit(0 if not failures else 1)
PY
