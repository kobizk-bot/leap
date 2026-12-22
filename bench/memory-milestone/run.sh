#!/usr/bin/env bash
# bench/memory-milestone/run.sh leap|stock root|user|slice|cached OUT: the memory milestone's measurement (WORKER-RULES:
# peak memory below stock's), on a whole xlarge: a cold build of all of Mathlib at the shared Mathlib pin (ml-check's),
# from empty caches and a dropped page cache, on 8 cores, by leap (this checkout's measured build, REMOTE_BUILD=measure,
# in as many lanes as it picks itself, or BENCH_LANES=N forced as `-j N` for diagnostics, over the artifact toolchain set its LeapMeta reads, with the helper programs a release bundles) or by stock's `lake build`. Shape root builds Mathlib
# as the workspace (a fresh checkout of it with its packages); shape user builds it as a user does, as a dependency of a
# fresh project whose one module imports Mathlib (`lake new NAME math`, Mathlib required at the pin, its manifest as
# `lake update` writes it); shape slice builds as user does the closure of a few Mathlib modules instead (below); shape cached is user with each tool's own published cache, from an empty home: `lake exe cache get` then `lake build` against `leap cache get` then `leap build`, by the extracted release this is run in (its archives are a published release's, over the network). The packages come from the shared pinned checkouts, not the network. Sampled: the build cgroup's anonymous memory (bench/cgroup-anon-peak.py: its peak and that peak's parts),
# the process tree's total Pss (bench/memory-census/peak.py) and the wall time. With BENCH_TIMED=1, for a build whose time is what counts, Pss is not sampled: walking every
# mapped page of the tree twice a second takes about 2% of a build's CPU time, on its cores; and after the build of
# shape user (or slice) comes the wait after a small edit: a short theorem in the project's one module is replaced, three times, and the same
# command builds it again, as a user's does (stock's without `--old`), from the page cache as it is; and for shape user the same in the middle of a real
# project, CompPoly, a library of the project beside its own, built first. OUT/result.json: side, revision (leap's)
# or Lean version (stock's), Mathlib pin, exit, wallSeconds, peakCgroup, peakCgroupPrivate, peakCgroupShmem,
# peakCgroupMapped, peakPss (bytes; null with BENCH_TIMED), edits and projectEdits (the rebuilds' windows, with BENCH_TIMED), shape, the machine (CPU, core count, running kernel release), the VM's reclaim over the run (vmstat's pgsteal and
# workingset_refault_file, pages: load from outside the build shows there), and its speed: calibrationSeconds (a fixed
# single-core workload's seconds before the build and after it) and stealPercent (the CPU time the hypervisor gave
# other guests during the build).
set -euo pipefail
"$(dirname "$(readlink -f "$0")")/../vm-only.sh" memory-milestone/run.sh || exit 2
side=$1 shape=$2 out=$(realpath -m "$3")
case $shape in root|user|slice|cached) ;; *) echo "run.sh leap|stock root|user|slice|cached OUT" >&2; exit 2 ;; esac
width=${BENCH_WIDTH:-8}
case $width in 8|16) ;; *) echo "run.sh: unsupported BENCH_WIDTH=$width (expected 8 or 16)" >&2; exit 2 ;; esac
timed=${BENCH_TIMED:-}
case $timed in ''|1) ;; *) echo "run.sh: unsupported BENCH_TIMED=$timed" >&2; exit 2 ;; esac
lanes=${BENCH_LANES:-}
case $lanes in ''|[1-9]|[1-9][0-9]) ;; *) echo "run.sh: unsupported BENCH_LANES=$lanes" >&2; exit 2 ;; esac
[ "$(nproc)" -ge "$width" ] || { echo "run.sh: requested $width cores, VM has $(nproc)" >&2; exit 1; }
cpus="0-$((width - 1))"
# The measured build is the checkout it runs in (leap's: its binary, native library and toolchain set); the measurement
# (samplers, window, startup lists) is this script's own checkout's, so that one harness measures another revision's
# build alike (a matched reference on the same VM, bench/gate/shard-milestone.sh).
repo=$(pwd)
here=$(cd "$(dirname "$(readlink -f "$0")")/../.." && pwd)
shared=$HOME/code/leap-scratch
mathlib=$(git -C "$shared/ml-check" rev-parse HEAD)
rm -rf "$out"
mkdir -p "$out" "$HOME/scratch"
work=$(mktemp -d "$HOME/scratch/memory-milestone.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

# Mathlib's checkout at the pin: the workspace (root), or the project's package (user), whose other packages are Mathlib's
# own at their pinned revisions (fetched from the shared checkouts), with the native inputs the build cannot fetch.
export GIT_ALLOW_PROTOCOL=file
fetch() { # DIR SOURCE REV [URL]
  git init -q "$1"
  git -C "$1" fetch -q --depth=1 "$2" "$3"
  git -C "$1" checkout -q --detach FETCH_HEAD
  [ -z "${4:-}" ] || git -C "$1" remote add origin "$4"
}
mathlib_url=$(git -C "$shared/ml-check" remote get-url origin)
if [ "$shape" = root ]; then
  project=$work/Mathlib packages=$project/.lake/packages
  fetch "$project" "$shared/ml-check" "$mathlib" "$mathlib_url"
  manifest=$project/lake-manifest.json
else
  # A fresh `lake new u math` project (Lake 4.35's math template, word for word) with its require pinned to the
  # Mathlib pin and `import Mathlib` at the head of its one module; Mathlib's toolchain; and the manifest `lake update`
  # writes: Mathlib's entry (the scoped require's, its URL Reservoir's), then Mathlib's packages, inherited. No package
  # has build state, and each is a git checkout at its revision, as Lake's load checks.
  project=$work/u packages=$project/.lake/packages mathlib_url=https://github.com/leanprover-community/mathlib4
  mkdir -p "$project/U" "$packages"
  fetch "$packages/mathlib" "$shared/ml-check" "$mathlib" "$mathlib_url"
  cp "$packages/mathlib/lean-toolchain" "$project/"
  printf -- '-- This module serves as the root of the `U` library.\n-- Import modules here that should be built as part of the library.\nimport U.Basic\n' > "$project/U.lean"
  # Shape slice imports, instead of all of Mathlib, the base every Mathlib build starts with and a little mathematics
  # (bench/mathlib-slices.md's 550-module union): profile-guided optimisation's training workload (bench/pgo.sh).
  case $shape in
    user|cached) imports='import Mathlib' ;;
    slice) imports=$(printf 'import Mathlib.%s\n' Algebra.Group.Basic Order.Basic Data.Nat.Basic Data.List.Basic Data.Finset.Basic \
      Order.Filter.Basic Tactic.Ring Data.Rat.Defs GroupTheory.Perm.Basic) ;;
  esac
  printf '%s\n\ndef hello := "world"\n' "$imports" > "$project/U/Basic.lean"
  cat > "$project/lakefile.toml" <<EOF
name = "u"
version = "0.1.0"
keywords = ["math"]
defaultTargets = ["U"]

[leanOptions]
pp.unicode.fun = true # pretty-prints \`fun a ↦ b\`
relaxedAutoImplicit = false
weak.linter.mathlibStandardSet = true
maxSynthPendingDepth = 3

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "$mathlib"

[[lean_lib]]
name = "U"
EOF
  if [ -n "$timed" ] && [ "$shape" = user ]; then
    # CompPoly with the options of its own package: none.
    cp -r --no-preserve=mode "$shared/projects/CompPoly/CompPoly" "$shared/projects/CompPoly/CompPoly.lean" "$project/"
    cat >> "$project/lakefile.toml" <<'EOF'

[[lean_lib]]
name = "CompPoly"
leanOptions = { relaxedAutoImplicit = true, weak.linter.mathlibStandardSet = false, maxSynthPendingDepth = 1, pp.unicode.fun = false }
EOF
  fi
  python3 - "$project" "$mathlib" "$mathlib_url" <<'MANIFEST'
import json, sys
from pathlib import Path
project, rev, url = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
inner = json.loads((project / '.lake/packages/mathlib/lake-manifest.json').read_text())
entry = {'url': url, 'type': 'git', 'subDir': None, 'scope': 'leanprover-community', 'rev': rev, 'name': 'mathlib',
         'manifestFile': 'lake-manifest.json', 'inputRev': rev, 'inherited': False, 'configFile': 'lakefile.lean'}
packages = [entry] + [{**p, 'inherited': True} for p in inner['packages']]
(project / 'lake-manifest.json').write_text(json.dumps(
    {'version': inner['version'], 'packagesDir': '.lake/packages', 'packages': packages, 'name': 'u', 'lakeDir': '.lake'},
    indent=1) + '\n')
MANIFEST
  manifest=$packages/mathlib/lake-manifest.json
fi
python3 - "$manifest" "$packages" "$shared/projects/CompPoly/.lake/packages" <<'PACKAGES'
import json, subprocess, sys
from pathlib import Path
manifest, packages, pinned = map(Path, sys.argv[1:])
packages.mkdir(parents=True, exist_ok=True)
for package in json.loads(manifest.read_text())['packages']:
    if package['type'] == 'path':
        continue
    name = package['name'].strip('«»')
    checkout = packages / name
    subprocess.run(['git', 'init', '-q', checkout], check=True)
    subprocess.run(['git', '-C', checkout, 'fetch', '-q', '--depth=1', (pinned / name).resolve(), package['rev']], check=True)
    subprocess.run(['git', '-C', checkout, 'checkout', '-q', '--detach', 'FETCH_HEAD'], check=True)
    subprocess.run(['git', '-C', checkout, 'remote', 'add', 'origin', package['url']], check=True)
PACKAGES
while read -r ws package path; do
  case "$ws" in ""|"#"*) continue ;; esac
  [ -z "$ws" ] || continue
  mkdir -p "$(dirname "$packages/$package/$path")"
  cp -a "$shared/projects/CompPoly/.lake/packages/$package/$path" "$packages/$package/$path"
done < "$here/bench/file-build/mathlib-cold/native-inputs.txt"

# Shape cached's two phases: when the cache's download started, and when it had ended and the build started; a line each in
# the output too, by which bench/qualified/build.py tells what the build itself fetched or built.
phases="phase() { date +%s.%N >> '$work/phases'; echo 'run.sh: phase'; }; phase"
case $side-$shape in
  leap-cached)
    revision=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["revision"])' "$repo/metadata.json")
    mkdir -p "$work/home/.cache/leap/toolchains" "$work/tmp"
    ln -s "$repo/toolchain" "$work/home/.cache/leap/toolchains/leanprover--lean4---v$(sed 's/.*:v//' "$project/lean-toolchain")"
    build=(env -u LEAN_PATH -u LEAP_LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT -u LEAP_TOOLCHAIN -u LEAP_BUILD_CACHE
      -u LEAP_BUILD_LANES -u LAKE_OVERRIDE_LEAN -u LEAP_PROFILE_BUILD HOME="$work/home" XDG_CACHE_HOME="$work/home/.cache"
      LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= TMPDIR="$work/tmp" PATH=/usr/local/bin:/usr/bin:/bin
      bash -c "$phases"'; "$0" cache get && phase && exec "$0" build' "$repo/bin/leap")
    ;;
  stock-cached)
    revision=$(cat "$project/lean-toolchain")
    mkdir -p "$work/home/.cache" "$work/tmp"
    build=(env -u LEAN_PATH LEAN_NUM_THREADS="$width" LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true
      HOME="$work/home" XDG_CACHE_HOME="$work/home/.cache" ELAN_HOME="$HOME/.elan" TMPDIR="$work/tmp"
      PATH="$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" bash -c "$phases"'; "$0" exe cache get && phase && exec "$0" --old --no-cache build' "$HOME/.elan/bin/lake")
    ;;
  leap-*)
    revision=$(git -C "$repo" rev-parse HEAD)
    toolchain=leanprover--lean4---v$(sed 's/.*:v//' "$project/lean-toolchain")
    set_dir=$shared/deps/leap/$(python3 -B "$repo/bench/leapmeta-key.py" dir "$revision")
    mkdir -p "$work/bin" "$work/home/.cache/leap/toolchains" "$work/elan/toolchains/$toolchain" "$work/tmp"
    ln -s "$set_dir" "$work/home/.cache/leap/toolchains/$toolchain"
    cp "$repo/leap/target/measure/leap-elab" "$repo/leap/target/measure/leap-launch" "$work/bin/"
    ln -s leap-elab "$work/bin/leap"
    HOME="$work/home" LEAP_TOOLCHAIN="$set_dir" "$repo/leap/native.sh" "$work/bin/leap-elab" > "$out/native.log" 2>&1
    # The helper programs a release bundles beside its binary (release/build.sh's `bundle-programs`), built with a home of
    # their own, so that the build reads them as a user's first build does and its cache starts empty.
    mkdir -p "$work/bundle-home"
    HOME="$work/bundle-home" LEAP_TOOLCHAIN="$set_dir" "$work/bin/leap-elab" bundle-programs "$work/programs" > "$out/bundle.log" 2>&1
    build=(env -u LEAN_PATH -u LEAP_LEAN_PATH -u LEAN_SRC_PATH -u LEAN_SYSROOT -u LEAP_TOOLCHAIN -u LEAP_BUILD_CACHE
      -u LEAP_BUILD_LANES -u LAKE_OVERRIDE_LEAN -u LEAP_PROFILE_BUILD HOME="$work/home" RUSTUP_HOME="$HOME/.rustup" CARGO_HOME="$HOME/.cargo" ELAN_HOME="$work/elan"
      ELAN= LAKE_NO_CACHE=1 LAKE_ARTIFACT_CACHE=false LAKE_CACHE_DIR= TMPDIR="$work/tmp"
      PATH="$HOME/.cargo/bin:/usr/local/bin:/usr/bin:/bin" "$work/bin/leap" build --no-cache)
    [ -z "$lanes" ] || build+=(-j "$lanes")
    rebuild=("${build[@]}")
    ;;
  stock-*)
    revision=$(cat "$project/lean-toolchain")
    build=(env -u LEAN_PATH LEAN_NUM_THREADS="$width" LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true
      PATH="$HOME/.elan/bin:/usr/local/bin:/usr/bin:/bin" "$HOME/.elan/bin/lake" --old --no-cache build)
    rebuild=("${build[@]:0:${#build[@]}-3}" --no-cache build)
    ;;
  *) echo "run.sh leap|stock root|user|slice|cached OUT" >&2; exit 2 ;;
esac

counters() { grep -E '^(pgsteal_kswapd|pgsteal_direct|workingset_refault_file) ' /proc/vmstat; }
# The VM's speed around the build (bench/gate/verdict.py scales the wall time by it): calibrate, the seconds a fixed
# single-core workload takes on core 0 (the best of three), before the build and after it; steal, the build's CPU time
# the hypervisor gave other guests (/proc/stat's steal, over all cores: steal, then all ticks).
calibrate() {
  taskset -c 0 python3 -c '
import time
best = None
for _ in range(3):
    t, x = time.perf_counter(), 0
    for i in range(20_000_000):
        x += i * i % 7
    best = min(best or 1e9, time.perf_counter() - t)
print(f"{best:.4f}")'
}
steal() { awk '$1 == "cpu" {print $9, $2 + $3 + $4 + $5 + $6 + $7 + $8 + $9}' /proc/stat; }
calibrated=$(calibrate)
counters > "$work/before"
steal > "$work/steal-before"
sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null
status=0
# Leap's learned startup lists live in the run's own home, so its build is always their first use (startupList).
python3 -B "$here/bench/startup-lists.py" snapshot "$work/home/.cache/leap/startup-files" > "$work/lists-before"
# The build's window (bench/window.py: wall time, counters over the build's processes, CPU time, disk reads).
TIMED=$timed XDG_RUNTIME_DIR=/run/user/$(id -u) PEAK=$out/peak PSS=$out/pss.json SAMPLER=$here/bench/cgroup-anon-peak.py \
  PEAKPY=$here/bench/memory-census/peak.py LOG=$out/build.out DIR=$project BUILD_CPUS=$cpus BENCH_CPUS=$cpus \
  python3 -B "$here/bench/window.py" --cpus "$cpus" "$out/window.json" /usr/bin/systemd-run --user --scope --slice-inherit -q --collect -p MemoryAccounting=yes bash -c '
    python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
    (cd "$DIR" && exec taskset -c "$BUILD_CPUS" "$@") > "$LOG" 2>&1 & build=$!
    (if [ -n "$TIMED" ]; then exec echo "{\"peakPss\": null}"; elif sudo -n true 2>/dev/null; then exec sudo -n python3 -B "$PEAKPY" "$build"; else exec python3 -B "$PEAKPY" "$build"; fi) > "$PSS" & pss=$!
    wait "$build"; status=$?
    kill "$sampler"; wait "$sampler" "$pss" || true
    exit "$status"' _ "${build[@]}" || status=$?
wall=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["wallSeconds"])' "$out/window.json")
python3 -B "$here/bench/startup-lists.py" snapshot "$work/home/.cache/leap/startup-files" > "$work/lists-after"
startup_list=$(python3 -B "$here/bench/startup-lists.py" use "$work/lists-before" "$work/lists-after")
counters > "$work/after"
steal > "$work/steal-after"
calibrated="$calibrated $(calibrate)"
# Leap's lanes: the most lane directories (lanes/N) any of its builds (the dependencies', the project's) made.
effective_lanes=$width
if [ "$side" = leap ]; then
  effective_lanes=$(for d in "$project"/.lake/leap/*/lanes; do find "$d" -mindepth 1 -maxdepth 1 -type d -name '[0-9]*' | wc -l; done 2>/dev/null | sort -n | tail -1)
fi
# rebuilds NAME FILE TARGET: what standard input holds, its N the number of the edit, at the end of the project's FILE, three
# times, and TARGET built again each time: OUT/NAME-I.json its window, with its exit, and OUT/NAME-I.out its output, whose
# messages show whether this very edit was built (bench/qualified/build.py).
rebuilds() {
  local i text
  text=$(cat)
  cp "$project/$2" "$work/edited"
  for i in 1 2 3; do
    { cat "$work/edited"; printf '\n%s\n' "${text//N/$i}"; } > "$project/$2"
    (cd "$project" && python3 -B "$here/bench/window.py" --cpus "$cpus" "$out/$1-$i.json" taskset -c "$cpus" "${rebuild[@]}" "$3") > "$out/$1-$i.out" 2>&1 || true
  done
}
if [ -n "$timed" ] && [ "$status" = 0 ]; then case $shape in user|slice)
  rebuilds edit U/Basic.lean U <<'LEAN'
theorem editN (a b : ℕ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring

#print axioms editN
LEAN
esac; fi
if [ -n "$timed" ] && [ "$status" = 0 ] && [ "$shape" = user ] &&
   (cd "$project" && taskset -c "$cpus" "${rebuild[@]}" CompPoly) > "$out/project.out" 2>&1; then
  # A tenth of CompPoly's modules import this one.
  rebuilds project-edit CompPoly/Univariate/EuclideanAlgorithm.lean CompPoly <<'LEAN'
theorem editN (a b : ℕ) : a + b = b + a := by omega

#check editN
LEAN
fi
python3 - "$out" "$side" "$shape" "$revision" "$mathlib" "$status" "$wall" "$work/before" "$work/after" "$calibrated" \
  "$work/steal-before" "$work/steal-after" "$("$here/bench/cpu-id.sh")" "$width" "$cpus" "$lanes" "$effective_lanes" "$startup_list" "$work/phases" <<'RESULT'
import json, os, sys
from pathlib import Path
out, side, shape, revision, mathlib, status, wall, before, after, calibrated, steal_before, steal_after, cpu, width, cpus, lanes, effective_lanes, startup_list, phases = sys.argv[1:]
(s0, t0), (s1, t1) = (map(int, Path(p).read_text().split()) for p in (steal_before, steal_after))
out = Path(out)
peak = [int(x) for x in (out / 'peak').read_text().split()]
read = lambda p: {k: int(v) for k, v in (l.split() for l in Path(p).read_text().splitlines())}
a, b = read(before), read(after)
marks = [float(x) for x in Path(phases).read_text().split()] if shape == 'cached' else []
(out / 'result.json').write_text(json.dumps({
    'side': side, 'shape': shape, 'width': int(width), 'cpus': cpus,
    'forcedLanes': int(lanes) if lanes else None, 'effectiveLanes': int(effective_lanes or 0), 'startupList': startup_list,
    'revision': revision, 'mathlib': mathlib, 'exit': int(status), 'wallSeconds': float(wall), 'window': json.loads((out / 'window.json').read_text()),
    # Shape cached: the seconds of the cache's download; the rest of wallSeconds is the build.
    'downloadSeconds': marks[1] - marks[0] if len(marks) == 2 else None,
    'peakCgroup': peak[0], 'peakCgroupPrivate': peak[6], 'peakCgroupShmem': peak[7], 'peakCgroupMapped': peak[8],
    'peakPss': json.loads((out / 'pss.json').read_text())['peakPss'],
    'machine': {
        'cpu': cpu,
        'cores': len([l for l in Path('/proc/cpuinfo').read_text().splitlines() if l.startswith('processor')]),
        'kernel': os.uname().release,
    },
    **{k: [json.loads(p.read_text()) for p in sorted(out.glob(f'{f}-?.json'))] for k, f in (('edits', 'edit'), ('projectEdits', 'project-edit'))},
    'reclaimPages': {k: b[k] - a[k] for k in a},
    'calibrationSeconds': [float(c) for c in calibrated.split()],
    'stealPercent': round(100 * (s1 - s0) / max(1, t1 - t0), 2),
    # The build's lines of leap cache activity (anything it took from the leap cache rather than built): none in a
    # measurement.
    'cacheDownloads': sum('from the leap cache' in l for l in (out / 'build.out').read_text(errors='replace').splitlines()),
}, indent=1) + '\n')
print((out / 'result.json').read_text())
RESULT
exit "$status"
