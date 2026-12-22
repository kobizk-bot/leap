# validate-builds.sh, sourced by validate-part.sh: how validation measures the projects' full builds and their
# performance builds (the files-P and perf-P parts). It is the measurement that validate.sh's performance-suite hash
# covers (with the memory sampler, the guard modules and the lane count): runs measured by another version of it do not
# compare, while changes to validate-part.sh's other parts leave the history of peak memory and span comparable.
# It reads validate-part.sh's tree, s, image, bin and out.

declare -A checkout=([comppoly]=$s/projects/CompPoly [compstark]=$s/projects/CompStark [aeneas]=$s/aeneas-lib/backends/lean
  [strata]=$s/projects/Strata [veil]=$s/projects/veil)
# file_build BIN P DIR [MODULE...]: BIN's file build of project P into DIR, its log in DIR.log, on CPUs 0-7 (the 8-core
# build the span models, whatever the VM's size). The build runs in a
# cgroup of its own (a scope of the user's systemd), from cold caches (dropped just before: the part is its VM's only
# job), and DIR/memory.json gets the peak of the anonymous memory charged to it, the build's processes together, as
# peakCgroup, and the peak of that anonymous memory plus the page cache the build read (every file page it fetched,
# readahead included, not the pages it wrote) as peakMemory, with its two parts then (peakMemoryAnon, peakMemoryFile),
# each with when the build reached it (peakCgroupMillis, peakMemoryMillis; bench/cgroup-anon-peak.py): unlike the
# build's own samples of its process tree, which charge each forked process the anonymous pages it shares with the
# zygote, these count each page once and miss no short peak of a child.
# The projects' dependency sets are built over our own Lean core: a file build runs on the complete artifact toolchain set
# of this checkout's LeapMeta (deps/leap/DIR, LEAP_TOOLCHAIN), which carries that core, with BIN's native library for it.
# The checkout is the source tree leap/lean-meta is in: the performance parts' tree holds only binaries and a link to it.
file_build() {
  local bin=$1 p=$2 d=$3 name src
  shift 3
  src=$(readlink -f "$tree/leap/lean-meta/../..")
  name=$(python3 -B "$src/bench/leapmeta-key.py" dir "$(git -C "$src" rev-parse HEAD)")
  [[ $name =~ ^[0-9a-f]{64}$ ]] && [ -s "$s/deps/leap/$name/format" ] ||
    { echo "build failed: no artifact toolchain set deps/leap/$name for this checkout" > "$d.log"; return 0; }
  # P's set over that toolchain set's Lean core (project-set.sh): a bisection's probe of an older commit runs on an
  # older core than the published sets'.
  local deps
  deps=$(SCRATCH=$s "$(dirname "${BASH_SOURCE[0]}")/project-set.sh" "$src" "$p" 2> "$d.log") ||
    { echo "build failed: no dependency set of $p over this checkout's Lean core" >> "$d.log"; return 0; }
  LEAP_TOOLCHAIN=$s/deps/leap/$name "$src/leap/native.sh" "$bin" > "$d.native.log" 2>&1 ||
    { { echo "build failed: the native library did not build from deps/leap/$name"; cat "$d.native.log"; } > "$d.log"; return 0; }
  # The modules Lake precompiles are compiled to native code in the build that first imports them, as stock's build
  # compiles their shared libraries; a library kept from an earlier build on this VM would spare the build that work.
  rm -rf "$HOME/.cache/leap/native/precompiled"
  # WARM=1: the page cache as the previous build left it; otherwise dropped, as stock's cold build starts.
  [ -n "${WARM:-}" ] || { sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null; } ||
    { echo "build failed: the page cache could not be dropped" > "$d.log"; return 0; }
  # The build's window alone ($d.window.json, bench/window.py: its wall time, counters, CPU time and disk reads): from
  # here, as stock-wall.py's starts after its cache drop. BENCH_WIDTH selects 8 (default, CPUs 0-7) or 16 (CPUs 0-15).
  local width=${BENCH_WIDTH:-8} cpus
  case $width in 8|16) ;; *) echo "build failed: unsupported BENCH_WIDTH=$width" > "$d.log"; return 1 ;; esac
  [ "$(nproc)" -ge "$width" ] || { echo "build failed: requested $width cores, VM has $(nproc)" > "$d.log"; return 1; }
  cpus="0-$((width - 1))"
  # Whether the build read a learned startup list or recorded one ($d.startup-list, bench/startup-lists.py): a
  # first-use build's startup faults in what a learned one reads at once.
  local lists=$HOME/.cache/leap/startup-files
  python3 -B "$(dirname "$0")/startup-lists.py" snapshot "$lists" > "$d.lists-before"
  PEAK=$d.peak SAMPLER=$(dirname "$0")/cgroup-anon-peak.py XDG_RUNTIME_DIR=/run/user/$(id -u) \
    BENCH_CPUS=$cpus LEAP_TOOLCHAIN=$s/deps/leap/$name LEAP_LEAN_PATH="$(cat "$s/verif-elab/$p-env/lean-path.txt"):$image" \
    python3 -B "$(dirname "$0")/window.py" --cpus "$cpus" "$d.window.json" taskset -c "$cpus" /usr/bin/systemd-run --user --scope --slice-inherit -q --collect -p MemoryAccounting=yes bash -c \
    'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
     "$@"; status=$?; kill $sampler; wait $sampler; exit $status' _ \
    "$bin" build "${checkout[$p]}" "$deps" "$s/verif-elab/$p-env/modules" "$s/verif-elab/$p-env/meta" "$s/parse/stock/$p/export.jsonl" \
    "$d" "$@" > "$d.log" 2>&1 || echo "build failed: $p" >> "$d.log"
  python3 -B "$(dirname "$0")/startup-lists.py" snapshot "$lists" > "$d.lists-after"
  python3 -B "$(dirname "$0")/startup-lists.py" use "$d.lists-before" "$d.lists-after" > "$d.startup-list"
  rm -f "$d.lists-before" "$d.lists-after"
  if [ -s "$d.peak" ] && [ -s "$d/memory.json" ]; then
    python3 -c 'import json, sys; p = sys.argv[1]; m = json.load(open(p)); m["peakCgroup"], m["peakCgroupMillis"], m["peakMemory"], m["peakMemoryMillis"], m["peakMemoryAnon"], m["peakMemoryFile"], m["peakCgroupPrivate"], m["peakCgroupShmem"], m["peakCgroupMapped"] = map(int, open(sys.argv[2]).read().split()); json.dump(m, open(p, "w"))' \
      "$d/memory.json" "$d.peak"
  fi
  rm -f "$d.peak"
}

# files_part P [MODULE...]: the files-P part.
files_part() {
  local p=$1
  shift
  mkdir -p "$out/files"
  # Strata's and Veil's stock builds, which their stock environment and stock-wall.py read, are this VM's own (unmeasured).
  case $p in strata|veil) bash "$(dirname "$0")/stock-deps.sh" "$p" > "$out/files/$p.stock-deps.log" 2>&1 ||
    { echo "build failed: stock's build of $p failed (files/$p.stock-deps.log)" > "$out/files/$p.log"; return 0; } ;; esac
  # The measured build's startup alone first makes the VM-local caches the build reads (the kernel base, the
  # dependency snapshot, the startup's indexes of the images): a VM without one would otherwise make it inside the
  # measurement, in memory (some 3 GB more peak anonymous memory on CompStark) and instructions.
  warm=$(mktemp -d)
  trap 'rm -rf "$warm"' EXIT
  file_build "$bin" "$p" "$warm/$p" --startup-only "$@"
  dest=$out/files/$p
  # The measured build from a dropped page cache (cold: wall.json's wall and window), then the same build again from
  # the page cache it left (warm: warm and warmWindow, its modules' statuses in warm-status.jsonl), each timed alone
  # (file_build's $d.window.json).
  file_build "$bin" "$p" "$dest" "$@"
  WARM=1 file_build "$bin" "$p" "$warm/$p-warm" "$@"
  if [ -d "$dest" ]; then
    local cold_lanes warm_lanes
    [ ! -s "$warm/$p-warm/status.jsonl" ] || cp "$warm/$p-warm/status.jsonl" "$dest/warm-status.jsonl"
    cold_lanes=$(find "$dest/lanes" -mindepth 1 -maxdepth 1 -type d -name '[0-9]*' 2>/dev/null | wc -l)
    [ "$cold_lanes" -gt 0 ] || [ ! -s "$dest/status.jsonl" ] || cold_lanes=1
    warm_lanes=$(find "$warm/$p-warm/lanes" -mindepth 1 -maxdepth 1 -type d -name '[0-9]*' 2>/dev/null | wc -l)
    [ "$warm_lanes" -gt 0 ] || [ ! -s "$warm/$p-warm/status.jsonl" ] || warm_lanes=1
    python3 - "$dest/wall.json" "$dest.window.json" "$warm/$p-warm.window.json" \
      "$cold_lanes" "$warm_lanes" "$("$(dirname "$0")/cpu-id.sh")" "${BENCH_WIDTH:-8}" "${LEAP_BUILD_LANES:-}" \
      "$(cat "$dest.startup-list")" "$(cat "$warm/$p-warm.startup-list" 2>/dev/null)" <<'PY'
import json, os, sys
path, cold, warm, lanes, warm_lanes, cpu, width, forced, startup_list, warm_startup_list = sys.argv[1:]
width = int(width)
cold = json.load(open(cold))
warm = json.load(open(warm)) if os.path.exists(warm) else None
json.dump({'wall': cold['wallSeconds'], 'warm': warm and warm['wallSeconds'], 'lanes': int(lanes),
           'warmLanes': int(warm_lanes) if warm else None, 'forcedLanes': bool(forced),
           'startupList': startup_list, 'warmStartupList': warm_startup_list if warm else None,
           'width': width, 'cpus': f'0-{width - 1}', 'cpu': cpu, 'window': cold, 'warmWindow': warm}, open(path, 'w'))
PY
  fi
  rm -f "$dest.window.json" "$dest.startup-list"
  [ "${STOCK_WALL:-}" != 1 ] || python3 -B "$(dirname "$0")/stock-wall.py" "$p" "$out/files/$p.stock-wall.json" > "$out/files/$p.stock-wall.log" 2>&1 || true
}

# perf_part P TARGET...: the perf-P part.
perf_part() {
  local p=$1
  shift
  [ "$#" -gt 0 ] || { echo "no performance targets for $p" >&2; exit 2; }
  mkdir -p "$out/performance/files"
  dest=$out/performance/files/$p
  warm=$(mktemp -d)
  trap 'rm -rf "$warm"' EXIT
  # A warm-up build of the same closure first makes the VM-local caches the measured build reads (the kernel base, the
  # dependency snapshot, the interpreter's prepared code).
  file_build "$bin" "$p" "$warm/$p" "$@"
  if ! grep -q '^file build: ' "$warm/$p.log" || grep -q '^build failed: ' "$warm/$p.log"; then
    cp "$warm/$p.log" "$dest.log"
    exit 1
  fi
  rm -rf "$warm/$p"
  file_build "$bin" "$p" "$dest" "$@"
  grep -q '^file build: ' "$dest.log"
  ! grep -q '^build failed: ' "$dest.log"
}
