#!/usr/bin/env bash
# probe.sh SHA OUT PART[:MODULE,...]...: a focused run of commit SHA on an ephemeral VM of the bisection's,
# for validate-bisect.py: SHA's elaborator (the measure profile's build, fat LTO, for the one target, -Ctarget-cpu=x86-64-v3, as
# validation builds it: no profile-guided passes) and meta-layer image, then each
# validate-part.sh PART (a file build restricted to the MODULEs given, the fixture suite to the tests given). OUT gets the parts' results in validate.sh's
# layout (passes.py reads them) and build.log, and OUT/lost-parts.txt the parts whose run lost its connection or timed
# out (their items are unknown, not failing); exits 3 when SHA does not build, 4 when the pinned generation of the
# shared data has another export format than SHA's exporter writes (lib.sh's shared_format_check; nothing runs). A part
# that stops on the shared snapshots' other data types (info.rs's schema assertion) observed nothing, and is listed in
# lost-parts.txt.
set -euo pipefail
source "$(dirname "$(readlink -f "$0")")/lib.sh"
repo=$(cd "$REMOTE_DIR/../.." && pwd)
sha=$(git -C "$repo" rev-parse --verify "$1^{commit}")
mkdir -p "$2"
out=$(cd "$2" && pwd)
shift 2
performance_base=
measurements=
result_dir() {
  case $1 in
    perf-*) echo "performance/files/${1#perf-}" ;;
    full-memory-*) echo "files/${1#full-memory-}" ;;
  esac
}
if [ "${1:-}" = --performance-base ]; then
  performance_base=$(git -C "$repo" rev-parse --verify "$2^{commit}")
  measurements=$3
  for part in ${measurements//,/ }; do
    case $part in perf-comppoly|perf-compstark|perf-aeneas|full-memory-aeneas|full-memory-comppoly|full-memory-compstark|full-memory-strata|full-memory-veil) ;;
      *) echo "probe.sh: no such measurement: $part" >&2; exit 2 ;;
    esac
  done
  rm -rf "$out/reference" "$out/performance"
  shift 3
fi
shared_pin
trap shared_unpin EXIT
shared_format_check "$sha" 2> "$out/vm.log" || exit 4
if [ -n "$performance_base" ] && ! shared_format_check "$performance_base" 2>> "$out/vm.log"; then
  performance_base=
fi
# A bisection's probes run several at once, each position in a round (PROBE_SLOT) on an ephemeral xlarge VM of its own
# (its id in PROBE_VMS/SLOT), so that no pool VM is held from the workers: made from the saved snapshot by the slot's
# first probe and seeded with the pinned generation, it keeps the probes' builds, caches and kernel bases warm from
# round to round, and the bisection deletes it when it ends (lane.sh). Its six hours of life are the bisection's.
vmfile=${PROBE_VMS:?}/${PROBE_SLOT:?}
id=$(cat "$vmfile" 2> /dev/null || true)
if [ -z "$id" ] || ! vm_state "$id" > /dev/null 2>&1; then
  made=$SECONDS
  # Named for its bisection (validate-bisect.py, this script's parent): a VM whose bisection is gone is reaped
  # (lib.sh's stateless_reap).
  id=$(vm_new xlarge "leap-probe-$(basename "$(dirname "$(dirname "$out")")")-$PROBE_SLOT-$PPID" 21600 2>> "$out/vm.log") || exit 1
  sync_shared "$id" "$SHARED_PINNED" >> "$out/vm.log" 2>&1 || { bo delete "$id" --yes > /dev/null || true; exit 1; }
  echo "$id" > "$vmfile"
  say "waited $((SECONDS - made)) s for a probe VM" 2>> "$out/vm.log"
fi
exec {LEASE_FD}>> "$R/lock/$id"
flock "$LEASE_FD"
LEASE_SLOT=0
vm_up "$id" worker-xl >> "$out/vm.log" 2>&1 || exit 1
tree=/home/agent/validate/probe vout=/home/agent/validate/probe-out
partsh=/home/agent/validate/validate-part.sh
vm_tree "$id" "$repo" "$sha" "$tree" /home/agent/.cache/cargo-target/probe
sync_shared "$id" "$SHARED_PINNED" >> "$out/vm.log" 2>&1
native_objects_get "$id" >> "$out/vm.log" 2>&1
vm_ssh "$id" "touch /home/agent/validate/.native-marker-probe"
echo "shared data generation $SHARED_PINNED" >> "$out/vm.log"
# The part script with the files it runs beside it, as validation's (validate.sh): the memory sampler, the stock wall.
vm_rsync "$id" "$repo/bench/validate-part.sh" "$repo/bench/validate-builds.sh" "$repo/bench/vm-only.sh" "$repo/bench/project-set.sh" "$repo/bench/leap-toolchain.sh" "$repo/bench/cgroup-anon-peak.py" "$repo/bench/stock-wall.py" "$repo/bench/window.py" "$repo/bench/startup-lists.py" "$repo/bench/cpu-id.sh" "$repo/bench/stock-deps.sh" "$id:/home/agent/validate/"
vm_ssh "$id" "rm -rf $vout && mkdir -p $vout"
# run_on SECONDS ARG...: the script on stdin with ARGs on the VM, given at most SECONDS.
run_on() {
  local t=$1
  shift
  vm_ssh_for "$t" "$id" bash -s -- "$@"
}
# build TREE: the measured build (bench/measure-build.sh, this checkout's, whatever the probed commit's), where
# validate-part.sh runs the elaborator (target/release), as validation's part VMs have it. A probe whose build failed
# is a commit the bisection cannot judge.
build() {
  run_on 2400 "$1" "$1/leap/target" < "$repo/bench/measure-build.sh" &&
    run_on 60 "$1" <<'EOF'
cd "$1/leap" && mkdir -p target/release && cp -a target/measure/leap-elab target/measure/native target/release/ &&
  { [ ! -e target/measure/leap-launch ] || cp -a target/measure/leap-launch target/release/; }
EOF
}
build "$tree" > "$out/build.log" 2>&1 || exit 3

# Measure the reference's requested guard closures and full projects on this VM, once per VM, generation and CPU
# model (cache): a probe of the reference itself leaves its measurements there.
reference=/home/agent/validate/probe-reference
base_tree=/home/agent/validate/probe-base
if [ -n "$performance_base" ]; then
  key=$(cat "$repo/bench/file-build/guards.txt" "$repo/bench/validate-part.sh" "$repo/bench/validate-builds.sh" "$REMOTE_DIR/probe.sh" | sha256sum | cut -d' ' -f1)
  cpu=$(vm_ssh "$id" /home/agent/validate/cpu-id.sh | sha256sum | cut -d' ' -f1)
  cache=$reference/$performance_base-$SHARED_PINNED-$cpu-$key
fi
if [ -n "$performance_base" ] && [ "$performance_base" != "$sha" ]; then
  need=false
  for part in ${measurements//,/ }; do
    if ! vm_ssh "$id" "test -s $cache/$(result_dir "$part")/status.jsonl"; then need=true; fi
  done
  ready=true
  if "$need"; then
    if ! vm_tree "$id" "$repo" "$performance_base" "$base_tree" /home/agent/code/leap-scratch/probe-base-target ||
       ! build "$base_tree" > "$out/reference-build.log" 2>&1; then
      ready=false
    fi
  fi
  for part in ${measurements//,/ }; do
    dest=$(result_dir "$part")
    if ! "$ready" && ! vm_ssh "$id" "test -s $cache/$dest/status.jsonl"; then continue; fi
    targets=,
    if [[ $part = perf-* ]]; then
      targets=$(awk -v p="${part#perf-}" '$1 == p {print $2}' "$repo/bench/file-build/guards.txt" | paste -sd , -)
    fi
    run_on 2700 "$base_tree" "$cache" "$vout" "$partsh" "$part" "$dest" "$targets" "$(part_lanes "$part")" <<'EOF' > "$out/reference-$part.log" 2>&1 || true
set -euo pipefail
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
tree=$1 cache=$2 out=$3 partsh=$4 part=$5 dest=$6 targets=$7
export LEAP_BUILD_LANES=$8
if [ ! -s "$cache/$dest/status.jsonl" ]; then
  tmp=$(mktemp -d /tmp/probe-reference.XXXXXXXX)
  trap 'rm -r "$tmp"' EXIT
  "$partsh" "$tree" "$tmp" "$part" ${targets//,/ }
  mkdir -p "$cache/$dest"
  cp "$tmp/$dest/"{memory.json,memory-samples.jsonl,trace.jsonl} "$cache/$dest/"
  cp "$tmp/$dest/status.jsonl" "$cache/$dest/status.tmp"
  mv "$cache/$dest/status.tmp" "$cache/$dest/status.jsonl"
fi
mkdir -p "$out/reference/$dest"
cp "$cache/$dest/"{status.jsonl,memory.json,memory-samples.jsonl,trace.jsonl} "$out/reference/$dest/"
EOF
  done
fi
rm -f "$out/lost-parts.txt"
for spec in "$@"; do
  part=${spec%%:*}
  case $part in
    full-memory-*) rm -rf "$out/files/${part#full-memory-}" ;;
  esac
  modules=
  [ "$part" = "$spec" ] || modules=${spec#*:}
  if [[ $part = perf-* ]]; then
    modules=$(awk -v p="${part#perf-}" '$1 == p {print $2}' "$repo/bench/file-build/guards.txt" | paste -sd , -)
  fi
  # ssh joins the remote command's words with spaces, so the modules travel comma-separated.
  rc=0
  run_on 2700 "$tree" "$vout" "$part" "${modules:-,}" "$partsh" "$(part_lanes "$part")" <<'EOF' > "$out/part-$part.log" 2>&1 || rc=$?
set -uo pipefail
[ ! -e /home/agent/.remote-env ] || . /home/agent/.remote-env
tree=$1 out=$2 part=$3 modules=$4 partsh=$5
# The part's lanes, as validation runs it (lib.sh's part_lanes).
export LEAP_BUILD_LANES=$6
if ! "$partsh" "$tree" "$out" "$part" ${modules//,/ }; then
  case $part in
    perf-*) rm -rf "$out/performance/files/${part#perf-}" ;;
    full-memory-*) rm -rf "$out/files/${part#full-memory-}" ;;
  esac
fi
! grep -rqs 'written by an elaborator with other data types' "$out/$part.log" "$out/$part" || exit 125
EOF
  case $rc in 124 | 125 | 255) echo "$part" >> "$out/lost-parts.txt" ;; esac
done
if [ -n "$performance_base" ] && [ "$performance_base" = "$sha" ]; then
  for part in ${measurements//,/ }; do
    dest=$(result_dir "$part")
    vm_ssh "$id" "mkdir -p $vout/reference/$dest; cp $vout/$dest/{status.jsonl,memory.json,memory-samples.jsonl,trace.jsonl} $vout/reference/$dest/ &&
      { [ -s $cache/$dest/status.jsonl ] || { mkdir -p $cache/$dest && cp $vout/$dest/{memory.json,memory-samples.jsonl,trace.jsonl} $cache/$dest/ &&
        cp $vout/$dest/status.jsonl $cache/$dest/status.tmp && mv $cache/$dest/status.tmp $cache/$dest/status.jsonl; }; }" || true
  done
fi
native_objects_put "$id" /home/agent/validate/.native-marker-probe
vm_rsync "$id" -am --include='*/' --include='*.log' \
  --include='/performance/files/*/status.jsonl' --include='/performance/files/*/memory*.json*' --include='/performance/files/*/trace.jsonl' \
  --include='/reference/performance/files/*/status.jsonl' --include='/reference/performance/files/*/memory*.json*' --include='/reference/performance/files/*/trace.jsonl' \
  --include='/reference/files/*/status.jsonl' --include='/reference/files/*/memory*.json*' --include='/reference/files/*/trace.jsonl' --include='/files/*/status.jsonl' --include='/files/*/memory.json' --include='/files/*/memory-samples.jsonl' --include='/files/*/trace.jsonl' --include='/rc-check/*/status.jsonl' --include='/rc-check/*/memory*.json*' --include='/rc-check/*.report' --include='/rc-check-interp/*/status.jsonl' --include='/rc-check-interp/*/memory*.json*' --include='/rc-check-interp/*.report' --include='/heap-check/*/status.jsonl' --include='/heap-check/*/memory*.json*' --include='/heap-check/*.report' --include='/interp/*.report' --include='/leap-build/log' --include='/leap-build/*.report' --include='/leap-build/regressions.tsv' --include='/fixtures/results.jsonl' --include='/fixtures/tests.txt' --include='/fixtures/*.report' --include='/selfhost/report' --include='/selfhost/tests/ours-0.jsonl' --include='/selfhost/core/summary.json' --include='/selfhost/core/build/status.jsonl' --exclude='*' "$id:$vout/" "$out/"
