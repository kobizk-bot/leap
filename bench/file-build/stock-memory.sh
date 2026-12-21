#!/usr/bin/env bash
# stock-memory.sh PROJECT NAME OUT: stock's peak memory on a cold build of PROJECT against warm dependencies, as users run
# `lake build`, at the parallelism of leap's file builds, into OUT/NAME/memory.json. The build runs on CPUs 0-7 (as
# validate-part.sh's file_build runs leap's 8 lanes) with Lean's thread count at 8 (LEAN_NUM_THREADS: lake's parallel
# jobs and each lean's threads, Lean's default on an 8-core machine, which a larger VM would otherwise raise to its own
# core count). It is measured as leap's file builds are (under leap-elab measure-memory, its samples in
# memory-samples.jsonl): in a cgroup of its own and from cold caches (dropped before each round: the build is its VM's
# only job), the peak of its anonymous memory (peakCgroup) and of that plus the page cache it read
# (bench/cgroup-anon-peak.py: peakMemory, with its two parts). Stock's parallel peak varies with the jobs' schedule, so
# the build runs ROUNDS times (2), each from a fresh copy of the project: memory.json and memory-samples.jsonl are the
# round with the lower peakCgroup, and memory.json's `rounds` has every round's peaks. A stored memory.json of this
# measurement (its `jobs` and `rounds`, by the same sampler: `sampler`, the sampler script's SHA-256) is kept.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
"$here/../vm-only.sh" stock-memory.sh || exit 2
project=$(cd "$1" && pwd)
rounds=2 jobs=8
sampler=$(sha256sum "$here/../cgroup-anon-peak.py" | cut -d' ' -f1)
mkdir -p "$3/$2"
out=$(cd "$3/$2" && pwd)
if [ -s "$out/memory.json" ] && [ -s "$out/memory-samples.jsonl" ] &&
  jq -e --argjson j "$jobs" --argjson r "$rounds" --arg s "$sampler" \
    '.exitCode == 0 and .peakCgroup > 0 and .peakMemory > 0 and .jobs == $j and (.rounds | length) >= $r and .sampler == $s' "$out/memory.json" > /dev/null 2>&1
then
  exit 0
fi
tmp=$(mktemp -d "$out/.memory-build.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
export LEAN_NUM_THREADS=$jobs LAKE_ARTIFACT_CACHE=false LAKE_RESTORE_ARTIFACTS=false LAKE_NO_CACHE=true
unset LEAN_PATH
for i in $(seq "$rounds"); do
  build=$tmp/build-$i round=$tmp/round-$i
  mkdir -p "$round"
  rsync -a --exclude=/.git --exclude=/.lake "$project/" "$build/"
  mkdir "$build/.lake"
  ln -s "$project/.lake/packages" "$build/.lake/packages"
  sync && echo 3 | sudo -n tee /proc/sys/vm/drop_caches > /dev/null
  (cd "$build" && XDG_RUNTIME_DIR=/run/user/$(id -u) PEAK=$round/.peak SAMPLER=$here/../cgroup-anon-peak.py \
    taskset -c 0-7 /usr/bin/systemd-run --user --slice-inherit --scope -q --collect -p MemoryAccounting=yes bash -c \
    'python3 -B "$SAMPLER" "/sys/fs/cgroup$(cut -d: -f3- /proc/self/cgroup)/memory.stat" "$PEAK" & sampler=$!
     "$@"; status=$?; kill $sampler; wait $sampler; exit $status' _ \
    "$here/../../leap/target/release/leap-elab" measure-memory "$round" "$HOME/.elan/bin/lake" --old --no-cache build) > "$round/memory.log" 2>&1
  read -r cgroup cgroup_millis memory memory_millis memory_anon memory_file private shmem mapped < "$round/.peak"
  jq --argjson c "$cgroup" --argjson cm "$cgroup_millis" --argjson m "$memory" --argjson mm "$memory_millis" \
    --argjson ma "$memory_anon" --argjson mf "$memory_file" --argjson cp "$private" --argjson cs "$shmem" --argjson cmf "$mapped" \
    '. + {peakCgroup: $c, peakCgroupMillis: $cm, peakMemory: $m, peakMemoryMillis: $mm, peakMemoryAnon: $ma, peakMemoryFile: $mf,
          peakCgroupPrivate: $cp, peakCgroupShmem: $cs, peakCgroupMapped: $cmf}' \
    "$round/memory.json" > "$round/measured.json"
  rm -rf "$build"
done
chosen=$(for i in $(seq "$rounds"); do echo "$(jq .peakCgroup "$tmp/round-$i/measured.json") $i"; done | sort -n | head -1 | cut -d' ' -f2)
jq -s --argjson j "$jobs" --argjson k "$((chosen - 1))" --arg s "$sampler" \
  '.[$k] + {jobs: $j, sampler: $s, rounds: [.[] | {exitCode, peakCgroup, peakMemory, peakMemoryAnon, peakMemoryFile, peakMemoryMillis}]}' \
  $(for i in $(seq "$rounds"); do echo "$tmp/round-$i/measured.json"; done) > "$tmp/memory.json"
mv "$tmp/round-$chosen/memory-samples.jsonl" "$out/memory-samples.jsonl"
mv "$tmp/round-$chosen/memory.log" "$out/memory.log"
mv "$tmp/memory.json" "$out/memory.json"
