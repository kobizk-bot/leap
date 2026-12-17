#!/usr/bin/env bash
# bench-internal/gate/stateless-run.sh: run one CI or nightly shard on a fresh ephemeral xlarge Boat VM created from the small
# base snapshot `leap-ci-base` (--no-snapshots), overlapping data pull with incremental Rust/Lean build, copying back
# the shard's outputs under OUT, feeding back any newly compiled native .o objects, and deleting the VM immediately.
#
# Usage:
#   stateless-run.sh --name NAME --profile PROFILE --sha SHA --out OUT \
#     [--gen GEN] [--build release|measure] [--overlay DIR] [--meta FILE] [--env K=V]... -- CMD...
#
# PROFILE is one of:
#   core-tests          pre-packed gen-GEN-KEY/core-tests.tar.zst (CI & nightly core + Lean tests)
#   projects            pre-packed gen-GEN-KEY/projects.tar.zst (CI CompPoly/CompStark/Aeneas guards)
#   cli                 deps/leap for the CLI smoke test and paired performance comparison
#   checks              deps/leap + fixture-stock + ml-check (+ lake exe cache get) for shard-checks.sh
#   mathlib[:WORKSPACE] on-the-fly stream for shard-mathlib.sh (cold Mathlib/project build + stock compare)
#   milestone[:REF]     deps/leap + ml-check + CompPoly packages (no .lake/build) for memory-milestone/run.sh; with REF,
#                       the matched reference revision bench/gate/shard-milestone.sh measures beside SHA: a checkout of
#                       it alone at /home/agent/milestone-reference, and its toolchain set when it has one
#   snap-rebuild        verif-elab/comppoly-env/{modules,meta} only, for snap-rebuild.sh (`leap-elab build-env`)
{
set -euo pipefail

HERE=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
REPO=${STATELESS_REPO:-$HOME/code/leap}
source "$HERE/../remote/lib.sh"
STATE=$R/stateless
NATIVE_OBJECTS=$HOME/.cache/leap/native/objects
SNAP=leap-ci-base
mkdir -p "$STATE/leap-stock" "$NATIVE_OBJECTS"

name= profile= sha= out= gen= build_mode=release overlay= meta=
extra_envs=()
while [ $# -gt 0 ]; do
  case $1 in
    --name) name=$2; shift 2 ;;
    --profile) profile=$2; shift 2 ;;
    --sha) sha=$2; shift 2 ;;
    --out) out=$2; shift 2 ;;
    --gen) gen=$2; shift 2 ;;
    --build) build_mode=$2; shift 2 ;;
    --overlay) overlay=$2; shift 2 ;;
    --meta) meta=$2; shift 2 ;;
    --env) extra_envs+=("$2"); shift 2 ;;
    --) shift; break ;;
    *) echo "stateless-run.sh: unknown option $1" >&2; exit 2 ;;
  esac
done
[ -n "$name" ] && [ -n "$profile" ] && [ -n "$sha" ] && [ -n "$out" ] && [ $# -gt 0 ] || {
  echo "stateless-run.sh: --name, --profile, --sha, --out and -- CMD... are required" >&2
  exit 2
}
cmd=("$@")

# The shared-data series SHA reads (its Lean version), whose generation GEN (default: its current one) the shard gets.
shared_series "$REPO" "$sha"
sha=$SHARED_REV
GEN_STATE=$SR/stateless
[ -n "$gen" ] || gen=$(shared_generation)
src=$GENERATIONS/$gen
[ -d "$src" ] || { echo "stateless-run.sh: generation $gen not found ($src)" >&2; exit 1; }

# Determine candidate's LeapMeta key
lmkey=$(python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$sha")
# Prefer generation's deps/leap/$lmkey, fall back to live working copy (e.g. land just refreshed it pre-publish)
lm_root=$src
if [ ! -s "$src/deps/leap/$lmkey/format" ] && [ -s "$HOME/code/leap-scratch/deps/leap/$lmkey/format" ]; then
  lm_root=$SHARED
fi
# A milestone shard's matched reference (milestone:REF): its toolchain set, where the generation or the working copy has
# it. Without one the reference's measurement fails and the verdict marks its comparison incomplete.
ref_set= ref_rev=
case $profile in
  milestone:*)
    ref_rev=${profile#milestone:}
    ref_lmkey=$(python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$ref_rev")
    for root in "$src" "$SHARED"; do
      [ "$ref_lmkey" = "$lmkey" ] || [ -n "$ref_set" ] || [ ! -s "$root/deps/leap/$ref_lmkey/format" ] || ref_set=$root/deps/leap/$ref_lmkey
    done
    ;;
esac

# Ensure base snapshot exists (does not rebuild if already ready; watch-main refreshes it on key changes).
if ! boat snapshots --json 2>/dev/null | jq -e --arg n "$SNAP" '.named[] | select(.name == $n and .status == "ready")' >/dev/null 2>&1; then
  "$HERE/stateless-base.sh"
fi

# Ensure pre-packed archives exist for CI profiles.
case $profile in
  core-tests|projects) "$HERE/stateless-archives.sh" "$sha" "$gen" ;;
esac

now_ms() { date +%s%3N; }
sec() { awk -v a="$1" -v b="$2" 'BEGIN {printf "%.1f", (b - a) / 1000}'; }

# Workspace -> (reference name, git repo root relative to $src, uses shared mathlib)
mathlib_ws_info() {
  case $1 in
    '') echo "mathlib ml-check 1" ;;
    projects/CompPoly) echo "comppoly projects/CompPoly 1" ;;
    projects/CompStark) echo "compstark projects/CompStark 1" ;;
    aeneas-lib/backends/lean) echo "aeneas aeneas-lib 1" ;;
    projects/Clean) echo "clean projects/Clean 1" ;;
    projects/Duper) echo "duper projects/Duper 1" ;;
    projects/veil) echo "veil projects/veil 1" ;;
    projects/Strata) echo "strata projects/Strata 0" ;;
    projects/Physlib) echo "physlib projects/Physlib 1" ;;
    projects/grh/grh) echo "grh projects/grh 1" ;;
    projects/formal-mathfin) echo "mathfin projects/formal-mathfin 0" ;;
    projects/kernel-aeneas/kernel/verification/aeneas/lean) echo "kernel-aeneas projects/kernel-aeneas 0" ;;
    *) echo "stateless-run.sh: unknown mathlib workspace $1" >&2; return 1 ;;
  esac
}

# Compute expected leap-stock parser cache key for shared Mathlib (same formula as mathlib-compare.sh).
mathlib_parser_key() {
  local tc elan pin ref_path
  tc=$(git -C "$REPO" show "$sha:leap/lean-meta/lean-toolchain" 2>/dev/null || cat "$REPO/leap/lean-meta/lean-toolchain")
  elan=leanprover--lean4---v${tc#leanprover/lean4:v}
  pin=$(git -C "$src/projects/CompPoly/.lake/packages/mathlib" rev-parse HEAD)
  ref_path=$(cat "$src/verif-elab/comppoly-env/lean-path.txt")
  { echo "$pin $elan $ref_path"; git -C "$REPO" show "$sha:bench/file-build/ParseExport.lean" 2>/dev/null || cat "$REPO/bench/file-build/ParseExport.lean"; } | sha256sum | cut -c1-16
}

bo_retry() {
  local i r
  for i in $(seq 6); do
    if r=$(timeout 120 boat "$@" --json 2>&1) && ! jq -e 'select(type == "object" and .event == "error")' <<< "$r" >/dev/null 2>&1; then
      printf '%s\n' "$r"
      return 0
    fi
    sleep $((i * 3))
  done
  echo "stateless-run: boat $* failed: $r" >&2
  return 1
}

run_once() {
  # Subshell-scoped (not `local`) so trap cleanup_vm EXIT can always read them after run_once returns or aborts.
  # phase: the step the shard is in, recorded in its meta file, which tells the verdict a runner failure (vm, sync,
  # data, native, copy-back; and an ssh drop in the command) from the candidate's (build, command).
  vm= vm_name= t_created= vm_sec=0 dollars=0.0000 cleaned=0 phase=vm
  t_start=$(now_ms)
  # The profile's input paths, which the data step writes and the input check reads.
  inputs_file=$(mktemp "$STATE/inputs-$name.XXXXXX")

  cleanup_vm() {
    [ "${cleaned:-0}" = 0 ] || return 0
    cleaned=1
    rm -f "${inputs_file:-}"
    [ -z "${vm:-}" ] || [ ! -e "$R/ssh/$vm" ] || { ssh -F "$R/ssh/$vm" -O exit "$vm" 2> /dev/null || true; rm -f "$R/ssh/$vm"; }
    if [ -n "${vm:-}" ]; then
      local usage_json
      usage_json=$(timeout 30 boat usage "$vm" --json 2>/dev/null || true)
      if jq -e '.dollars' <<< "$usage_json" >/dev/null 2>&1; then
        dollars=$(jq -r '.dollars' <<< "$usage_json")
        vm_sec=$(jq -r '(.seconds / .billingMultiplier) | floor' <<< "$usage_json")
      elif [ -n "${t_created:-}" ]; then
        local now=$(now_ms)
        vm_sec=$(awk -v a="$t_created" -v b="$now" 'BEGIN {printf "%d", (b - a) / 1000}')
        dollars=$(awk -v s="$vm_sec" 'BEGIN {printf "%.5f", s / 3600 * 0.20}')
      fi
      bo_retry delete "$vm" --yes > /dev/null || echo "stateless-run: deleting $vm failed; the reaper (lib.sh's stateless_reap) deletes it" >&2
      echo "TIMING $name vm_deleted id=$vm billed_sec=$vm_sec dollars=$dollars"
      # Its final usage, read once here: spend.py reads deleted VMs from this file, not from Boat.
      printf '%s\t%s\t%s\t%s\t%s\n' "$(date -u +%F)" "$vm" "$vm_name" "$vm_sec" "$dollars" >> "$STATE/usage.tsv"
      if [ -n "$meta" ]; then
        jq -nc --arg vm "$vm" --arg name "$name" --argjson vmSeconds "$vm_sec" --argjson dollars "$dollars" \
          --argjson wallSeconds "$(awk -v a="$t_start" -v b="$(now_ms)" 'BEGIN {printf "%d", (b - a) / 1000}')" --arg phase "$phase" \
          '{vm: $vm, name: $name, vmSeconds: $vmSeconds, dollars: $dollars, wallSeconds: $wallSeconds, phase: $phase}' > "$meta"
      fi
    fi
  }
  trap cleanup_vm EXIT
  # A stop (a cancelled landing, a unit's runtime limit) deletes the VM too: bash runs no EXIT trap on a signal it
  # does not trap.
  trap 'exit 143' TERM INT HUP

  # 1. Create fresh ephemeral xlarge VM from leap-ci-base with --no-snapshots, alive for an hour for the CI and 6 hours
  # for a nightly (its Mathlib shards, and a milestone shard that also builds stock's, run past one); the shard deletes
  # it when it ends, and a VM whose creator is gone is reaped (lib.sh's stateless_reap). The name ends in the creator's
  # PID.
  local t0=$(now_ms) ttl=3600
  vm_name="leap-ci-${name}-$$"
  [[ $name != nightly-* ]] || { vm_name="leap-${name}-$$"; ttl=21600; }
  vm=$(bo_retry new --from "$SNAP" --type xlarge --no-snapshots --ttl "$ttl" --name "$vm_name" \
    | jq -r 'select(.event == "created") | .id' | head -1)
  [ -n "$vm" ] || { echo "stateless-run: boat new failed for $name" >&2; return 254; }
  t_created=$(now_ms)
  # An attempt that timed out may have made a VM all the same: the name is this creator's alone, so any other VM of it
  # is such a duplicate, deleted now rather than reaped once the shard ends.
  local dup
  for dup in $(bo_retry list --all | jq -r --arg n "$vm_name" --arg id "$vm" '.sandboxes[]? | select(.name == $n and .id != $id) | .id'); do
    bo_retry delete "$dup" --yes > /dev/null && echo "stateless-run: deleted $dup, a duplicate of $vm_name from a timed-out attempt" >&2
  done
  echo "TIMING $name vm_create $(sec "$t0" "$t_created")s id=$vm"

  # Record VM ID for spend.py so Boat usage is always attributed even after delete
  (
    flock 9
    printf '%s\txlarge\t%s\n' "$vm" "$vm_name" >> "$STATE/vms.tsv"
  ) 9>> "$STATE/vms.lock"

  # 2. SSH ready, and the VM's ssh_config (lib.sh's vm_ssh_config), which every step's vm_ssh, vm_ssh_stream and vm_rsync use
  t0=$(now_ms)
  vm_ssh_config "$vm" || { echo "stateless-run: no ssh to $vm" >&2; return 254; }
  echo "TIMING $name ssh_ready $(sec "$t0" "$(now_ms)")s"

  # 3. Wait for small base snapshot disk restore (ascii-lazyfs -> local ext4) + runtime sysctl/memory cap
  t0=$(now_ms)
  local waits=0 st
  while :; do
    st=$(vm_ssh "$vm" '
      fs=$(stat -f -c %T /home/agent 2>/dev/null || echo none)
      lazy=$(findmnt -rn -o TARGET,SOURCE | awk "\$2 ~ /^ascii-lazyfs/ && \$1 !~ /^\\/var\\/lib\\/ascii-lazy\\/retired\\// {print \$1}" | paste -sd,)
      echo "$fs|${lazy:-none}"
    ') || return 254
    [[ "$st" != "ext2/ext3|none" ]] || break
    waits=$((waits + 1))
    [ "$waits" -lt 300 ] || { echo "stateless-run: disk restore timeout on $vm ($st)" >&2; return 254; }
    sleep 2
  done
  vm_ssh "$vm" "set -euo pipefail
    sudo sysctl -q kernel.perf_event_paranoid=1
    sudo systemctl set-property --runtime \"user-\$(id -u).slice\" \
      MemoryMax=\"\$(( \$(awk '\$1 == \"MemTotal:\" {print \$2}' /proc/meminfo) - 3 * 1024 * 1024 ))K\" MemorySwapMax=infinity
    mkdir -p /home/agent/code/leap-scratch /home/agent/.cache/leap/native/objects /home/agent/.cache/leap-stock $(printf '%q' "$out")
  " || return 254
  echo "TIMING $name disk_and_sysctl $(sec "$t0" "$(now_ms)")s"

  phase=sync
  # 4. Sync candidate SHA onto pre-built /home/agent/land (preserving mtimes of unchanged files!)
  t0=$(now_ms)
  if ! GIT_SSH_COMMAND="ssh -F $R/ssh/$vm" git -C "$REPO" push -q -f "$vm:/home/agent/land" "$sha:refs/ci/head" 2>/dev/null; then
    # Fallback for commits outside shallow history (e.g. old bisection commit): fresh shallow clone push
    local tmp_repo
    tmp_repo=$(mktemp -d)
    git clone --quiet --depth=1 --no-local "file://$REPO" "$tmp_repo"
    # The CLI comparison builds the merge's first parent on the same VM.
    local depth=1
    [ "$profile" != cli ] || depth=2
    git -C "$tmp_repo" fetch --quiet --depth="$depth" "file://$REPO" "$sha"
    git -C "$tmp_repo" checkout --quiet --detach FETCH_HEAD
    tar -C "$tmp_repo" -cf - . | zstd -T4 -1 -q | vm_ssh_stream "$vm" 'rm -rf /home/agent/land.new && mkdir -p /home/agent/land.new && zstd -d -T4 | tar -xf - -C /home/agent/land.new && mv /home/agent/land/leap/target /home/agent/land.new/leap/target 2>/dev/null || true; rm -rf /home/agent/land && mv /home/agent/land.new /home/agent/land'
    rm -rf "$tmp_repo"
  else
    vm_ssh "$vm" 'set -euo pipefail
      git -C /home/agent/land checkout -q --detach -f refs/ci/head
      git -C /home/agent/land clean -fdq -e leap/target -e leap/lean-meta/.lake -e bench/term-elab/export/.lake
    '
  fi
  if [ -n "$overlay" ] && [ -d "$overlay" ]; then
    # Sync modified/untracked files from overlay tree (e.g. nightly's generated lists)
    local changed
    changed=$(mktemp)
    (cd "$overlay" && { git diff --name-only --no-renames -z HEAD; git ls-files -o --exclude-standard -z; } > "$changed")
    if [ -s "$changed" ]; then
      vm_rsync "$vm" -a --from0 --files-from="$changed" "$overlay/" "$vm:/home/agent/land/"
      vm_ssh "$vm" "cd /home/agent/land && xargs -0 -r touch --no-dereference" < "$changed"
    fi
    rm -f "$changed"
  fi
  # A milestone shard's matched reference: a checkout of that commit alone (the VM's clone is shallow at a newer one).
  if [ -n "$ref_rev" ]; then
    local ref_repo
    ref_repo=$(mktemp -d)
    git -C "$ref_repo" init -q
    git -C "$ref_repo" fetch --quiet --depth=1 "file://$REPO" "$ref_rev"
    git -C "$ref_repo" checkout --quiet --detach FETCH_HEAD
    tar -C "$ref_repo" -cf - . | zstd -T4 -1 -q | vm_ssh_stream "$vm" 'rm -rf /home/agent/milestone-reference && mkdir -p /home/agent/milestone-reference && zstd -d -T4 | tar -xf - -C /home/agent/milestone-reference'
    rm -rf "$ref_repo"
  fi
  echo "TIMING $name repo_sync $(sec "$t0" "$(now_ms)")s"

  # 5. Overlap: (A) incremental Rust + lean-meta build  ||  (B) stream shard data + native objects
  local t_par=$(now_ms)
  local cargo_cmd bin_rel
  case $build_mode in
    release) cargo_cmd='CARGO_INCREMENTAL=0 cargo build --release -q'; bin_rel=target/release/leap-elab ;;
    measure) cargo_cmd='CARGO_INCREMENTAL=0 cargo build --profile measure -q --bin leap-elab --bin leap-launch'; bin_rel=target/measure/leap-elab ;;
    *) echo "stateless-run: unknown --build $build_mode" >&2; return 1 ;;
  esac

  (
    local tb0=$(now_ms)
    vm_ssh "$vm" "set -euo pipefail
      . /home/agent/.remote-env
      cd /home/agent/land/leap
      t0=\$SECONDS
      $cargo_cmd
      t1=\$SECONDS
      echo \"SUBTIMING $name cargo_build \$((t1 - t0))s\"
      (cd lean-meta && lake build -q)
      t2=\$SECONDS
      echo \"SUBTIMING $name lean_meta_build \$((t2 - t1))s\"
    "
    echo "TIMING $name build_rust_and_meta $(sec "$tb0" "$(now_ms)")s"
  ) &
  local pid_build=$!

  local need_mathlib_cache=0 need_parser_key=
  (
    local td0=$(now_ms)
    local ssh_data=(vm_ssh_stream "$vm")
    local archives
    archives=$GEN_STATE/gen-$gen-$("$HOME/code/leap/bench/gate/inputs.sh" --key)
    case $profile in
      core-tests)
        "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch' < "$archives/core-tests.tar.zst"
        if [ "$(cat "$archives/lmkey" 2>/dev/null || true)" != "$lmkey" ] && [ -d "$lm_root/deps/leap/$lmkey" ]; then
          tar -C "$lm_root" -cf - "deps/leap/$lmkey" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        fi
        ;;
      projects)
        "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch' < "$archives/projects.tar.zst"
        if [ "$(cat "$archives/lmkey" 2>/dev/null || true)" != "$lmkey" ] && [ -d "$lm_root/deps/leap/$lmkey" ]; then
          tar -C "$lm_root" -cf - "deps/leap/$lmkey" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        fi
        # If candidate's core-id needs deps/by-core/<core>/P, stream it too.
        if [ -s "$lm_root/deps/leap/$lmkey/modules.txt" ]; then
          local cid
          cid=$(grep -v '^LeapMeta' "$lm_root/deps/leap/$lmkey/modules.txt" | sha256sum | cut -c1-64)
          for p in comppoly compstark aeneas; do
            local rec
            rec=$(cat "$src/deps/$p/core-id" 2>/dev/null || echo "$cid")
            if [ "$rec" != "$cid" ] && [ -d "$src/deps/by-core/$cid/$p" ]; then
              tar -C "$src" -cf - "deps/by-core/$cid/$p" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
            fi
          done
        fi
        ;;
      cli)
        tar -C "$lm_root" -cf - "deps/leap/$lmkey" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        ;;
      checks)
        tar -C "$src" --exclude='.lake/build' --exclude='.lake/packages/*/.lake/build' -cf - \
          $("$HOME/code/leap/bench/gate/inputs.sh" checks lmkey="$lmkey" | grep -v '^deps/leap/') | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        tar -C "$lm_root" -cf - "deps/leap/$lmkey" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        # Make ml-check writable (generation files are chmod a-w) and fetch stock Mathlib .oleans for stock-olean.sh
        "${ssh_data[@]}" 'chmod -R u+w /home/agent/code/leap-scratch/ml-check && . /home/agent/.remote-env && cd /home/agent/code/leap-scratch/ml-check && lake exe cache get >/tmp/cache-get.log 2>&1 || { tail -40 /tmp/cache-get.log >&2; exit 1; }'
        ;;
      mathlib|mathlib:*)
        local ws=${profile#mathlib}
        ws=${ws#:}
        local ref git_root shared_ml
        read -r ref git_root shared_ml < <(mathlib_ws_info "$ws")
        if [ -n "$ws" ] && [ -d "$src/$ws/.lake/packages/mathlib" ] && [ -d "$src/projects/CompPoly/.lake/packages/mathlib" ]; then
          if [ "$(git -C "$src/$ws/.lake/packages/mathlib" rev-parse HEAD 2>/dev/null)" = "$(git -C "$src/projects/CompPoly/.lake/packages/mathlib" rev-parse HEAD 2>/dev/null)" ]; then
            shared_ml=1
          else
            shared_ml=0
          fi
        fi
        # The workspace's inputs (inputs.txt: its checkout, CompPoly's packages, which the comparison with stock reads
        # for every workspace, and CompPoly's LEAN_PATH, which dependencies.py reads before any build), its own stock
        # reference's, and on CompPoly's Mathlib pin the shared Mathlib metadata; the toolchain set comes from $lm_root.
        local paths=()
        mapfile -t paths < <("$HOME/code/leap/bench/gate/inputs.sh" mathlib root="$git_root" lmkey="$lmkey" | grep -v '^deps/leap/')
        [ "$ref" = mathlib ] || mapfile -t -O "${#paths[@]}" paths < <("$HOME/code/leap/bench/gate/inputs.sh" mathlib-ref ref="$ref")
        [ "$shared_ml" != 1 ] || mapfile -t -O "${#paths[@]}" paths < <("$HOME/code/leap/bench/gate/inputs.sh" mathlib-shared)
        # Stream workspace + references excluding bulky .lake/build trees
        printf '%s\n' "${paths[@]}" "deps/leap/$lmkey" > "$inputs_file"
        tar -C "$src" --exclude='*/.lake/build' --exclude='.lake/build' -cf - "${paths[@]}" \
          | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        # Restore the small pre-downloaded native inputs inside .lake/packages/*/.lake/build (cvc5, zipperposition)
        local npaths=()
        while read -r iws ipkg ipath; do
          case $iws in ''|'#'*) continue ;; esac
          [ "$iws" = "$ws" ] || continue
          [ ! -e "$src/$ws/.lake/packages/$ipkg/$ipath" ] || npaths+=("$ws/.lake/packages/$ipkg/$ipath")
        done < "$REPO/bench/file-build/mathlib-cold/native-inputs.txt"
        [ ${#npaths[@]} = 0 ] || tar -C "$src" -cf - "${npaths[@]}" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        tar -C "$lm_root" -cf - "deps/leap/$lmkey" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        # Push cached stock Mathlib parser export if present on host; otherwise fetch Mathlib cache so compare builds it
        if [ "$shared_ml" = 1 ]; then
          local pkey
          pkey=$(mathlib_parser_key)
          if [ -s "$STATE/leap-stock/parser-$pkey.jsonl" ]; then
            "${ssh_data[@]}" "cat > /home/agent/.cache/leap-stock/parser-$pkey.jsonl" < "$STATE/leap-stock/parser-$pkey.jsonl"
          else
            # CompPoly's lakefile + manifest + toolchain needed to fetch stock Mathlib .oleans for ParseExport once
            tar -C "$src" -cf - projects/CompPoly/lakefile.lean projects/CompPoly/lake-manifest.json projects/CompPoly/lean-toolchain \
              | "${ssh_data[@]}" 'tar -xf - -C /home/agent/code/leap-scratch'
            "${ssh_data[@]}" 'chmod -R u+w /home/agent/code/leap-scratch/projects/CompPoly && . /home/agent/.remote-env && cd /home/agent/code/leap-scratch/projects/CompPoly && lake exe cache get >/tmp/cache-get.log 2>&1 || { tail -40 /tmp/cache-get.log >&2; exit 1; }'
          fi
        fi
        ;;
      milestone|milestone:*)
        tar -C "$src" --exclude='*/.lake/build' --exclude='.lake/build' -cf - \
          $("$HOME/code/leap/bench/gate/inputs.sh" milestone lmkey="$lmkey" | grep -v '^deps/leap/') | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        tar -C "$lm_root" -cf - "deps/leap/$lmkey" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        [ -z "$ref_set" ] || tar -C "${ref_set%/deps/leap/*}" -cf - "deps/leap/${ref_set##*/}" | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        ;;
      snap-rebuild)
        tar -C "$src" -cf - $("$HOME/code/leap/bench/gate/inputs.sh" snap-rebuild) \
          | zstd -T4 -1 -q | "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/code/leap-scratch'
        ;;
      *) echo "stateless-run: unknown profile $profile" >&2; exit 1 ;;
    esac
    local td1=$(now_ms)
    echo "TIMING $name data_pull $(sec "$td0" "$td1")s"
    # The native objects: leap-ci-base holds those of its build (/home/agent/leap-native, hard-linked into the cache;
    # stateless-base.sh), and the host's newer ones follow, compressed on the fly.
    if [ "$profile" != snap-rebuild ]; then
      "${ssh_data[@]}" '[ ! -d /home/agent/leap-native ] || cp -al /home/agent/leap-native/. /home/agent/.cache/leap/native/objects/'
      if [ -e "$STATE/base.native" ]; then
        native_tar -cnewer "$STATE/base.native" | zstd -T2 -1 -q |
          "${ssh_data[@]}" 'zstd -d -T4 | tar -xf - -C /home/agent/.cache/leap/native/objects'
      fi
    fi
    echo "TIMING $name native_cache_pull $(sec "$td1" "$(now_ms)")s"
  ) &
  local pid_pull=$!

  local build_ok=0 pull_ok=0
  wait "$pid_build" || build_ok=$?
  wait "$pid_pull" || pull_ok=$?
  [ "$pull_ok" = 0 ] || { phase=data; echo "stateless-run: $name build=$build_ok pull=$pull_ok" >&2; return 1; }
  # Every input of the profile is on the VM before the shard's long part (inputs.txt): a missing one fails the shard in
  # seconds, in its data step, not after its build.
  local inputs=$inputs_file missing
  case $profile in mathlib|mathlib:*) ;; milestone:*) "$HOME/code/leap/bench/gate/inputs.sh" milestone lmkey="$lmkey" > "$inputs" ;; *) "$HOME/code/leap/bench/gate/inputs.sh" "$profile" lmkey="$lmkey" > "$inputs" ;; esac
  missing=$(vm_ssh "$vm" 'cd /home/agent/code/leap-scratch && while read -r p; do [ -e "$p" ] || echo "$p"; done' < "$inputs")
  rm -f "$inputs"
  [ -z "$missing" ] || { phase=data; echo "stateless-run: $name lacks its inputs on the VM: $(echo $missing)" >&2; return 1; }
  [ "$build_ok" = 0 ] || { phase=build; echo "stateless-run: $name build=$build_ok pull=$pull_ok" >&2; return 1; }
  phase=native
  echo "TIMING $name overlapped_build_and_pull $(sec "$t_par" "$(now_ms)")s"

  # 6. Link native library from cached .o objects (touch marker first to feed back any newly compiled .o files)
  t0=$(now_ms)
  vm_ssh "$vm" 'touch /tmp/native-marker'
  case $profile in
    core-tests)
      vm_ssh "$vm" "set -euo pipefail
        . /home/agent/.remote-env
        cd /home/agent/land/leap
        ./native.sh $bin_rel
      "
      ;;
    checks)
      vm_ssh "$vm" "set -euo pipefail
        . /home/agent/.remote-env
        cd /home/agent/land/leap
        ./native.sh $bin_rel
        LEAP_TOOLCHAIN=/home/agent/code/leap-scratch/deps/leap/$lmkey ./native.sh $bin_rel
      "
      ;;
    cli|projects|mathlib|mathlib:*)
      vm_ssh "$vm" "set -euo pipefail
        . /home/agent/.remote-env
        cd /home/agent/land/leap
        LEAP_TOOLCHAIN=/home/agent/code/leap-scratch/deps/leap/$lmkey ./native.sh $bin_rel
      "
      ;;
    milestone|milestone:*|snap-rebuild)
      # memory-milestone/run.sh builds its own native library; snap-rebuild runs build-env without native code.
      ;;
  esac
  echo "TIMING $name native_sh $(sec "$t0" "$(now_ms)")s"

  # 7. Run the shard command
  phase=command
  t0=$(now_ms)
  local env_lines="export REMOTE_SHARED_GENERATION=$gen CARGO_INCREMENTAL=0"$'\n'
  local kv
  for kv in "${extra_envs[@]}"; do
    env_lines+="export ${kv%%=*}=$(printf '%q' "${kv#*=}")"$'\n'
  done
  local shard_status=0
  {
    echo 'set -euo pipefail'
    echo '. /home/agent/.remote-env'
    printf '%s' "$env_lines"
    echo 'cd /home/agent/land'
    printf 'exec'; printf ' %q' "${cmd[@]}"; echo
  } | vm_ssh "$vm" 'cat > /tmp/run-shard.sh && bash /tmp/run-shard.sh' || shard_status=$?
  echo "TIMING $name shard_run $(sec "$t0" "$(now_ms)")s exit=$shard_status"
  # ssh's own 255: the connection dropped under the command.
  [ "$shard_status" != 255 ] || phase=command-connection
  [ "$shard_status" = 0 ] || [ "$phase" = command-connection ] || phase=command-failed

  # 8. Copy outputs back (zstd-compressed for large outputs like snap-rebuild) + feed back native .o / parser cache
  [ "$shard_status" != 0 ] || phase=copy-back
  t0=$(now_ms)
  mkdir -p "$out"
  vm_ssh_stream "$vm" "tar -C $(printf '%q' "$out") -cf - . | zstd -T4 -1 -q" | zstd -d -T4 | tar -C "$out" -xf -
  echo "TIMING $name copy_back $(sec "$t0" "$(now_ms)")s"

  # Feed back any newly compiled native .o objects to host cache (non-fatal)
  local new_objs
  new_objs=$(mktemp)
  vm_ssh "$vm" 'cd /home/agent/.cache/leap/native/objects 2>/dev/null && find . -maxdepth 1 -name "*.o" -newer /tmp/native-marker -printf "%f\n" || true' > "$new_objs" 2>/dev/null || true
  if [ -s "$new_objs" ]; then
    vm_rsync "$vm" -a --ignore-existing --files-from="$new_objs" "$vm:/home/agent/.cache/leap/native/objects/" "$NATIVE_OBJECTS/" 2>/dev/null || true
  fi
  rm -f "$new_objs"

  # Feed back any freshly built leap-stock parser cache (mathlib:* profiles)
  case $profile in
    mathlib|mathlib:*)
      vm_ssh "$vm" 'ls /home/agent/.cache/leap-stock/parser-*.jsonl 2>/dev/null || true' | while read -r pf; do
        [ -n "$pf" ] || continue
        local bn=$(basename "$pf")
        if [ ! -s "$STATE/leap-stock/$bn" ]; then
          vm_ssh_stream "$vm" "cat $(printf '%q' "$pf")" > "$STATE/leap-stock/$bn.tmp.$$" \
            && mv "$STATE/leap-stock/$bn.tmp.$$" "$STATE/leap-stock/$bn" || rm -f "$STATE/leap-stock/$bn.tmp.$$"
        fi
      done || true
      ;;
  esac

  [ "$shard_status" != 0 ] || phase=done
  return "$shard_status"
}

status=0
set +e
( set -euo pipefail; run_once )
status=$?
set -e
if [ "$status" = 254 ]; then
  echo "stateless-run: $name lost VM before shard ran; retrying once" >&2
  set +e
  ( set -euo pipefail; run_once )
  status=$?
  set -e
fi
exit "$status"
exit $?
}
