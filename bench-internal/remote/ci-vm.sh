#!/usr/bin/env bash
# bench-internal/remote/ci-vm.sh JOB TYPE COMMIT OUT: run the CI job JOB of COMMIT (a commit of the main checkout: a pull
# request's merge with main) on a fresh Boat VM of TYPE that holds nothing of ours, made from the base snapshot
# leap-ci-base with no environment (--no-env: no GitHub token, no agent credentials) and deleted at the end. COMMIT's
# code runs only on the VM, as the user ci (no sudo but to drop the page cache, no access to the VM user's home and its
# Boat token) under ci's own systemd user manager, with a clean environment and the VM's memory less 3 GiB; this host
# only orchestrates and parses its data (ci-host.py):
#   1. the VM: its disk local, perf counters on, COMMIT checked out at /home/agent/land, /home/agent ci's;
#   2. `bench/ci/job.sh needs JOB` (COMMIT's) names the job's Lean toolchain and the shared data it reads: paths of the
#      newest generation of that toolchain's series (pinned for the run; a path it lacks comes from the working copy),
#      streamed to the VM while `bench/ci/job.sh run JOB /home/agent/ci-out` starts its build; asked again until it
#      names nothing new (a later round may name paths that the data of the first points to); then
#      /home/agent/.ci/inputs (the word ready or failed), which the job waits for. The host's native objects go along.
#      Nothing flows back into the host's caches.
#   3. the job's output directory copied back into OUT (regular files and directories only, ci-host.py extract), its
#      log into OUT.log. OUT/status.json is its result: {"state": "success|failure|error", "description": TEXT}; a
#      runner failure writes one of its own (state error) and exits 3. Each step's seconds are TIMING lines on stderr.
set -euo pipefail
job=$1 type=$2 commit=$3 out=$4
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
source "$here/lib.sh"
STATE=$R/stateless
mkdir -p "$out" "$STATE"
log=$out.log
host() { python3 -I "$here/ci-host.py" "$@"; }
phase=vm
runner_failed() {
  echo "ci-vm.sh: $job: $1" >&2
  jq -n --arg d "Internal runner failed in its $phase step" '{state: "error", description: $d}' > "$out/status.json"
  exit 3
}
now() { date +%s; }
t_start=$(now)
timing() { echo "TIMING $job $1 $(($(now) - $2))s" >&2; }

vm= vm_name="leap-ci-$job-$$" t_created=
cleanup() {
  [ -n "$vm" ] || return 0
  [ ! -e "$R/ssh/$vm" ] || { ssh -F "$R/ssh/$vm" -O exit "$vm" 2> /dev/null || true; rm -f "$R/ssh/$vm"; }
  local usage seconds=0 dollars=0
  usage=$(timeout 30 boat usage "$vm" --json 2> /dev/null || true)
  if jq -e .dollars <<< "$usage" > /dev/null 2>&1; then
    dollars=$(jq -r .dollars <<< "$usage") seconds=$(jq -r '(.seconds / .billingMultiplier) | floor' <<< "$usage")
  fi
  bo delete "$vm" --yes > /dev/null || echo "ci-vm.sh: deleting $vm failed; the reaper (lib.sh's stateless_reap) deletes it" >&2
  printf '%s\t%s\t%s\t%s\t%s\n' "$(date -u +%F)" "$vm" "$vm_name" "$seconds" "$dollars" >> "$STATE/usage.tsv"
  [ -z "${SR:-}" ] || rm -f "$SR/pins/$$"
}
trap cleanup EXIT
trap 'exit 143' TERM INT HUP

# 1. The VM. A name of this creator's alone (it ends in the PID), whose duplicates an attempt that timed out made go now.
vm=$(bo new --from leap-ci-base --no-env --no-snapshots --type "$type" --ttl 3600 --name "$vm_name" |
  jq -r 'select(.event == "created") | .id' | head -1) || vm=
[ -n "$vm" ] || runner_failed "boat new failed"
(flock 9 && printf '%s\t%s\t%s\n' "$vm" "$type" "$vm_name" >> "$STATE/vms.tsv") 9>> "$STATE/vms.lock"
for dup in $(bo list --all | jq -r --arg n "$vm_name" --arg id "$vm" '.sandboxes[]? | select(.name == $n and .id != $id) | .id'); do
  bo delete "$dup" --yes > /dev/null || true
done
t=$(now)
for _ in $(seq 60); do vm_ssh_config "$vm" > /dev/null 2>&1 && break; sleep 5; done
vm_ssh_config "$vm" > /dev/null || runner_failed "no ssh to $vm"
for _ in $(seq 300); do
  st=$(vm_ssh "$vm" 'echo "$(stat -f -c %T /home/agent)|$(findmnt -rn -o TARGET,SOURCE | awk "\$2 ~ /^ascii-lazyfs/ && \$1 !~ /^\\/var\\/lib\\/ascii-lazy\\/retired\\// {print \$1}" | paste -sd,)"') ||
    runner_failed "no ssh to $vm"
  [ "$st" != "ext2/ext3|" ] || break
  sleep 2
done
[ "$st" = "ext2/ext3|" ] || runner_failed "the disk of $vm did not become local ($st)"
timing vm "$t"

# 2. COMMIT checked out with its last 500 commits of history (the landing guards read main's last two weeks): a
# clone of its own, its repository swapped in for the snapshot's under the work tree, whose index it keeps, so that
# unchanged files keep their times and the build its artifacts. Then /home/agent is ci's. ci is no member of the VM
# user's group: that user's home and its Boat token stay out of its reach.
phase=sync
t=$(now)
clone=$(mktemp -d)
git -C "$clone" init -q && git -C "$clone" fetch -q --depth=500 "file://$HOME/code/leap" "$commit" &&
  git -C "$clone" update-ref refs/ci/head "$commit" || { rm -rf "$clone"; runner_failed "could not clone $commit"; }
tar -C "$clone/.git" -cf - . | zstd -T4 -1 -q | vm_ssh_stream "$vm" 'set -e
  rm -rf /home/agent/land.git && mkdir /home/agent/land.git && zstd -d | tar -xf - -C /home/agent/land.git
  [ ! -f /home/agent/land/.git/index ] || mv /home/agent/land/.git/index /home/agent/land.git/index
  rm -rf /home/agent/land/.git && mv /home/agent/land.git /home/agent/land/.git
  git -C /home/agent/land checkout -q -f --detach refs/ci/head
  git -C /home/agent/land clean -fdq -e "*/target" -e "*/.lake"' || { rm -rf "$clone"; runner_failed "could not check out $commit"; }
rm -rf "$clone"
# ci runs everything under its own systemd user manager (lingering), in user-UID.slice, capped at the VM's memory less
# 3 GiB. Its one root command drops the page cache, as a cold build's measurement starts (bench/validate-builds.sh).
vm_ssh "$vm" 'set -e
  sudo sysctl -q kernel.perf_event_paranoid=1
  sudo useradd --home-dir /home/agent --no-create-home --shell /bin/bash ci
  echo "ci ALL=(root) NOPASSWD: /usr/bin/tee /proc/sys/vm/drop_caches" | sudo tee /etc/sudoers.d/ci > /dev/null
  sudo chmod 440 /etc/sudoers.d/ci
  sudo chmod 750 /home/user
  mkdir -p /home/agent/code/leap-scratch /home/agent/.cache/leap/native/objects /home/agent/.ci /home/agent/ci-out
  [ ! -d /home/agent/leap-native ] || cp -al /home/agent/leap-native/. /home/agent/.cache/leap/native/objects/
  sudo chown -R ci:ci /home/agent
  uid=$(id -u ci)
  sudo loginctl enable-linger ci
  for _ in $(seq 60); do [ -S /run/user/$uid/bus ] && break; sleep 1; done
  sudo systemctl set-property --runtime user-$uid.slice MemoryMax=$(( $(awk "\$1 == \"MemTotal:\" {print \$2}" /proc/meminfo) - 3 * 1024 * 1024 ))K MemorySwapMax=infinity' ||
  runner_failed "could not set the VM up"
uid=$(vm_ssh "$vm" 'id -u ci')
# as_ci CMD: CMD (a string for bash) as ci, in /home/agent/land, with a clean environment and /home/agent/.remote-env's.
as_ci() {
  vm_ssh "$vm" "cd /home/agent/land && sudo -u ci env -i HOME=/home/agent USER=ci PATH=/usr/local/bin:/usr/bin:/bin \
    XDG_RUNTIME_DIR=/run/user/$uid DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/$uid/bus bash -c $(printf %q ". /home/agent/.remote-env && $1")"
}
timing sync "$t"

# The job, started now: its build runs while its data arrives.
phase=needs
needs() { as_ci "timeout 600 bash bench/ci/job.sh needs $job" | head -c 1048576 | host needs; }
needs=$(needs) || { phase=command; runner_failed "bench/ci/job.sh needs $job failed"; }
# The job name is ci-host.py plan's ([a-z0-9-]), safe to interpolate.
(as_ci "BASE=$(git -C "$HOME/code/leap" rev-parse "$commit^1") exec systemd-run --user --quiet --pipe --wait --collect \
  -p RuntimeMaxSec=3300 --working-directory=/home/agent/land -E BASE \
  bash -c '. /home/agent/.remote-env && exec bash bench/ci/job.sh run $job /home/agent/ci-out'" 2>&1 | head -c 268435456 > "$log") &
run=$!

# 3. The data: the newest generation of the job's series, pinned; each path from it or, missing there, from the working
# copy. Paths of the generation go as archives packed once per generation, path and exclusions; the working copy's are
# packed on the fly.
phase=data
t=$(now)
toolchain=$(head -1 <<< "$needs")
root=$(shared_root "$toolchain") || runner_failed "no shared-data series for $toolchain"
SHARED=$root SR=$root/remote GENERATIONS=$root/generations
REMOTE_SHARED_GENERATION= shared_pin > /dev/null
gen=$SHARED_PINNED
cache=$SR/stateless/ci-inputs/gen-$gen
mkdir -p "$cache"
find "$SR/stateless/ci-inputs" -mindepth 1 -maxdepth 1 -name 'gen-*' ! -name "gen-$gen" -mtime +1 -exec rm -rf {} + 2> /dev/null || true
sent=" "
send() {
  local excludes=() path dir key
  mapfile -t excludes < <(awk '$1 == "exclude" {print "--exclude=" $2}' <<< "$1")
  for path in $(awk '$1 == "path" {print $2}' <<< "$1"); do
    [[ $sent != *" $path "* ]] || continue
    sent+="$path "
    # Each archive is a tar of its own: tar -x stops at the first's end, so each path is one stream.
    if [ -e "$GENERATIONS/$gen/$path" ]; then
      key=$(printf '%s\n' "$path" "${excludes[@]}" | sha256sum | cut -c1-16)
      (
        flock 9
        [ -s "$cache/$key.tar.zst" ] ||
          { tar -C "$GENERATIONS/$gen" "${excludes[@]}" -cf - "$path" | zstd -T4 -1 -q > "$cache/$key.tmp" && mv "$cache/$key.tmp" "$cache/$key.tar.zst"; }
      ) 9>> "$cache/$key.lock" || return 1
      vm_ssh_stream "$vm" 'sudo -u ci bash -c "zstd -d | tar -xf - -C /home/agent/code/leap-scratch"' < "$cache/$key.tar.zst" || return 1
    elif [ -e "$SHARED/$path" ]; then
      tar -C "$SHARED" "${excludes[@]}" -cf - "$path" | zstd -T4 -1 -q |
        vm_ssh_stream "$vm" 'sudo -u ci bash -c "zstd -d | tar -xf - -C /home/agent/code/leap-scratch"' || return 1
    else
      echo "ci-vm.sh: $job reads $path, which generation $gen and the working copy lack" >&2
    fi
  done
}
inputs=ready
# A job that links the native library gets the native objects the host's cache has beyond the base snapshot's
# (stateless-base.sh's base.native), alongside its data.
native=
if grep -qx native <<< "$needs"; then
  native_tar -cnewer "$R/stateless/base.native" | zstd -T2 -1 -q |
    vm_ssh_stream "$vm" 'sudo -u ci bash -c "zstd -d | tar -xf - -C /home/agent/.cache/leap/native/objects"' &
  native=$!
fi
for _ in 1 2 3; do
  [ "$inputs" = ready ] || break
  send "$needs" || { inputs=failed; break; }
  needs=$(needs) || { inputs=failed; break; }
  [ "$(awk '$1 == "path" {print $2}' <<< "$needs" | while read -r p; do [[ $sent == *" $p "* ]] || echo "$p"; done)" != "" ] || break
done
[ -z "$native" ] || wait "$native" || inputs=failed
vm_ssh "$vm" "echo $inputs | sudo -u ci tee /home/agent/.ci/inputs > /dev/null" || runner_failed "could not mark the data"
timing data "$t"

# 4. The job's end, its output and the VM's deletion (the EXIT trap).
phase=command
t=$(now)
wait "$run" || true
timing command "$t"
phase=copy-back
vm_ssh_stream "$vm" 'sudo -u ci tar -C /home/agent/ci-out -cf - .' | host extract "$out" || runner_failed "could not copy the output back"
[ "$inputs" = ready ] || { phase=data; runner_failed "could not send the data"; }
timing total "$t_start"
