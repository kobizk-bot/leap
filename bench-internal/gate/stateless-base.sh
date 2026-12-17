#!/usr/bin/env bash
# bench-internal/gate/stateless-base.sh [key|check|--force]: build or refresh the small Boat snapshot `leap-ci-base` used by
# stateless CI and nightly VMs (stateless-run.sh). Contains only system setup, Lean/Rust toolchains (without rust-docs),
# Cargo crate cache, a pre-built release target at origin/main so candidate builds only recompile changed crates, and
# the native objects the pool used in the last three days (/home/agent/leap-native: Boat's snapshots drop ~/.cache, so
# stateless-run.sh hard-links them into the cache and streams the host's objects that arrived since, base.native's
# time). Zero shared data. A base is made again when its key changes and when those newer objects exceed 1 GB.
# Also seeds stock-path native .o objects into host ~/.cache/leap/native/objects.
{
set -euo pipefail

HERE=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
REPO=${STATELESS_REPO:-$HOME/code/leap}
source "$HERE/../remote/lib.sh"
STATE=$R/stateless
SNAP=leap-ci-base
mkdir -p "$STATE"

base_key() {
  {
    echo "v1"
    cat "$REPO/leap/lean-meta/lean-toolchain"
    bash -c 'source "$1" && echo "$LEAN_TOOLCHAINS"' _ "$HERE/../remote/lib.sh"
    for f in leap/Cargo.lock leap/Cargo.toml leap/lean-rt/Cargo.toml leap/lean-native/Cargo.toml leap/leap-sys/Cargo.toml kernel/Cargo.toml; do
      [ ! -f "$REPO/$f" ] || cat "$REPO/$f"
    done
    cat "$HERE/stateless-base.sh"
  } | sha256sum | cut -c1-16
}

snap_ready() {
  boat snapshots --json 2>/dev/null | jq -e --arg n "$SNAP" '.named[] | select(.name == $n and .status == "ready")' >/dev/null 2>&1
}

case "${1:-}" in
  key) base_key; exit 0 ;;
  check)
    [ "$(cat "$STATE/base.key" 2>/dev/null || true)" = "$(base_key)" ] && snap_ready && [ -e "$STATE/base.native" ] &&
      [ "$(find "$HOME/.cache/leap/native/objects" -maxdepth 1 -name '*.o' -cnewer "$STATE/base.native" -printf '%s\n' | awk '{s += $1} END {print int(s / 2^30)}')" -lt 1 ]
    exit $?
    ;;
  ""|--force) ;;
  *) echo "usage: stateless-base.sh [key|check|--force]" >&2; exit 2 ;;
esac

force=0
[ "${1:-}" != "--force" ] || force=1

exec {lockfd}>> "$STATE/base.lock"
flock "$lockfd"

want=$(base_key)
if [ "$force" = 0 ] && [ "$(cat "$STATE/base.key" 2>/dev/null || true)" = "$want" ] && snap_ready; then
  echo "stateless-base: $SNAP is up to date ($want)"
  exit 0
fi

LEAN_TOOLCHAIN=$(cat "$REPO/leap/lean-meta/lean-toolchain")
LEAN_ELAN=leanprover--lean4---v${LEAN_TOOLCHAIN#leanprover/lean4:v}
LEAN_TOOLCHAINS=$(bash -c 'source "$1" && echo "$LEAN_TOOLCHAINS"' _ "$HERE/../remote/lib.sh")
HEAD_SHA=$(git -C "$REPO" rev-parse origin/main 2>/dev/null || git -C "$REPO" rev-parse HEAD)

vm=
cleanup() {
  if [ -n "$vm" ]; then
    [ ! -e "$R/ssh/$vm" ] || { ssh -F "$R/ssh/$vm" -O exit "$vm" 2> /dev/null || true; rm -f "$R/ssh/$vm"; }
    echo "stateless-base: deleting builder VM $vm" >&2
    boat delete "$vm" --yes --json >/dev/null 2>&1 || true
  fi
}
trap cleanup EXIT
trap 'exit 143' TERM INT HUP

echo "stateless-base: creating builder VM for $SNAP (key=$want, lean=$LEAN_TOOLCHAIN, sha=${HEAD_SHA:0:12})"
# No environment (--no-env): the snapshot holds no GitHub token or agent credentials, whoever's job runs from it.
vm=$(boat new --type xlarge --no-env --name "leap-ci-base-build-$$" --json | jq -r 'select(.event == "created") | .id' | head -1)
[ -n "$vm" ] || { echo "stateless-base: boat new failed" >&2; exit 1; }

# Record builder VM for spend.py
(
  flock 9
  printf '%s\txlarge\tleap-ci-base-build\n' "$vm" >> "$STATE/vms.tsv"
) 9>> "$STATE/vms.lock"

# The VM's ssh_config (lib.sh's vm_ssh_config), which every step's vm_ssh, vm_ssh_stream and vm_rsync use.
vm_ssh_config "$vm" || { echo "stateless-base: no ssh to $vm" >&2; exit 1; }

echo "stateless-base: running vm-setup.sh on $vm"
vm_ssh "$vm" "LEAN_TOOLCHAIN=$LEAN_TOOLCHAIN LEAN_ELAN=$LEAN_ELAN LEAN_TOOLCHAINS='$LEAN_TOOLCHAINS' bash -s" < <(cat "$HERE/../remote/vm-perf.sh" "$HERE/../remote/vm-setup.sh")

echo "stateless-base: cloning ${HEAD_SHA:0:12} into /home/agent/land"
# A clone of the last 50 commits made here and sent over: the VM has no credentials to read the repository.
clone=$(mktemp -d)
git -C "$clone" init -q
git -C "$clone" fetch -q --depth=50 "file://$REPO" "$HEAD_SHA"
git -C "$clone" update-ref refs/ci/base "$HEAD_SHA"
tar -C "$clone" -cf - .git | zstd -T4 -1 -q | vm_ssh_stream "$vm" 'set -euo pipefail
  rm -rf /home/agent/land && mkdir /home/agent/land && zstd -d | tar -xf - -C /home/agent/land
  git -C /home/agent/land config receive.shallowUpdate true
  git -C /home/agent/land config receive.denyCurrentBranch ignore
  git -C /home/agent/land checkout -q --detach -f refs/ci/base'
rm -rf "$clone"
vm_ssh "$vm" "echo '$HEAD_SHA' > /home/agent/land/.stateless-base-sha"

echo "stateless-base: precompiling release Cargo deps, lean-meta, and leapexport"
vm_ssh "$vm" 'set -euo pipefail
  . /home/agent/.remote-env
  cd /home/agent/land/leap
  CARGO_INCREMENTAL=0 cargo build --release -q
  (cd lean-meta && lake build -q)
  (cd ../bench/term-elab/export && lake build -q)
'

# Seed stock-path native .o objects into host ~/.cache/leap/native/objects so core-tests hits cache on native.sh.
# Boat snapshots drop ~/.cache, so these .o files will not bloat leap-ci-base.
echo "stateless-base: seeding stock-path native objects into host cache"
NATIVE_OBJECTS=$HOME/.cache/leap/native/objects
mkdir -p "$NATIVE_OBJECTS"
vm_ssh "$vm" 'set -euo pipefail
  . /home/agent/.remote-env
  mkdir -p /home/agent/.cache/leap/native/objects
  touch /tmp/native-marker
  cd /home/agent/land/leap
  ./native.sh target/release/leap-elab
  rm -rf target/release/native target/release/incremental
'
new_objs=$(mktemp)
vm_ssh "$vm" 'cd /home/agent/.cache/leap/native/objects && find . -maxdepth 1 -name "*.o" -newer /tmp/native-marker -printf "%f\n" || true' > "$new_objs"
if [ -s "$new_objs" ]; then
  echo "stateless-base: copying $(wc -l < "$new_objs") new stock-path native .o objects back to host"
  vm_rsync "$vm" -a --ignore-existing --files-from="$new_objs" "$vm:/home/agent/.cache/leap/native/objects/" "$NATIVE_OBJECTS/"
fi
rm -f "$new_objs"

# The pool's native objects of the last three days into the base, outside ~/.cache; base.native marks when.
touch "$STATE/base.native.tmp"
native_tar \( -atime -3 -o -mtime -3 \) | zstd -T4 -1 -q |
  vm_ssh_stream "$vm" 'mkdir -p /home/agent/leap-native && zstd -d -T4 | tar -xf - -C /home/agent/leap-native'
vm_ssh "$vm" 'set -euo pipefail
  . /home/agent/.remote-env
  rustup component remove rust-docs 2>/dev/null || true
  rm -rf /home/agent/.cache/leap /tmp/native-marker
  du -sh /home/agent /home/agent/land/leap/target
  echo "total files in /home/agent: $(find /home/agent -type f | wc -l)"
'

echo "stateless-base: saving snapshot $SNAP from $vm"
boat snapshot "$vm" "$SNAP" --json

mv "$STATE/base.native.tmp" "$STATE/base.native"
echo "$want" > "$STATE/base.key.tmp" && mv "$STATE/base.key.tmp" "$STATE/base.key"
echo "$HEAD_SHA" > "$STATE/base.sha.tmp" && mv "$STATE/base.sha.tmp" "$STATE/base.sha"
echo "stateless-base: saved $SNAP (key=$want, sha=${HEAD_SHA:0:12})"
exit $?
}
