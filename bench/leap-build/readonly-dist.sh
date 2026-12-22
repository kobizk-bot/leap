#!/usr/bin/env bash
# Verify that `leap build`, `leap lean`, and `leap serve` (LSP) never write into a release
# distribution (neither adding files nor mutating mtimes, including the linked toolchain
# artifacts store), succeed against a strictly read-only (`a-w`) distribution in both normal
# and isolated (`LEAP_RUN_CACHE_DIR` / read-only `$HOME/.cache/leap`) runs, bundle pre-warmed
# native slots under `programs/native-slots/`, never trust or write `native-slots/` or
# `native/toolchain/` in an isolated run cache, and build unbundled native variants into the
# user's cache (`native/toolchain/`).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=${LEAP_BIN:-$repo/leap/target/release/leap-elab}
if [ -n "${LEAP_TOOLCHAIN:-}" ]; then
  toolchain=$LEAP_TOOLCHAIN
else
  name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
  [[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
  toolchain=$scratch/deps/leap/$name
fi
[ -f "$toolchain/modules.txt" ] || { echo "readonly-dist: missing toolchain set $toolchain" >&2; exit 2; }
native_dir=$(dirname "$leap")/native
ls "$native_dir"/*.so > /dev/null 2>&1 || { echo "readonly-dist: missing native .so in $native_dir" >&2; exit 2; }

work=$(mktemp -d)
cleanup() {
  for d in "$work/dist" "$work/dist-unbundled" "$work/home-iso"; do
    if [ -d "$d" ]; then
      find "$d" ! -type l -exec chmod u+w {} + 2> /dev/null || true
    fi
  done
  rm -rf "$work"
}
trap cleanup EXIT

export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
unset LEAP_BUILD_CACHE LEAP_RUN_CACHE_DIR LEAP_LEAN_PATH LEAN_PATH LEAP_NATIVE

# Assemble a release-layout distribution in $work/dist without copying the 2 GB artifacts store.
dist=$work/dist
mkdir -p "$dist/bin/native" "$dist/toolchain" "$dist/elan/toolchains/$LEAN_ELAN"
cp "$leap" "$dist/bin/leap-elab"
for cmd in leap lean lake; do
  ln -s leap-elab "$dist/bin/$cmd"
done
cp "$native_dir"/*.so "$dist/bin/native/"
for entry in "$toolchain"/*; do
  base=$(basename "$entry")
  if [ "$base" = "artifacts" ]; then
    ln -s "$entry" "$dist/toolchain/artifacts"
  elif [ -d "$entry" ]; then
    cp -a "$entry" "$dist/toolchain/$base"
  elif [ -f "$entry" ]; then
    cp -a "$entry" "$dist/toolchain/$base"
  fi
done
rm -f "$dist/toolchain/.readers.lock" "$dist/toolchain/.update.lock"

# Populate programs/ (bundled snapshots, startup cache, helper programs, native-slots, startup-files.bin)
# exactly as release/build.sh does.
mkdir -p "$work/bundle-home"
HOME="$work/bundle-home" LEAP_TOOLCHAIN="$dist/toolchain" \
  "$dist/bin/leap-elab" bundle-programs "$dist/programs" > "$work/bundle.log" 2>&1 \
  || { cat "$work/bundle.log" >&2; echo "readonly-dist: bundle-programs failed" >&2; exit 1; }
rm -f "$dist/toolchain/.readers.lock" "$dist/toolchain/.update.lock"

# Verify bundle-programs populated programs/native-slots/ and wrote no sidecars into bin/native/.
bundled_slots=$(find "$dist/programs/native-slots" -name '*.slots-*' 2> /dev/null | wc -l)
[ "$bundled_slots" -gt 0 ] || { echo "readonly-dist: bundle-programs produced no programs/native-slots/*.slots-*" >&2; exit 1; }
stray_slots=$(find "$dist/bin/native" -name '*.slots-*' 2> /dev/null | wc -l)
[ "$stray_slots" -eq 0 ] || { echo "readonly-dist: bundle-programs left $stray_slots sidecars in bin/native" >&2; exit 1; }

# Snapshot $dist (non-symlink metadata) AND the linked toolchain/artifacts store target so any
# unexpected write or mtime mutation in either tree is caught.
snapshot_dist() {
  python3 - "$dist" "$toolchain/artifacts" "$1" <<'PY'
import os, sys
dist, artifacts, out = sys.argv[1], sys.argv[2], sys.argv[3]
rows = []
def walk_tree(root, prefix):
    st = os.lstat(root)
    rows.append(f"{prefix}\td\t0\t{st.st_mtime_ns}\t.\n")
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        dirnames.sort()
        filenames.sort()
        for name in dirnames + filenames:
            p = os.path.join(dirpath, name)
            rel = os.path.relpath(p, root)
            st = os.lstat(p)
            kind = "l" if os.path.islink(p) else ("d" if os.path.isdir(p) else "f")
            size = 0 if kind == "d" else st.st_size
            rows.append(f"{prefix}\t{kind}\t{size}\t{st.st_mtime_ns}\t{rel}\n")
walk_tree(dist, "dist")
walk_tree(artifacts, "artifacts")
open(out, "w").writelines(rows)
PY
}

make_workspace() {
  local ws=$1
  mkdir -p "$ws"
  printf '%s\n' "$LEAN_TOOLCHAIN" > "$ws/lean-toolchain"
  cat > "$ws/lakefile.toml" <<'TOML'
name = "rodist"
defaultTargets = ["RoDist"]

[[lean_lib]]
name = "RoDist"
TOML
  cat > "$ws/RoDist.lean" <<'LEAN'
import Lean

def roDistCheck (x : Nat) : Nat := x + 1
theorem roDistThm (x : Nat) : roDistCheck x = x + 1 := rfl
LEAN
}

probe_lsp() {
  local ws=$1 home=$2 log=$3
  HOME="$home" LEAP_CACHE_URL=http://127.0.0.1:9 \
    python3 - "$dist/bin/leap" "$ws" "$log" <<'PY'
import json, os, select, subprocess, sys, time
from pathlib import Path

leap_bin, ws, log_path = sys.argv[1], Path(sys.argv[2]), sys.argv[3]
file_path = ws / "RoDist.lean"
file_uri = file_path.as_uri()
file_text = file_path.read_text()

env = dict(os.environ)
for k in ("LEAP_TOOLCHAIN", "LEAP_BUILD_CACHE", "LEAP_RUN_CACHE_DIR", "LEAP_LEAN_PATH", "LEAN_PATH", "LEAP_NATIVE"):
    env.pop(k, None)

proc = subprocess.Popen(
    [leap_bin, "serve"],
    cwd=ws,
    env=env,
    stdin=subprocess.PIPE,
    stdout=subprocess.PIPE,
    stderr=open(log_path, "wb"),
)

def send(obj):
    body = json.dumps(obj).encode("utf-8")
    proc.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body)
    proc.stdin.flush()

rx = bytearray()
def recv(deadline):
    while True:
        idx = rx.find(b"\r\n\r\n")
        if idx != -1:
            hdr = rx[:idx].decode("ascii", "replace")
            cl = None
            for line in hdr.split("\r\n"):
                if line.lower().startswith("content-length:"):
                    cl = int(line.split(":", 1)[1].strip())
            if cl is not None and len(rx) >= idx + 4 + cl:
                payload = bytes(rx[idx + 4 : idx + 4 + cl])
                del rx[: idx + 4 + cl]
                return json.loads(payload)
        rem = deadline - time.time()
        if rem <= 0 or not select.select([proc.stdout], [], [], rem)[0]:
            return None
        chunk = os.read(proc.stdout.fileno(), 65536)
        if not chunk:
            return None
        rx.extend(chunk)

try:
    send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"processId": None, "rootUri": ws.as_uri(), "capabilities": {}}})
    deadline = time.time() + 180
    init_ok = False
    while (msg := recv(deadline)) is not None:
        if msg.get("id") == 1:
            init_ok = "result" in msg
            break
    assert init_ok, "LSP initialize failed"
    send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
    send({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {"textDocument": {"uri": file_uri, "languageId": "lean4", "version": 1, "text": file_text}},
    })
    done = False
    diags = []
    while (msg := recv(deadline)) is not None:
        m = msg.get("method")
        if m == "textDocument/publishDiagnostics" and msg.get("params", {}).get("uri") == file_uri:
            diags = msg["params"].get("diagnostics", [])
        elif m == "$/lean/fileProgress" and msg.get("params", {}).get("textDocument", {}).get("uri") == file_uri:
            if msg["params"].get("processing") == []:
                done = True
                break
    assert done, "LSP did not finish fileProgress"
    errors = [d for d in diags if d.get("severity", 1) == 1]
    assert not errors, f"LSP reported errors: {errors}"
    send({"jsonrpc": "2.0", "id": 2, "method": "shutdown", "params": None})
    recv(time.time() + 15)
    send({"jsonrpc": "2.0", "method": "exit", "params": None})
    proc.wait(timeout=15)
finally:
    if proc.poll() is None:
        proc.kill()
        proc.wait()
PY
}

check_sidecars() {
  local home=$1 label=$2
  local views slots
  views=$(find "$home/.cache/leap/snapshot-mirrors" -path '*/views/*.bin' 2> /dev/null | wc -l)
  slots=$(find "$home/.cache/leap/native-slots" -name '*.slots-*' 2> /dev/null | wc -l)
  [ "$views" -gt 0 ] || { echo "readonly-dist ($label): expected dependency views in $home/.cache/leap/snapshot-mirrors" >&2; exit 1; }
  [ "$slots" -gt 0 ] || { echo "readonly-dist ($label): expected native slot sidecar in $home/.cache/leap/native-slots" >&2; exit 1; }
}

snapshot_dist "$work/dist-before.tsv"

# 1. Writable distribution: build + lean + LSP + second workspace must leave $dist and toolchain/artifacts untouched.
make_workspace "$work/ws-rw"
mkdir -p "$work/home-rw"
(cd "$work/ws-rw" && env -u LEAP_TOOLCHAIN HOME="$work/home-rw" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" build --offline) > "$work/build-rw.log" 2>&1 \
  || { cat "$work/build-rw.log" >&2; echo "readonly-dist: writable build failed" >&2; exit 1; }
(cd "$work/ws-rw" && env -u LEAP_TOOLCHAIN HOME="$work/home-rw" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" lean --offline RoDist.lean) > "$work/lean-rw.log" 2>&1 \
  || { cat "$work/lean-rw.log" >&2; echo "readonly-dist: writable lean failed" >&2; exit 1; }
probe_lsp "$work/ws-rw" "$work/home-rw" "$work/lsp-rw.log" \
  || { cat "$work/lsp-rw.log" >&2; echo "readonly-dist: writable LSP failed" >&2; exit 1; }
check_sidecars "$work/home-rw" "writable"

make_workspace "$work/ws-rw2"
(cd "$work/ws-rw2" && env -u LEAP_TOOLCHAIN HOME="$work/home-rw" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" build --offline) > "$work/build-rw2.log" 2>&1 \
  || { cat "$work/build-rw2.log" >&2; echo "readonly-dist: second writable build failed" >&2; exit 1; }

snapshot_dist "$work/dist-after-rw.tsv"
if ! diff -u "$work/dist-before.tsv" "$work/dist-after-rw.tsv"; then
  echo "readonly-dist: distribution was modified during writable build/lean/LSP" >&2
  exit 1
fi

# 2. Strictly read-only distribution: every non-symlink entry is a-w.
find "$dist" ! -type l -exec chmod a-w {} +
make_workspace "$work/ws-ro"
mkdir -p "$work/home-ro"
(cd "$work/ws-ro" && env -u LEAP_TOOLCHAIN HOME="$work/home-ro" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" build --offline) > "$work/build-ro.log" 2>&1 \
  || { cat "$work/build-ro.log" >&2; echo "readonly-dist: read-only build failed" >&2; exit 1; }
(cd "$work/ws-ro" && env -u LEAP_TOOLCHAIN HOME="$work/home-ro" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" lean --offline RoDist.lean) > "$work/lean-ro.log" 2>&1 \
  || { cat "$work/lean-ro.log" >&2; echo "readonly-dist: read-only lean failed" >&2; exit 1; }
probe_lsp "$work/ws-ro" "$work/home-ro" "$work/lsp-ro.log" \
  || { cat "$work/lsp-ro.log" >&2; echo "readonly-dist: read-only LSP failed" >&2; exit 1; }
check_sidecars "$work/home-ro" "read-only"

# 3. Isolated verifier-sandbox run: read-only $HOME/.cache/leap + read-only $dist.
#    Must succeed with bundled native code, never write native-slots into .lake/leap/run-cache,
#    and refuse unbundled variants (e.g. LEAP_NATIVE=profile) instead of loading/building in the run cache.
mkdir -p "$work/home-iso/.cache/leap"
chmod -R a-w "$work/home-iso/.cache/leap"
make_workspace "$work/ws-iso"
(cd "$work/ws-iso" && env -u LEAP_TOOLCHAIN HOME="$work/home-iso" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" build --offline) > "$work/build-iso.log" 2>&1 \
  || { cat "$work/build-iso.log" >&2; echo "readonly-dist: isolated build failed" >&2; exit 1; }
(cd "$work/ws-iso" && env -u LEAP_TOOLCHAIN HOME="$work/home-iso" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" lean --offline RoDist.lean) > "$work/lean-iso.log" 2>&1 \
  || { cat "$work/lean-iso.log" >&2; echo "readonly-dist: isolated lean failed" >&2; exit 1; }
if [ -e "$work/ws-iso/.lake/leap/run-cache/native-slots" ]; then
  echo "readonly-dist: isolated run wrote native-slots into project-writable run cache" >&2
  exit 1
fi
if [ -e "$work/ws-iso/.lake/leap/run-cache/native/toolchain" ]; then
  echo "readonly-dist: isolated run wrote native/toolchain into project-writable run cache" >&2
  exit 1
fi
if (cd "$work/ws-iso" && env -u LEAP_TOOLCHAIN HOME="$work/home-iso" LEAP_CACHE_URL=http://127.0.0.1:9 \
    LEAP_NATIVE=profile "$dist/bin/leap" lean --offline RoDist.lean) > "$work/iso-profile.log" 2>&1; then
  echo "readonly-dist: isolated LEAP_NATIVE=profile unexpectedly succeeded without trusted library" >&2
  exit 1
fi
if ! grep -q "LEAP_NATIVE=off" "$work/iso-profile.log"; then
  cat "$work/iso-profile.log" >&2
  echo "readonly-dist: isolated LEAP_NATIVE=profile did not report LEAP_NATIVE=off hint" >&2
  exit 1
fi
(cd "$work/ws-iso" && env -u LEAP_TOOLCHAIN HOME="$work/home-iso" LEAP_CACHE_URL=http://127.0.0.1:9 \
  LEAP_NATIVE=off "$dist/bin/leap" lean --offline RoDist.lean) > "$work/iso-off.log" 2>&1 \
  || { cat "$work/iso-off.log" >&2; echo "readonly-dist: isolated LEAP_NATIVE=off failed" >&2; exit 1; }

# 4. Unbundled native variant in a normal run against a read-only distribution:
#    with an empty read-only bin/native/, `leap lean` builds the library via `native-env --cache`
#    into `$HOME/.cache/leap/native/toolchain/` without touching the distribution.
dist_unbundled=$work/dist-unbundled
mkdir -p "$dist_unbundled/bin/native"
cp "$leap" "$dist_unbundled/bin/leap-elab"
for cmd in leap lean lake; do
  ln -s leap-elab "$dist_unbundled/bin/$cmd"
done
ln -s "$dist/toolchain" "$dist_unbundled/toolchain"
ln -s "$dist/programs" "$dist_unbundled/programs"
ln -s "$dist/elan" "$dist_unbundled/elan"
find "$dist_unbundled" ! -type l -exec chmod a-w {} +

make_workspace "$work/ws-unbundled"
mkdir -p "$work/home-unbundled"
(cd "$work/ws-unbundled" && env -u LEAP_TOOLCHAIN HOME="$work/home-unbundled" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist_unbundled/bin/leap" lean --offline RoDist.lean) > "$work/lean-unbundled.log" 2>&1 \
  || { cat "$work/lean-unbundled.log" >&2; echo "readonly-dist: unbundled native-env --cache lean failed" >&2; exit 1; }
cached_libs=$(find "$work/home-unbundled/.cache/leap/native/toolchain" -name '*.so' 2> /dev/null | wc -l)
[ "$cached_libs" -gt 0 ] || { echo "readonly-dist: expected cached toolchain .so in native/toolchain/" >&2; exit 1; }
unbundled_bin_libs=$(find "$dist_unbundled/bin/native" -mindepth 1 2> /dev/null | wc -l)
[ "$unbundled_bin_libs" -eq 0 ] || { echo "readonly-dist: unbundled dist bin/native/ was written to" >&2; exit 1; }

# Also verify an isolated run against $dist_unbundled refuses a planted run-cache native/toolchain/*.so
# and only succeeds when the library is in the immutable base cache ($HOME/.cache/leap/native/toolchain/).
cached_so=$(find "$work/home-unbundled/.cache/leap/native/toolchain" -name '*.so' | head -n 1)
cached_so_name=$(basename "$cached_so")
iso_run_cache=$(realpath "$work/ws-iso")/.lake/leap/run-cache
mkdir -p "$iso_run_cache/native/toolchain"
cp "$cached_so" "$iso_run_cache/native/toolchain/$cached_so_name"
if (cd "$work/ws-iso" && env -u LEAP_TOOLCHAIN HOME="$work/home-iso" \
    LEAP_RUN_CACHE_DIR="$iso_run_cache" LEAP_CACHE_URL=http://127.0.0.1:9 \
    "$dist_unbundled/bin/leap" lean --offline RoDist.lean) > "$work/iso-planted.log" 2>&1; then
  echo "readonly-dist: isolated run loaded a planted .so from LEAP_RUN_CACHE_DIR/native/toolchain" >&2
  exit 1
fi
if ! grep -q "LEAP_NATIVE=off" "$work/iso-planted.log"; then
  cat "$work/iso-planted.log" >&2
  echo "readonly-dist: isolated planted-.so failure did not report LEAP_NATIVE=off hint" >&2
  exit 1
fi
chmod -R u+w "$work/home-iso/.cache/leap"
mkdir -p "$work/home-iso/.cache/leap/native/toolchain"
cp "$cached_so" "$work/home-iso/.cache/leap/native/toolchain/$cached_so_name"
chmod -R a-w "$work/home-iso/.cache/leap"
(cd "$work/ws-iso" && env -u LEAP_TOOLCHAIN HOME="$work/home-iso" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist_unbundled/bin/leap" lean --offline RoDist.lean) > "$work/iso-trusted.log" 2>&1 \
  || { cat "$work/iso-trusted.log" >&2; echo "readonly-dist: isolated run failed to load trusted base-cache native/toolchain .so" >&2; exit 1; }

# Restore permissions on $dist only after checking that the linked artifacts store stayed untouched.
python3 - "$toolchain/artifacts" "$work/artifacts-after.tsv" <<'PY'
import os, sys
artifacts, out = sys.argv[1], sys.argv[2]
rows = []
st = os.lstat(artifacts)
rows.append(f"artifacts\td\t0\t{st.st_mtime_ns}\t.\n")
for dirpath, dirnames, filenames in os.walk(artifacts, followlinks=False):
    dirnames.sort()
    filenames.sort()
    for name in dirnames + filenames:
        p = os.path.join(dirpath, name)
        rel = os.path.relpath(p, artifacts)
        st = os.lstat(p)
        kind = "l" if os.path.islink(p) else ("d" if os.path.isdir(p) else "f")
        size = 0 if kind == "d" else st.st_size
        rows.append(f"artifacts\t{kind}\t{size}\t{st.st_mtime_ns}\t{rel}\n")
open(out, "w").writelines(rows)
PY
grep '^artifacts	' "$work/dist-before.tsv" > "$work/artifacts-before.tsv"
if ! diff -u "$work/artifacts-before.tsv" "$work/artifacts-after.tsv"; then
  echo "readonly-dist: toolchain/artifacts store was modified during read-only/isolated runs" >&2
  exit 1
fi

echo "readonly-dist: pass"
