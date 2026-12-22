#!/usr/bin/env bash
# Verify that `leap build` and `leap serve` (LSP) never write into a release distribution
# (neither adding files nor mutating mtimes) and succeed against a strictly read-only (`a-w`)
# distribution while persisting their sidecars (`snapshot-mirrors/*/views/*.bin`, parser caches,
# `native-slots/*.slots-*`) into the user's cache.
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
  if [ -d "$work/dist" ]; then
    find "$work/dist" ! -type l -exec chmod u+w {} + 2> /dev/null || true
  fi
  rm -rf "$work"
}
trap cleanup EXIT

export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
unset LEAP_BUILD_CACHE LEAP_RUN_CACHE_DIR LEAP_LEAN_PATH LEAN_PATH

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

# Populate programs/ (bundled snapshots, startup cache, helper programs, startup-files.bin)
# exactly as release/build.sh does.
mkdir -p "$work/bundle-home"
HOME="$work/bundle-home" LEAP_TOOLCHAIN="$dist/toolchain" \
  "$dist/bin/leap-elab" bundle-programs "$dist/programs" > "$work/bundle.log" 2>&1 \
  || { cat "$work/bundle.log" >&2; echo "readonly-dist: bundle-programs failed" >&2; exit 1; }
rm -f "$dist/toolchain/.readers.lock" "$dist/toolchain/.update.lock"
rm -f "$dist/bin/native/"*.slots-*

snapshot_dist() {
  python3 - "$dist" "$1" <<'PY'
import os, sys
root, out = sys.argv[1], sys.argv[2]
rows = []
for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
    dirnames.sort()
    filenames.sort()
    for name in dirnames + filenames:
        p = os.path.join(dirpath, name)
        rel = os.path.relpath(p, root)
        st = os.lstat(p)
        kind = "l" if os.path.islink(p) else ("d" if os.path.isdir(p) else "f")
        size = 0 if kind == "d" else st.st_size
        rows.append(f"{kind}\t{size}\t{st.st_mtime_ns}\t{rel}\n")
st = os.lstat(root)
rows.insert(0, f"d\t0\t{st.st_mtime_ns}\t.\n")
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
for k in ("LEAP_TOOLCHAIN", "LEAP_BUILD_CACHE", "LEAP_RUN_CACHE_DIR", "LEAP_LEAN_PATH", "LEAN_PATH"):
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

# 1. Writable distribution: build + LSP + second workspace must leave $dist byte- and mtime-identical.
make_workspace "$work/ws-rw"
mkdir -p "$work/home-rw"
(cd "$work/ws-rw" && env -u LEAP_TOOLCHAIN HOME="$work/home-rw" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" build --offline) > "$work/build-rw.log" 2>&1 \
  || { cat "$work/build-rw.log" >&2; echo "readonly-dist: writable build failed" >&2; exit 1; }
probe_lsp "$work/ws-rw" "$work/home-rw" "$work/lsp-rw.log" \
  || { cat "$work/lsp-rw.log" >&2; echo "readonly-dist: writable LSP failed" >&2; exit 1; }
check_sidecars "$work/home-rw" "writable"

make_workspace "$work/ws-rw2"
(cd "$work/ws-rw2" && env -u LEAP_TOOLCHAIN HOME="$work/home-rw" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" build --offline) > "$work/build-rw2.log" 2>&1 \
  || { cat "$work/build-rw2.log" >&2; echo "readonly-dist: second writable build failed" >&2; exit 1; }

snapshot_dist "$work/dist-after-rw.tsv"
if ! diff -u "$work/dist-before.tsv" "$work/dist-after-rw.tsv"; then
  echo "readonly-dist: distribution was modified during writable build/LSP" >&2
  exit 1
fi

# 2. Strictly read-only distribution: every non-symlink entry is a-w.
find "$dist" ! -type l -exec chmod a-w {} +
make_workspace "$work/ws-ro"
mkdir -p "$work/home-ro"
(cd "$work/ws-ro" && env -u LEAP_TOOLCHAIN HOME="$work/home-ro" LEAP_CACHE_URL=http://127.0.0.1:9 \
  "$dist/bin/leap" build --offline) > "$work/build-ro.log" 2>&1 \
  || { cat "$work/build-ro.log" >&2; echo "readonly-dist: read-only build failed" >&2; exit 1; }
probe_lsp "$work/ws-ro" "$work/home-ro" "$work/lsp-ro.log" \
  || { cat "$work/lsp-ro.log" >&2; echo "readonly-dist: read-only LSP failed" >&2; exit 1; }
check_sidecars "$work/home-ro" "read-only"

echo "readonly-dist: pass"
