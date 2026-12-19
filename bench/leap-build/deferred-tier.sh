#!/usr/bin/env bash
# deferred-tier.sh: the leap cache's deferred tier end to end (leap/src/build/partial.rs). A producer builds a
# workspace whose dependency is a git package and packs it (`leap cache pack`); a range-answering server serves the
# archive and its deferred pack (deferred-tier/serve.py). Each consumer, in a home of its own on the checkout's toolchain
# set (deps/leap/NAME, NAME what `leapmeta-key.py dir HEAD` names), downloads it (`leap cache get`), which leaves the
# dependency's artifacts partial, and builds the workspace:
# - over the shipped kernel image, with the server down: the build fetches nothing, and the artifacts stay partial;
# - without the image, with the server down, then up: the kernel replays the dependencies' sections, which a cache
#   failure ends the build on, then completes;
# - with a coverage gap, another dependency package built here over the downloaded one, with the server down, then up:
#   the build of the dependency set restores the downloaded modules into a kernel of its own, which reads their
#   sections, which a cache failure ends the build on, then completes;
# - reading a dependency's theorem proof, with the server down, serving corrupt suffixes, then up: a cache failure ends
#   the build, which names the module, the theorem and `leap cache get --full`, publishes nothing of the module and
#   stands in no stock module for it; then the build completes the artifact;
# - reading the proof under --offline and --no-cache with the server up: a cache failure, and no request reaches the
#   server; once the artifact is completed here, the same build under --offline succeeds;
# - in the language server, the same proof with the server down, then up, beside a file that needs no deferred part:
#   the proof's file reports the cache failure, the other none.
# It passes when each does.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$repo/leap/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/leapmeta-key.py dir HEAD)
toolchain=$scratch/deps/leap/$name
[ -s "$toolchain/format" ] || { echo "deferred-tier: no artifact toolchain set $toolchain" >&2; exit 2; }
work=$(mktemp -d)
server=
cleanup() { [ -z "$server" ] || kill "$server" 2> /dev/null || true; rm -rf "$work"; }
trap cleanup EXIT
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan} RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup} CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
unset LEAP_BUILD_CACHE LEAN_PATH LEAP_LEAN_PATH LEAP_TOOLCHAIN
fail() { echo "deferred-tier: $*" >&2; exit 1; }
# home DIR: a fresh home on the toolchain set.
home() {
  mkdir -p "$1/.cache/leap/toolchains"
  ln -s "$toolchain" "$1/.cache/leap/toolchains/$LEAN_ELAN"
}
leap() { (exec -a leap "$leap" "$@"); }
# serve [corrupt]: (re)start the server of the packed archive, at the port it had first: the records of the partial
# artifacts name their suffixes' URL. LEAP_CACHE_URL names it.
port=0
serve() {
  stop
  rm -f "$work/ready"
  python3 -B "$here/deferred-tier/serve.py" "$work/served" "$port" "$work/ready" "$work/requests" "$@" & server=$!
  until [ -s "$work/ready" ]; do sleep 0.1; done
  port=$(cat "$work/ready")
  export LEAP_CACHE_URL=http://127.0.0.1:$port
}
stop() { [ -z "$server" ] || { kill "$server"; wait "$server" 2> /dev/null || true; server=; }; }

# The dependency, a git package: a theorem whose proof only reading its value needs, and a definition.
mkdir -p "$work/dep/Dep"
cat > "$work/dep/lakefile.lean" <<'LEAN'
import Lake
open Lake DSL

package dep

lean_lib Dep
LEAN
printf 'def Dep.val : Nat := 41\n\ntheorem Dep.val_pos : 0 < Dep.val := by decide\n' > "$work/dep/Dep/Basic.lean"
printf 'import Dep.Basic\n\ntheorem Dep.thm : Dep.val + 1 = 42 := by decide\n' > "$work/dep/Dep.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/dep/"
git -C "$work/dep" init -q -b main
git -C "$work/dep" add -A
git -C "$work/dep" -c user.name=t -c user.email=t@t commit -qm dep
# The workspace: Root states a theorem about Dep's definition, which no compiler reads (compiling a definition that
# calls Dep's reads Dep's cold entries); Proof prints Dep.thm, its proof with it.
mkdir -p "$work/ws"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/ws/"
printf 'import Lake\nopen Lake DSL\n\npackage ws\n\nrequire dep from git "%s" @ "main"\n\nlean_lib Root\nlean_lib Proof\n' "$work/dep" > "$work/ws/lakefile.lean"
# Root, the default target, gives `cache get` the dependency modules it looks for in the user's cache.
sed -i 's/^lean_lib Root$/@[default_target]\nlean_lib Root/' "$work/ws/lakefile.lean"
printf 'import Dep\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > "$work/ws/Root.lean"
printf 'import Dep\n\n#print Dep.thm\n' > "$work/ws/Proof.lean"

# The producer: builds the workspace and packs its dependency.
export HOME=$work/producer
home "$HOME"
cp -r "$work/ws" "$work/producer-ws"
cd "$work/producer-ws"
(exec -a lake "$leap" update) > "$work/update.log" 2>&1 || { cat "$work/update.log" >&2; fail "lake update failed"; }
leap build Root Proof > "$work/producer.log" 2>&1 || { cat "$work/producer.log" >&2; fail "the producer's build failed"; }
# Two modules built again over the dependency set the first build made: this build makes the set's snapshot and kernel
# image, which the archive ships.
printf '\ntheorem Root.again : Dep.val = 41 := Root.val\n' >> Root.lean
printf '\n#check Dep.thm\n' >> Proof.lean
leap build Root Proof > "$work/producer-again.log" 2>&1 || { cat "$work/producer-again.log" >&2; fail "the producer's second build failed"; }
cp "$work/ws/Root.lean" "$work/ws/Proof.lean" .
leap cache pack "$work/served" > "$work/pack.log" 2>&1 || { cat "$work/pack.log" >&2; fail "leap cache pack failed"; }
grep -q "with the set's snapshot and kernel image" "$work/pack.log" || { cat "$work/pack.log" >&2; fail "the archive has no kernel image"; }

# consumer NAME: a fresh home and copy of the workspace, its dependency downloaded partial; HOME and the working
# directory its.
consumer() {
  export HOME=$work/$1
  home "$HOME"
  cp -r "$work/producer-ws" "$work/$1-ws"
  rm -rf "$work/$1-ws/.lake/leap" "$work/$1-ws/.lake/build"
  cd "$work/$1-ws"
  serve
  leap cache get > "$work/$1-get.log" 2>&1 || { cat "$work/$1-get.log" >&2; fail "$1: leap cache get failed"; }
  ls "$HOME/.cache/leap/partial/"*.json > /dev/null 2>&1 || fail "$1: leap cache get left no partial artifact"
}
# partial: how many of the downloaded artifacts are still partial.
partial() {
  python3 - "$HOME/.cache/leap" <<'PY'
import json, os, sys
cache = sys.argv[1]
d = os.path.join(cache, 'partial')
files = [(os.path.join(cache, 'artifacts', f[:-5] + '.oleap'), os.path.join(d, f)) for f in os.listdir(d) if f.endswith('.json')]
print(sum(os.path.getsize(a) == json.load(open(r))['cut'] for a, r in files if os.path.exists(a)))
PY
}
# set_links_partial: how many links of the downloaded artifacts in the user cache's dependency sets are partial.
set_links_partial() {
  python3 - "$HOME/.cache/leap" <<'PY'
import json, os, sys
cache = sys.argv[1]
cuts = {f[:-5]: json.load(open(os.path.join(cache, 'partial', f)))['cut'] for f in os.listdir(os.path.join(cache, 'partial')) if f.endswith('.json')}
n = 0
for root, _, names in os.walk(os.path.join(cache, 'sets')):
    for name in names:
        if name.endswith('.oleap') and name[:-6] in cuts and os.path.getsize(os.path.join(root, name)) == cuts[name[:-6]]:
            n += 1
print(n)
PY
}
# cache_failure LOG WHAT: LOG reports a cache failure naming WHAT and the remedy.
cache_failure() {
  grep -q "the leap cache: " "$1" || { cat "$1" >&2; fail "no cache failure in $1"; }
  grep "the leap cache: " "$1" | grep -q -- "$2" || { cat "$1" >&2; fail "the cache failure in $1 does not name $2"; }
  grep "the leap cache: " "$1" | grep -q -- "leap cache get --full" || { cat "$1" >&2; fail "the cache failure in $1 does not name leap cache get --full"; }
}

# 1. The shipped image: a build that reads no proof fetches nothing.
consumer image
before=$(partial)
stop
leap build Root > "$work/image.log" 2>&1 || { cat "$work/image.log" >&2; fail "image: the build over the shipped image failed with the server down"; }
[ "$(partial)" = "$before" ] || fail "image: the build completed artifacts ($before partial before, $(partial) after)"

# 2. No image: the kernel replays the dependencies' sections.
consumer noimage
find "$HOME/.cache/leap/snapshots" -maxdepth 1 -name '*image*' -exec rm -rf {} +
stop
status=0; leap build Root > "$work/noimage-down.log" 2>&1 || status=$?
[ "$status" = 76 ] || { cat "$work/noimage-down.log" >&2; fail "noimage: the build without the image and the server ended with $status, not 76"; }
cache_failure "$work/noimage-down.log" "module Dep"
serve
leap build Root > "$work/noimage-up.log" 2>&1 || { cat "$work/noimage-up.log" >&2; fail "noimage: the build without the image failed with the server up"; }

# 3. A coverage gap: a second dependency, built here, after the downloaded one.
mkdir -p "$work/dep2"
printf 'import Lake\nopen Lake DSL\n\npackage dep2\n\nrequire dep from git "%s" @ "main"\n\nlean_lib Dep2\n' "$work/dep" > "$work/dep2/lakefile.lean"
printf 'import Dep\n\ntheorem Dep2.val : Dep.val + 1 = 42 := rfl\n' > "$work/dep2/Dep2.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/dep2/"
git -C "$work/dep2" init -q -b main
git -C "$work/dep2" add -A
git -C "$work/dep2" -c user.name=t -c user.email=t@t commit -qm dep2
consumer gap
printf '\nrequire dep2 from git "%s" @ "main"\n' "$work/dep2" >> lakefile.lean
printf 'import Dep2\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > Root.lean
(exec -a lake "$leap" update) > "$work/gap-update.log" 2>&1 || { cat "$work/gap-update.log" >&2; fail "gap: lake update failed"; }
stop
status=0; leap build Root > "$work/gap-down.log" 2>&1 || status=$?
[ "$status" = 76 ] || { cat "$work/gap-down.log" >&2; fail "gap: the build with a coverage gap and without the server ended with $status, not 76"; }
cache_failure "$work/gap-down.log" "module Dep"
serve
leap build Root > "$work/gap-up.log" 2>&1 || { cat "$work/gap-up.log" >&2; fail "gap: the build with a coverage gap failed with the server up"; }

# 3b. `get --full` before the first build, with a coverage gap and an unrelated record: the downloaded artifacts
# complete, no set holds a link of their prefixes, and the build needs the server no more. Under --offline or
# --no-cache, `cache get` is refused.
consumer full
printf '\nrequire dep2 from git "%s" @ "main"\n' "$work/dep2" >> lakefile.lean
printf 'import Dep2\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > Root.lean
(exec -a lake "$leap" update) > "$work/full-update.log" 2>&1 || { cat "$work/full-update.log" >&2; fail "full: lake update failed"; }
printf '{"cut":5,"prefix":"","suffix":"","deferred":{"url":"http://127.0.0.1:1/stale","frameAt":0,"frame":1,"offset":0,"len":1},"coldExts":null}' \
  > "$HOME/.cache/leap/partial/$(printf '%064d' 0).json"
for flag in --offline --no-cache; do
  ! leap $flag cache get --full > "$work/full$flag.log" 2>&1 || fail "full: leap $flag cache get --full did not fail"
  grep -q "forbid" "$work/full$flag.log" || { cat "$work/full$flag.log" >&2; fail "full: leap $flag cache get --full is no usage error"; }
done
leap cache get --full > "$work/full.log" 2>&1 || { cat "$work/full.log" >&2; fail "full: leap cache get --full failed"; }
[ "$(partial)" = 0 ] || fail "full: $(partial) artifacts still partial after --full"
[ "$(set_links_partial)" = 0 ] || fail "full: a dependency set links a prefix after --full"
stop
leap build Root > "$work/full-build.log" 2>&1 || { cat "$work/full-build.log" >&2; fail "full: the build after --full failed with the server down"; }
[ "$(set_links_partial)" = 0 ] || fail "full: a dependency set links a prefix after the build"

# 4. A proof read: down, corrupt, up.
consumer proof
stop
status=0; leap build Proof > "$work/proof-down.log" 2>&1 || status=$?
[ "$status" = 76 ] || { cat "$work/proof-down.log" >&2; fail "proof: the build reading a proof with the server down ended with $status, not 76"; }
cache_failure "$work/proof-down.log" "theorem Dep.thm"
! grep -q "stand-in\|stock stand-in" "$work/proof-down.log" || { cat "$work/proof-down.log" >&2; fail "proof: a stand-in for the module"; }
! ls .lake/leap/build/Proof.* > /dev/null 2>&1 || fail "proof: the failed module's outputs published"
serve corrupt
status=0; leap build Proof > "$work/proof-corrupt.log" 2>&1 || status=$?
[ "$status" = 76 ] || { cat "$work/proof-corrupt.log" >&2; fail "proof: the build reading a corrupt suffix ended with $status, not 76"; }
cache_failure "$work/proof-corrupt.log" "theorem Dep.thm"
serve
leap build Proof > "$work/proof-up.log" 2>&1 || { cat "$work/proof-up.log" >&2; fail "proof: the build reading a proof failed with the server up"; }

# 4b. `get --full` after a get that admitted the archive and ended before its marker: the cache's hits are completed,
# and a build reading the proof then needs no server.
consumer interrupted
rm "$HOME/.cache/leap/downloads/"[0-9a-f]*[0-9a-f]
leap cache get --full > "$work/interrupted.log" 2>&1 || { cat "$work/interrupted.log" >&2; fail "interrupted: leap cache get --full failed"; }
[ "$(partial)" = 0 ] || { cat "$work/interrupted.log" >&2; fail "interrupted: $(partial) artifacts still partial after --full"; }
stop
leap build --offline Proof > "$work/interrupted-build.log" 2>&1 || { cat "$work/interrupted-build.log" >&2; fail "interrupted: the build reading a proof failed offline after --full"; }

# 5. --offline and --no-cache: no request, however reachable the server; a completed artifact serves.
consumer offline
requests() { wc -l < "$work/requests"; }
for flag in --offline --no-cache; do
  before=$(requests)
  status=0; leap build $flag Proof > "$work/offline$flag.log" 2>&1 || status=$?
  [ "$status" = 76 ] || { cat "$work/offline$flag.log" >&2; fail "offline: the build under $flag reading a proof ended with $status, not 76"; }
  cache_failure "$work/offline$flag.log" "theorem Dep.thm"
  [ "$(requests)" = "$before" ] || fail "offline: the build under $flag sent $(( $(requests) - before )) requests to the server"
done
leap build Proof > "$work/offline-up.log" 2>&1 || { cat "$work/offline-up.log" >&2; fail "offline: the build reading a proof failed with the server up"; }
printf '\n#print Dep.thm\n' >> Proof.lean
before=$(requests)
leap build --offline Proof > "$work/offline-local.log" 2>&1 || { cat "$work/offline-local.log" >&2; fail "offline: the build under --offline over a completed artifact failed"; }
[ "$(requests)" = "$before" ] || fail "offline: the build under --offline over a completed artifact sent requests"

# 6. The language server: the same proof, down, then up, beside a file that needs no deferred part.
consumer editor
stop
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Proof.lean Root.lean > "$work/editor-down.log" 2>&1 || true
grep "^Proof.lean: " "$work/editor-down.log" > "$work/editor-down-proof.log" || true
cache_failure "$work/editor-down-proof.log" "leap cache"
! grep -q "^Root.lean: .*the leap cache: " "$work/editor-down.log" || { cat "$work/editor-down.log" >&2; fail "editor: the file needing no deferred part reports a cache failure"; }
serve
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Proof.lean > "$work/editor-up.log" 2>&1 || true
! grep -q "the leap cache: " "$work/editor-up.log" || { cat "$work/editor-up.log" >&2; fail "editor: a cache failure with the server up"; }
# 7. The language server's template loads a partial set without its kernel image, with the server down: the kernel
# replays the dependencies' sections, and the file reports the template's cache failure.
consumer editor-noimage
find "$HOME/.cache/leap/snapshots" -maxdepth 1 -name '*image*' -exec rm -rf {} +
stop
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Root.lean > "$work/editor-noimage.log" 2>&1 || true
cache_failure "$work/editor-noimage.log" "module Dep"
echo "deferred-tier: pass"
