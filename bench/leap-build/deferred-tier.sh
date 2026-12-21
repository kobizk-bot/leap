#!/usr/bin/env bash
# deferred-tier.sh: the leap cache's deferred tier end to end (leap/src/build/partial.rs). A producer builds a
# workspace whose dependency is a git package, itself on another git package, and packs each (`leap cache pack`): a
# manifest per package with a pack of its artifacts, and the dependency set's snapshot and kernel image, each in a pack
# that the manifest of the package that depends on the other alone names; a range-answering server serves the manifests, the
# packs and their deferred packs (deferred-tier/serve.py). Each consumer, in a home of its own on the checkout's toolchain
# set (deps/leap/NAME, NAME what `leapmeta-key.py dir HEAD` names), downloads it (`leap cache get`), which leaves the
# dependency's artifacts partial, and builds the workspace. A deferred part the build cannot have (the server down or
# serving corrupt suffixes, --offline, --no-cache) evicts its partial artifact, whose module then builds from source,
# as it would without the cache: each such build succeeds, with an online build's messages.
# - over the shipped kernel image, with the server down: the build fetches nothing, and the artifacts stay partial;
# - without the image, with the server down: the kernel replays the dependencies' sections, and their modules build
#   from source;
# - with a coverage gap, another dependency package built here over the downloaded one, with the server down;
# - `get --full` before a first build, with a coverage gap, and after a get that ended before its marker;
# - reading a dependency's theorem proof, with the server down, serving corrupt suffixes, under --offline and
#   --no-cache (no request reaching the server), and up;
# - compiling a definition against a dependency's, which reads its cold entries, with the server down;
# - in the language server, the proof with the server down beside a file that needs no deferred part, and a partial
#   set without its kernel image;
# - a build that succeeds online, whose background completion (`leap cache complete`) completes the artifacts after it.
# - a baseline (`leap cache get --baseline=ID`): the dependencies as a published producer built them, the workspace's
#   dependency set as it is, offline too, refused when it or the workspace's inputs are not those it is of.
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
# The homes beside the toolchain set, on its filesystem: each dependency set a build places there links the set's
# artifacts, which another filesystem would copy (2 GB a set).
work=$(mktemp -d "$scratch/.deferred-tier.XXXXXX")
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

# The dependency's own dependency, a git package with a definition.
mkdir -p "$work/base"
printf 'import Lake\nopen Lake DSL\n\npackage base\n\nlean_lib Base\n' > "$work/base/lakefile.lean"
printf 'def Base.one : Nat := 1\n' > "$work/base/Base.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/base/"
git -C "$work/base" init -q -b main
git -C "$work/base" add -A
git -C "$work/base" -c user.name=t -c user.email=t@t commit -qm base
# A git package Dep requires and nothing imports, as Mathlib requires Cli: Dep's closure holds more than the workspace's
# dependency set, and Dep's archive still brings what a build derives from that set.
mkdir -p "$work/extra"
printf 'import Lake\nopen Lake DSL\n\npackage extra\n\nlean_lib Extra\n' > "$work/extra/lakefile.lean"
printf 'def Extra.zero : Nat := 0\n' > "$work/extra/Extra.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/extra/"
git -C "$work/extra" init -q -b main
git -C "$work/extra" add -A
git -C "$work/extra" -c user.name=t -c user.email=t@t commit -qm extra
# The dependency, a git package on Base: a theorem whose proof only reading its value needs, and a definition.
mkdir -p "$work/dep/Dep"
# Dep's modules take a native library, an empty archive as a stub extern_lib makes: their keys take its fingerprint.
printf 'import Lake\nopen Lake DSL\n\npackage dep\n\nrequire base from git "%s" @ "main"\nrequire extra from git "%s" @ "main"\n\nlean_lib Dep\n\nextern_lib depnative pkg :=\n  buildStaticLib (pkg.staticLibDir / nameToStaticLib "depnative") #[]\n' "$work/base" "$work/extra" > "$work/dep/lakefile.lean"
printf 'import Base\n\ndef Dep.val : Nat := 40 + Base.one\n\ntheorem Dep.val_pos : 0 < Dep.val := by decide\n' > "$work/dep/Dep/Basic.lean"
printf 'import Dep.Basic\n\ntheorem Dep.thm : Dep.val + 1 = 42 := by decide\n' > "$work/dep/Dep.lean"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/dep/"
(export HOME=$work/dep-home; home "$HOME"; cd "$work/dep" && exec -a lake "$leap" update) > "$work/dep-update.log" 2>&1 ||
  { cat "$work/dep-update.log" >&2; fail "lake update of dep failed"; }
rm -rf "$work/dep/.lake"
git -C "$work/dep" init -q -b main
git -C "$work/dep" add -A
git -C "$work/dep" -c user.name=t -c user.email=t@t commit -qm dep
# The workspace: Root states a theorem about Dep's definition, which no compiler reads (compiling a definition that
# calls Dep's reads Dep's cold entries); Proof prints Dep.thm, its proof with it.
mkdir -p "$work/ws"
cp "$repo/bench/leap-build/root/lean-toolchain" "$work/ws/"
printf 'import Lake\nopen Lake DSL\n\npackage ws\n\nrequire dep from git "%s" @ "main"\n\nlean_lib Root\nlean_lib Proof\nlean_lib Compiled\n' "$work/dep" > "$work/ws/lakefile.lean"
# Root, the default target, gives `cache get` the dependency modules it looks for in the user's cache.
sed -i 's/^lean_lib Root$/@[default_target]\nlean_lib Root/' "$work/ws/lakefile.lean"
printf 'import Dep\n\ntheorem Root.val : Dep.val = 41 := rfl\n' > "$work/ws/Root.lean"
printf 'import Dep\n\n#print Dep.thm\n' > "$work/ws/Proof.lean"
printf 'import Dep\n\ndef Compiled.val : Nat := Dep.val + 1\n\n#eval Compiled.val\n' > "$work/ws/Compiled.lean"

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
for p in dep base; do
  leap cache pack "$work/served" $p >> "$work/pack.log" 2>&1 || { cat "$work/pack.log" >&2; fail "leap cache pack of $p failed"; }
done
grep -q "^packed dep .*with the set's snapshot and kernel image" "$work/pack.log" || { cat "$work/pack.log" >&2; fail "dep's archive has no kernel image"; }
grep -q "^packed base (1 modules, [0-9]* MB)" "$work/pack.log" || { cat "$work/pack.log" >&2; fail "base's archive does not hold base alone, without the set's derived files"; }
[ "$(find "$work/served" -path '*/manifests/*.json.zst' | wc -l)" = 2 ] || { find "$work/served" >&2; fail "not a manifest per package"; }
# Packed again, the same files make the same pack.
leap cache pack "$work/served-again" base > "$work/pack-again.log" 2>&1 || { cat "$work/pack-again.log" >&2; fail "leap cache pack of base again failed"; }
for f in $(cd "$work/served-again" && find . -path '*/packs/*.tar.zst'); do
  [ -e "$work/served/$f" ] || fail "base's pack is not the same packed again"
done

# consumer NAME: a fresh home and copy of the workspace, its dependency downloaded partial; HOME and the working
# directory its. The previous consumer's home and workspace go, each about 2 GB of what its builds derived.
# settle: the background completion that a build of the current consumer started (`leap cache complete`, its pid in
# .lake/leap/completion.pid) has ended, so that it sends no request while another consumer counts them.
settle() {
  [ -e .lake/leap/completion.pid ] || return 0
  local pid; pid=$(cat .lake/leap/completion.pid)
  while kill -0 "$pid" 2> /dev/null; do sleep 0.2; done
}
consumer=
consumer() {
  [ ! -d .lake/leap ] || settle
  cd "$work"
  # A language server's worker may still be writing the previous home's cache: what it keeps goes with $work.
  [ -z "$consumer" ] || rm -rf "$work/$consumer" "$work/$consumer-ws" 2> /dev/null || true
  consumer=$1
  export HOME=$work/$1
  home "$HOME"
  # The workspace's sources and packages, without the producer's builds (its dependency set holds the toolchain's).
  mkdir "$work/$1-ws"
  tar -C "$work/producer-ws" --exclude=./.lake/leap --exclude=./.lake/build -cf - . | tar -C "$work/$1-ws" -xf -
  cd "$work/$1-ws"
  serve
  leap cache get > "$work/$1-get.log" 2>&1 || { cat "$work/$1-get.log" >&2; fail "$1: leap cache get failed"; }
  for p in dep base; do
    grep -q "^downloaded $p " "$work/$1-get.log" || { cat "$work/$1-get.log" >&2; fail "$1: leap cache get did not download $p"; }
  done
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
# no_cache_failure LOG: LOG reports no cache failure.
no_cache_failure() {
  ! grep -q "error: the leap cache: \|is not complete here" "$1" || { cat "$1" >&2; fail "$1 reports a cache failure"; }
}
# rebuilt LOG WHAT: LOG tells of an evicted artifact of WHAT, which builds from source, and of no cache failure.
rebuilt() {
  grep "the leap cache: " "$1" | grep -q -- "$2.*building it from source" || { cat "$1" >&2; fail "$1 tells of no artifact of $2 building from source"; }
  no_cache_failure "$1"
}
# messages LOG FILE: the Lean messages LOG has of FILE.
messages() { grep -o "^\(info\|warning\|error\): $2:.*" "$1" || true; }
# same_messages LOG REFERENCE FILE: LOG has the Lean messages of FILE that REFERENCE, an online build's, has.
same_messages() {
  [ -n "$(messages "$2" "$3")" ] || { cat "$2" >&2; fail "$2 has no message of $3"; }
  diff <(messages "$1" "$3") <(messages "$2" "$3") >&2 || fail "$1 has other messages of $3 than the online build's $2"
}
# reproduced: how many evicted artifacts a source build made again, whole at their place: longer than their records'
# cut.
reproduced() {
  python3 - "$HOME/.cache/leap" <<'PY'
import json, os, sys
cache = sys.argv[1]
log = os.path.join(cache, 'partial', 'evictions')
hashes = set(open(log).read().split()) if os.path.exists(log) else set()
def whole(h):
    path = os.path.join(cache, 'artifacts', h + '.oleap')
    cut = json.load(open(os.path.join(cache, 'partial', h + '.json')))['cut']
    return os.path.exists(path) and os.path.getsize(path) > cut
print(f'{sum(whole(h) for h in hashes)} of {len(hashes)}')
PY
}

# 1. The shipped image: a build that reads no proof fetches nothing. The snapshot came with the visibility cache the
# producer's build added to it and its parser import plan, which this build reads rather than makes.
consumer image
ls "$HOME"/.cache/leap/snapshots/*/module-visibility.bin > /dev/null 2>&1 || fail "image: the get installed the snapshot without its visibility cache"
ls "$HOME"/.cache/leap/snapshots/*/parser-plan-*.bin > /dev/null 2>&1 || fail "image: the get installed the snapshot without its parser import plan"
before=$(partial)
stop
leap build Root > "$work/image.log" 2>&1 || { cat "$work/image.log" >&2; fail "image: the build over the shipped image failed with the server down"; }
[ "$(partial)" = "$before" ] || fail "image: the build completed artifacts ($before partial before, $(partial) after)"
no_cache_failure "$work/image.log"

# 1b. A top package a get took without what its build derived from the dependency set (as for another workspace, of
# which it was not the top package): with every module in the cache, a get downloads the derived files alone.
settle
serve
rm -rf "$HOME/.cache/leap/snapshots" "$HOME/.cache/leap/startup" "$HOME"/.cache/leap/downloads/*.derived
leap cache get > "$work/image-again-get.log" 2>&1 || { cat "$work/image-again-get.log" >&2; fail "image: leap cache get again failed"; }
grep -q "^downloaded what a build derived from dep's dependency set" "$work/image-again-get.log" \
  || { cat "$work/image-again-get.log" >&2; fail "image: a get with every module cached did not bring the missing derived files"; }
! grep -q "^downloaded dep \|^downloaded base " "$work/image-again-get.log" || { cat "$work/image-again-get.log" >&2; fail "image: a get with every module cached downloaded a package again"; }
leap cache get > "$work/image-third-get.log" 2>&1 || fail "image: a third leap cache get failed"
! grep -q "^downloaded" "$work/image-third-get.log" || { cat "$work/image-third-get.log" >&2; fail "image: a get with everything cached downloaded"; }
# 1c. Derived files the cache let go since a get took them: the next get takes them again.
rm -rf "$HOME/.cache/leap/snapshots"
leap cache get > "$work/image-evicted-get.log" 2>&1 || { cat "$work/image-evicted-get.log" >&2; fail "image: leap cache get after the snapshots went failed"; }
grep -q "^downloaded what a build derived from dep's dependency set" "$work/image-evicted-get.log" \
  || { cat "$work/image-evicted-get.log" >&2; fail "image: a get did not bring the derived files the cache let go"; }

# 1d. A snapshot that is not the one a build writes, the rest of the derived files good: a snapshot without nodes.bin,
# its seal listing it no more, and one with a module-visibility.bin (the visibility cache a process adds to its snapshot
# after its seal, which the pack carries) of junk, its seal not listing it and listing it, and one of a visibility cache
# that decodes but is of other modules than the set's. A get installs the image and not the snapshot, and records nothing as
# had; the build makes the snapshot itself.
# tamper HOW: dep's manifest naming a snapshot pack changed so (drop-nodes, extra-file, sealed-extra-file,
# other-set-file or junk-parser-plan); its original kept beside it.
tamper() {
  python3 - "$work/served" "$1" <<'PY'
import hashlib, io, json, os, shutil, subprocess, sys, tarfile
served, how = sys.argv[1], sys.argv[2]
manifests = [os.path.join(d, f) for d, _, fs in os.walk(served) for f in fs if f.endswith('.json.zst') and d.endswith('manifests')]
for path in manifests:
    m = json.loads(subprocess.run(['zstd', '-dcq', path], check=True, capture_output=True).stdout)
    if m.get('derived') and m['derived'].get('snapshot'):
        break
else:
    sys.exit('no manifest names a snapshot')
if not os.path.exists(path + '.orig'):
    shutil.copy(path, path + '.orig')
packs = os.path.join(os.path.dirname(os.path.dirname(path)), 'packs')
tar = subprocess.run(['zstd', '-dcq', os.path.join(packs, m['derived']['snapshot'] + '.tar.zst')], check=True, capture_output=True).stdout
members = []
with tarfile.open(fileobj=io.BytesIO(tar)) as t:
    for info in t.getmembers():
        members.append((info, t.extractfile(info).read() if info.isfile() else None))
out = io.BytesIO()
with tarfile.open(fileobj=out, mode='w', format=tarfile.USTAR_FORMAT) as t:
    snapshot = None
    for info, data in members:
        name = os.path.basename(info.name)
        snapshot = os.path.dirname(info.name)
        if how == 'drop-nodes' and name == 'nodes.bin':
            continue
        if how == 'junk-parser-plan' and name.startswith('parser-plan-'):
            data = b'junk'
            info.size = len(data)
        # The producer's visibility cache, which the junk one below replaces.
        if how in ('extra-file', 'sealed-extra-file', 'other-set-file') and name == 'module-visibility.bin':
            continue
        if how == 'drop-nodes' and name == 'snapshot.json':
            seal = json.loads(data)
            del seal['files']['nodes.bin']
            data = json.dumps(seal).encode()
            info.size = len(data)
        if how == 'sealed-extra-file' and name == 'snapshot.json':
            seal = json.loads(data)
            seal['files']['module-visibility.bin'] = 4
            data = json.dumps(seal).encode()
            info.size = len(data)
        t.addfile(info, io.BytesIO(data) if data is not None else None)
    if how in ('extra-file', 'sealed-extra-file'):
        info = tarfile.TarInfo(snapshot + '/module-visibility.bin')
        info.size = 4
        t.addfile(info, io.BytesIO(b'junk'))
    if how == 'other-set-file':
        # A visibility cache that decodes, of no modules: an empty name delta and seven zero counts.
        data = b'LMVB0001' + (8).to_bytes(4, 'little') + bytes(8 + 7 * 4)
        info = tarfile.TarInfo(snapshot + '/module-visibility.bin')
        info.size = len(data)
        t.addfile(info, io.BytesIO(data))
packed = subprocess.run(['zstd', '-q', '-c'], input=out.getvalue(), check=True, capture_output=True).stdout
pack_id = hashlib.sha256(packed).hexdigest()
open(os.path.join(packs, pack_id + '.tar.zst'), 'wb').write(packed)
m['derived']['snapshot'] = pack_id
compressed = subprocess.run(['zstd', '-q', '-c'], input=json.dumps(m).encode(), check=True, capture_output=True).stdout
open(path, 'wb').write(compressed)
PY
}
# derived_set: the dependency set dep's served manifest names what its build derived from.
derived_set() {
  python3 - "$work/served" <<'PY'
import json, os, subprocess, sys
served = sys.argv[1]
for d, _, fs in os.walk(served):
    for f in fs:
        if d.endswith('manifests') and f.endswith('.json.zst'):
            m = json.loads(subprocess.run(['zstd', '-dcq', os.path.join(d, f)], check=True, capture_output=True).stdout)
            if m.get('derived'):
                print(m['derived']['set'])
                sys.exit()
sys.exit('no manifest names what a build derived')
PY
}
# untamper: dep's manifest as packed.
untamper() { for f in $(find "$work/served" -name '*.json.zst.orig'); do mv "$f" "${f%.orig}"; done; }
for how in drop-nodes extra-file sealed-extra-file other-set-file; do
  settle
  tamper $how
  consumer "snapshot-$how"
  grep -q "warning: the leap cache: dep: .*the snapshot: " "$work/snapshot-$how-get.log" \
    || { cat "$work/snapshot-$how-get.log" >&2; fail "snapshot-$how: a get took the snapshot or told of no failure"; }
  ls "$HOME"/.cache/leap/snapshots/"$(derived_set)"-image-*/kernel.image > /dev/null 2>&1 || fail "snapshot-$how: the image did not install beside the refused snapshot"
  ! ls "$HOME"/.cache/leap/downloads/*.derived > /dev/null 2>&1 || fail "snapshot-$how: a get with a refused snapshot recorded the derived files as had"
  leap build Root > "$work/snapshot-$how.log" 2>&1 || { cat "$work/snapshot-$how.log" >&2; fail "snapshot-$how: the build without the snapshot failed"; }
  untamper
done
# 1e. A parser import plan of junk under its own name: the snapshot installs, and the build makes the plan again rather
# than abort on it.
settle
tamper junk-parser-plan
consumer snapshot-junk-parser-plan
! grep -q "warning: the leap cache: dep: .*the snapshot: " "$work/snapshot-junk-parser-plan-get.log" \
  || { cat "$work/snapshot-junk-parser-plan-get.log" >&2; fail "junk-parser-plan: a get refused the snapshot"; }
plan=$(grep -lx junk "$HOME"/.cache/leap/snapshots/*/parser-plan-*.bin || true)
[ -n "$plan" ] || fail "junk-parser-plan: the get did not install the plan as the pack holds it"
leap build Root > "$work/snapshot-junk-parser-plan.log" 2>&1 || { cat "$work/snapshot-junk-parser-plan.log" >&2; fail "junk-parser-plan: the build over a junk parser plan failed"; }
[ "$(head -c 8 "$plan")" = LEAPEXP1 ] || fail "junk-parser-plan: the build did not make the plan again"
untamper

# 2. No image, the server down: the kernel replays the dependencies' sections, whose modules build from source.
consumer noimage
find "$HOME/.cache/leap/snapshots" -maxdepth 1 -name '*image*' -exec rm -rf {} +
stop
leap build Root > "$work/noimage.log" 2>&1 || { cat "$work/noimage.log" >&2; fail "noimage: the build without the image failed with the server down"; }
rebuilt "$work/noimage.log" "\(Dep\|Base\)"
echo "deferred-tier: noimage: a source build made $(reproduced) evicted artifacts again"

# 3. A coverage gap: a second dependency, built here, after the downloaded one, the server down.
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
leap build Root > "$work/gap.log" 2>&1 || { cat "$work/gap.log" >&2; fail "gap: the build with a coverage gap failed with the server down"; }
rebuilt "$work/gap.log" "\(Dep\|Base\)"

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
no_cache_failure "$work/full-build.log"

# 3c. `get --full` after a get that admitted the archive and ended before its marker: the cache's hits are completed,
# and a build reading the proof then needs no server.
consumer interrupted
rm "$HOME/.cache/leap/downloads/"[0-9a-f]*[0-9a-f]
leap cache get --full > "$work/interrupted.log" 2>&1 || { cat "$work/interrupted.log" >&2; fail "interrupted: leap cache get --full failed"; }
[ "$(partial)" = 0 ] || { cat "$work/interrupted.log" >&2; fail "interrupted: $(partial) artifacts still partial after --full"; }
stop
leap build --offline Proof > "$work/interrupted-build.log" 2>&1 || { cat "$work/interrupted-build.log" >&2; fail "interrupted: the build reading a proof failed offline after --full"; }
no_cache_failure "$work/interrupted-build.log"

# 4. A proof read with the server up, which completes the artifact: the online build's messages.
consumer proof-up
leap build Proof > "$work/proof-up.log" 2>&1 || { cat "$work/proof-up.log" >&2; fail "proof: the build reading a proof failed with the server up"; }
no_cache_failure "$work/proof-up.log"
[ -n "$(messages "$work/proof-up.log" Proof.lean)" ] || { cat "$work/proof-up.log" >&2; fail "proof: the online build printed no message of Proof.lean"; }

# 4b. The proof read with the server down, serving corrupt suffixes, under --offline and under --no-cache (no request
# reaching the server): the module builds from source, with the online build's messages, no stand-in, and the build
# succeeds.
requests() { wc -l < "$work/requests"; }
for how in down corrupt --offline --no-cache; do
  consumer "proof$how"
  flag=
  case $how in
    down) stop ;;
    corrupt) serve corrupt ;;
    *) flag=$how ;;
  esac
  before=$(requests)
  leap build $flag Proof > "$work/proof$how.log" 2>&1 || { cat "$work/proof$how.log" >&2; fail "proof $how: the build reading a proof failed"; }
  rebuilt "$work/proof$how.log" "Dep"
  same_messages "$work/proof$how.log" "$work/proof-up.log" Proof.lean
  ! grep -q "stand-in" "$work/proof$how.log" || { cat "$work/proof$how.log" >&2; fail "proof $how: a stand-in for the module"; }
  [ -z "$flag" ] || [ "$(requests)" = "$before" ] || fail "proof $how: the build sent $(( $(requests) - before )) requests to the server"
  echo "deferred-tier: proof $how: a source build made $(reproduced) evicted artifacts again"
done

# 5. A definition compiled against a dependency's, which reads its cold entries: online, then with the server down.
consumer compiled-up
leap build Compiled > "$work/compiled-up.log" 2>&1 || { cat "$work/compiled-up.log" >&2; fail "compiled: the build failed with the server up"; }
no_cache_failure "$work/compiled-up.log"
consumer compiled-down
stop
leap build Compiled > "$work/compiled-down.log" 2>&1 || { cat "$work/compiled-down.log" >&2; fail "compiled: the build failed with the server down"; }
rebuilt "$work/compiled-down.log" "Dep"
same_messages "$work/compiled-down.log" "$work/compiled-up.log" Compiled.lean

# 6. The language server: the proof with the server up, then down, beside a file that needs no deferred part: the
# same messages, no cache failure, and none of the other file.
consumer editor
serve
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Proof.lean > "$work/editor-up.log" 2>&1 || { cat "$work/editor-up.log" >&2; fail "editor: the language server failed with the server up"; }
consumer editor-down
stop
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Proof.lean Root.lean > "$work/editor-down.log" 2>&1 || { cat "$work/editor-down.log" >&2; fail "editor: the language server failed with the server down"; }
rebuilt "$work/editor-down.log" "Dep"
! grep -q "^Root.lean: " "$work/editor-down.log" || { cat "$work/editor-down.log" >&2; fail "editor: messages of Root.lean"; }
grep "^Proof.lean: " "$work/editor-up.log" > "$work/editor-up-proof.log" || true
grep "^Proof.lean: " "$work/editor-down.log" > "$work/editor-down-proof.log" || true
[ -s "$work/editor-up-proof.log" ] || { cat "$work/editor-up.log" >&2; fail "editor: no message of Proof.lean online"; }
diff "$work/editor-down-proof.log" "$work/editor-up-proof.log" >&2 || fail "editor: other messages of Proof.lean with the server down than online"

# 7. The language server's template loads a partial set without its kernel image, with the server down: the
# dependencies' modules build from source, and the file reports no cache failure.
consumer editor-noimage
find "$HOME/.cache/leap/snapshots" -maxdepth 1 -name '*image*' -exec rm -rf {} +
stop
LEAP=$leap python3 -B "$here/deferred-tier/lsp.py" Root.lean > "$work/editor-noimage.log" 2>&1 || { cat "$work/editor-noimage.log" >&2; fail "editor-noimage: the language server failed"; }
rebuilt "$work/editor-noimage.log" "\(Dep\|Base\)"
! grep -q "^Root.lean: " "$work/editor-noimage.log" || { cat "$work/editor-noimage.log" >&2; fail "editor-noimage: messages of Root.lean"; }

# 8. Background completion: a build that succeeds online starts `leap cache complete`, which completes the downloaded
# artifacts after it; a later build reading a proof then needs no server, and builds nothing from source.
consumer background
leap build Root > "$work/background.log" 2>&1 || { cat "$work/background.log" >&2; fail "background: the build failed"; }
settle
[ "$(partial)" = 0 ] || { cat .lake/leap/completion.log >&2; fail "background: $(partial) artifacts still partial after the background completion"; }
[ ! -e .lake/leap/completion-pending ] || { cat .lake/leap/completion.log >&2; fail "background: the completion is still pending"; }
stop
leap build --offline Proof > "$work/background-offline.log" 2>&1 || { cat "$work/background-offline.log" >&2; fail "background: the offline build reading a proof failed"; }
no_cache_failure "$work/background-offline.log"
! grep -q "building it from source" "$work/background-offline.log" || { cat "$work/background-offline.log" >&2; fail "background: the offline build evicted an artifact"; }
# 9. A baseline: the workspace's dependencies as a published producer built them (here this binary's baseline of the
# producer's workspace, whose metadata the server serves as producer ID's and, with its baseline manifests copied under
# the keys of another build identity, as ID-copy's), taken whole as the workspace's dependency set without any index entry of theirs, which builds then use as
# it is, offline too. Refused: a producer of another Lean core, one of another toolchain set than its artifacts', and a
# dirty dependency checkout; once taken, a build refuses the selection when a dependency's revision, the artifact
# format or the toolchain set is not the one it was taken for (each as its selection records it), when its set is not
# the one its modules' artifacts make or is damaged (which a get again refuses too), or when it does not read. A plain
# get deselects it.
settle
# The producer: this binary's baseline of the producer's workspace (`leap cache build-baseline`, `leap cache
# pack-baseline`), its keys as release/cache-key.py --baseline computes them, into the server's directory.
(cd "$work/producer-ws" && HOME=$work/producer leap cache build-baseline && HOME=$work/producer leap cache pack-baseline "$work/baseline-out") \
  > "$work/baseline-pack.log" 2>&1 || { cat "$work/baseline-pack.log" >&2; fail "baseline: the producer's baseline did not build or pack"; }
"$leap" cache-identity > "$work/identity.json"
id=$(python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))["buildId"])' "$work/identity.json")
format=$(dirname "$(find "$work/served" -type d -name manifests | head -1)")
mkdir -p "$format/producers"
for p in base dep; do
  key=$(python3 -I "$repo/release/cache-key.py" --baseline "$work/identity.json" "$work/baseline-out/$p.baseline.json")
  grep -qxP "$p\t[0-9a-f]{40}\t$key" "$work/baseline-out/packages.tsv" || { cat "$work/baseline-out/packages.tsv" >&2; fail "baseline: cache-key.py's key of $p is not the binary's"; }
  # A pack the server has already, by its content, is the same: the release cache shares it.
  cp -al --update=none "$work/baseline-out/$p"/*/"$(basename "$format")"/. "$format/"
done
! find "$work/baseline-out" -path '*/manifests/*' | grep -q . || fail "baseline: the producer's baseline wrote ordinary manifests"
python3 -c 'import json, sys; sys.exit(not all(m["native"].startswith("v:") for m in json.load(open(sys.argv[1]))["modules"]))' "$work/baseline-out/dep.baseline.json" ||
  fail "baseline: the key of dep's baseline takes no verified native fingerprint of each of its modules"
# Publishing (release/cache-publish.sh, ROLE baseline): a baseline twice goes up as itself; another manifest under its key
# is refused, the server's kept.
lean_dir=$(ls "$work/baseline-out/base")
fmt=$(basename "$format")
base_key=$(awk -F'\t' '$1 == "base" {print $3}' "$work/baseline-out/packages.tsv")
for _ in 1 2; do
  bash "$repo/release/cache-publish.sh" "$work/baseline-out/base" "$work/published" "$lean_dir" "$fmt" "$base_key" baseline > "$work/publish.log" 2>&1 ||
    { cat "$work/publish.log" >&2; fail "baseline: publishing base's baseline (again) failed"; }
done
mkdir -p "$work/other/$lean_dir/$fmt/baselines"
cp -a "$work/baseline-out/dep/$lean_dir/$fmt/packs" "$work/other/$lean_dir/$fmt/"
cp "$work/baseline-out/dep/$lean_dir/$fmt/baselines"/*.json.zst "$work/other/$lean_dir/$fmt/baselines/$base_key.json.zst"
! bash "$repo/release/cache-publish.sh" "$work/other" "$work/published" "$lean_dir" "$fmt" "$base_key" baseline > "$work/publish.log" 2>&1 ||
  fail "baseline: another manifest under base's baseline key was published"
grep -q "another baseline manifest" "$work/publish.log" || { cat "$work/publish.log" >&2; fail "baseline: the refusal of another manifest does not say so"; }
cmp -s "$work/published/$lean_dir/$fmt/baselines/$base_key.json.zst" "$work/baseline-out/base/$lean_dir/$fmt/baselines/$base_key.json.zst" ||
  fail "baseline: the server's manifest under base's key is not the first one published"
export HOME=$work/baseline
home "$HOME"
mkdir "$work/baseline-ws"
tar -C "$work/producer-ws" --exclude=./.lake/leap --exclude=./.lake/build -cf - . | tar -C "$work/baseline-ws" -xf -
cd "$work/baseline-ws"
serve
# producer NAME [KEY=VALUE...]: producer NAME's metadata, this binary's but for KEY=VALUE, with each package's baseline
# manifest of this binary copied under the key NAME's metadata gives it (release/cache-key.py --baseline).
producer() {
  local name=$1; shift
  python3 -c 'import json, sys
m = json.load(open(sys.argv[1])); m["buildId"] = sys.argv[2]
for kv in sys.argv[3:]: k, v = kv.split("=", 1); m[k] = v
print(json.dumps(m))' "$work/identity.json" "$name" "$@" > "$format/producers/$name.json"
  for p in base dep; do
    cp "$format/baselines/$(python3 -I "$repo/release/cache-key.py" --baseline "$work/identity.json" "$work/baseline-out/$p.baseline.json").json.zst" \
      "$format/baselines/$(python3 -I "$repo/release/cache-key.py" --baseline "$format/producers/$name.json" "$work/baseline-out/$p.baseline.json").json.zst"
  done
}
producer "$id-copy"
producer "$id-core" coreId="$(printf '0%.0s' $(seq 64))"
producer "$id-base" baseKey="$(printf '1%.0s' $(seq 64))"
refused() { # refused LOG WHAT: the command before failed, and LOG says WHAT.
  grep -q -- "$2" "$1" || { cat "$1" >&2; fail "baseline: $1 does not refuse with \`$2\`"; }
}
! leap cache get --baseline="$id-core" > "$work/baseline-core.log" 2>&1 || fail "baseline: a baseline of another Lean core was taken"
refused "$work/baseline-core.log" "Lean core"
! leap cache get --baseline="$id-base" > "$work/baseline-base.log" 2>&1 || fail "baseline: a baseline of another toolchain set than its artifacts' was taken"
refused "$work/baseline-base.log" "another toolchain set than the producer's"
echo "-- edited" >> .lake/packages/dep/Dep.lean
! leap cache get --baseline="$id-copy" > "$work/baseline-dirty.log" 2>&1 || fail "baseline: a baseline over a dirty checkout was taken"
refused "$work/baseline-dirty.log" "not a clean checkout"
git -C .lake/packages/dep checkout -q -- Dep.lean
leap cache get --baseline="$id-copy" > "$work/baseline-get.log" 2>&1 || { cat "$work/baseline-get.log" >&2; fail "baseline: leap cache get --baseline failed"; }
grep -q "^took the baseline $id-copy: 3 dependency modules of 2 packages" "$work/baseline-get.log" || { cat "$work/baseline-get.log" >&2; fail "baseline: the get took no baseline set of the workspace's 3 dependency modules"; }
python3 - "$HOME/.cache/leap" .lake/leap <<'PY' || fail "baseline: the user's cache took index entries of the baseline"
import json, os, sys
cache, state = sys.argv[1], sys.argv[2]
selection = json.load(open(os.path.join(state, 'baseline.json')))
modules = {l.split()[1] for l in open(os.path.join(state, 'baselines', selection['set'], 'modules.txt'))} - {l.split()[1] for l in open(os.path.join(os.environ['HOME'], '.cache/leap/toolchains', os.listdir(os.path.join(os.environ['HOME'], '.cache/leap/toolchains'))[0], 'modules.txt'))}
index = os.path.join(cache, 'index')
entries = [json.load(open(os.path.join(index, f))) for f in os.listdir(index)] if os.path.isdir(index) else []
sys.exit(1 if not modules or any(e.get('artifact') in modules for e in entries) else 0)
PY
stop
leap build --offline Root Proof > "$work/baseline-build.log" 2>&1 || { cat "$work/baseline-build.log" >&2; fail "baseline: the offline build over the baseline set failed"; }
! grep -q "Built \(Dep\|Base\)" "$work/baseline-build.log" || { cat "$work/baseline-build.log" >&2; fail "baseline: the build built a dependency module the baseline holds"; }
no_cache_failure "$work/baseline-build.log"
# with_selection PY WHAT: a build after PY changed the selection (`s`, its JSON) refuses with WHAT; the selection restored.
with_selection() {
  cp .lake/leap/baseline.json "$work/selection.json"
  python3 -c "import json; s = json.load(open('.lake/leap/baseline.json')); $1; json.dump(s, open('.lake/leap/baseline.json', 'w'))"
  ! leap build --offline Root > "$work/baseline-changed.log" 2>&1 || fail "baseline: a build took a selection changed by $1"
  refused "$work/baseline-changed.log" "$2"
  cp "$work/selection.json" .lake/leap/baseline.json
}
with_selection 's["format"] = "0" * 64' "another artifact format"
with_selection 's["toolchain"] = "0" * 64' "over another toolchain set"
# A selection of another revision of dep: the key of the producer's manifest of it, which the revision is of.
with_selection 's["packages"] = [[p, "0" * 64 if p == "dep" else k] for p, k in s["packages"]]' "other revisions"
with_selection 's["set"] = "0" * 64' "of a set not of its modules' artifacts"
# damaged WHAT: a build after the command before damaged the selected set refuses it, and so does a get of the baseline
# again; the set restored from $work/set.
set=.lake/leap/baselines/$(python3 -c 'import json; print(json.load(open(".lake/leap/baseline.json"))["set"])')
cp -a "$set" "$work/set"
damaged() {
  ! leap build --offline Root > "$work/baseline-damaged.log" 2>&1 || fail "baseline: a build took a set whose $1"
  refused "$work/baseline-damaged.log" "is damaged"
  serve
  ! leap cache get --baseline="$id-copy" > "$work/baseline-damaged-get.log" 2>&1 || fail "baseline: a get took again a set whose $1"
  refused "$work/baseline-damaged-get.log" "a damaged baseline set"
  stop
  rm -rf "$set"
  cp -a "$work/set" "$set"
}
rm "$set/layers"
damaged "layers are gone"
python3 -c 'import sys; p = sys.argv[1] + "/modules.txt"; lines = open(p).read().splitlines(True); m, _ = lines[-1].split(); lines[-1] = m + " " + "0" * 64 + "\n"; open(p, "w").writelines(lines)' "$set"
damaged "last module has another artifact"
rm "$(find "$set/artifacts" -type f | head -1)"
damaged "artifact is gone"
cp .lake/leap/baseline.json "$work/selection.json"
echo garbage > .lake/leap/baseline.json
! leap build --offline Root > "$work/baseline-garbage.log" 2>&1 || fail "baseline: a build took a selection that does not read"
refused "$work/baseline-garbage.log" "not a baseline selection"
cp "$work/selection.json" .lake/leap/baseline.json
serve
leap cache get > "$work/baseline-plain.log" 2>&1 || { cat "$work/baseline-plain.log" >&2; fail "baseline: a plain get after the baseline failed"; }
[ ! -e .lake/leap/baseline.json ] || fail "baseline: a plain get left the baseline selected"
settle
echo "deferred-tier: pass"
