#!/usr/bin/env bash
# `lake update` through leap (lake mode) of a root package and its local dependency, both configured by `lakefile.lean`,
# from a fresh copy in an isolated HOME (empty user and Lake configuration caches), then `leap build Dep smoke`,
# `leap exe smoke`, `leap test` and `leap lint`, on the checkout's own toolchain set (`deps/leap/NAME`, NAME what
# `leapmeta-key.py dir HEAD` names): it passes when they succeed, the manifest lists the dependency, the program prints
# `smoke 42`, `leap exe` builds nothing `leap build` built, the drivers print what they were given, and a package over
# the root built next builds nothing but its own module and has no test driver.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
source "$repo/bench/lean-version.sh"
scratch=${SCRATCH:-$HOME/code/leap-scratch}
leap=$repo/leap/target/release/leap-elab
name=$(cd "$repo" && python3 -B bench/remote/leapmeta-key.py dir HEAD)
[[ $name =~ ^[0-9a-f]{64}$ ]] || { echo "leapmeta-key.py dir HEAD: not a set name: $name" >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# Isolate the user cache (~/.cache/leap) to this run so earlier runs on the VM cannot satisfy Top from cache
# and this test leaves no throwaway entries in the host cache.
export ELAN_HOME=${ELAN_HOME:-$HOME/.elan}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
export HOME=$work/home
unset LEAP_BUILD_CACHE
base=$HOME/.cache/leap/toolchains/$LEAN_ELAN
mkdir -p "$(dirname "$base")"
ln -s "$scratch/deps/leap/$name" "$base.$$" && mv -T "$base.$$" "$base"
cp -r "$here/root" "$here/dep" "$work/"
cd "$work/root"
unset LEAN_PATH LEAP_LEAN_PATH
# `lake update` through leap (lake mode): Lake resolves the root's dependency and writes the manifest.
(exec -a lake "$leap" update) > "$work/update.log" 2>&1 || { cat "$work/update.log" >&2; echo "leap-build smoke: lake update failed" >&2; exit 1; }
python3 -c 'import json, sys; sys.exit(0 if [p["name"] for p in json.load(open("lake-manifest.json"))["packages"]] == ["dep"] else 1)' \
  || { cat lake-manifest.json "$work/update.log" >&2; echo "leap-build smoke: lake update wrote no manifest of dep" >&2; exit 1; }
(exec -a leap "$leap" build Dep smoke) || { echo "leap-build smoke: leap build failed" >&2; exit 1; }
# The first importer sees Dep in a build lane, the next in a packed image. Both
# must use the same native code, including the specialization of SMap.find?.
libs=$HOME/.cache/leap/native/precompiled
find "$libs" -name '*.so' | sort > "$work/first-libs"
grep -qv '\.exports\.so$' "$work/first-libs"
grep -q '\.exports\.so$' "$work/first-libs"
out=$( (exec -a leap "$leap" exe smoke) 2> "$work/exe.log" ) || { cat "$work/exe.log" >&2; echo "leap-build smoke: leap exe smoke failed" >&2; exit 1; }
# The build before built every module the program takes, over the dependency set the program's build finds.
! grep -q "Built" "$work/exe.log" || { cat "$work/exe.log" >&2; echo "leap-build smoke: leap exe smoke rebuilt modules leap build had built" >&2; exit 1; }
[ "$out" = "smoke 42" ] || { echo "leap-build smoke: leap exe smoke printed '$out', not 'smoke 42'" >&2; exit 1; }
# `leap test` runs the root's test driver, the program, with the driver's arguments and its own; `leap lint` the lint
# driver, a script of the dependency.
out=$( (exec -a leap "$leap" test -- b) 2> "$work/test.log" ) || { cat "$work/test.log" >&2; echo "leap-build smoke: leap test failed" >&2; exit 1; }
[ "$out" = "smoke 42 a b" ] || { cat "$work/test.log" >&2; echo "leap-build smoke: leap test printed '$out', not 'smoke 42 a b'" >&2; exit 1; }
out=$( (exec -a leap "$leap" lint -- b) 2> "$work/lint.log" ) || { cat "$work/lint.log" >&2; echo "leap-build smoke: leap lint failed" >&2; exit 1; }
[ "$out" = "lint [a, b]" ] || { cat "$work/lint.log" >&2; echo "leap-build smoke: leap lint printed '$out', not 'lint [a, b]'" >&2; exit 1; }
# A package over the root, built next with the same cache: Root, built above over the dependency set of Dep, is a
# dependency here, built over the toolchain's set, and comes from the user cache as Dep does: nothing is built but Top.
mkdir -p "$work/top"
cp "$work/root/lean-toolchain" "$work/top/"
printf 'import Lake\nopen Lake DSL\n\npackage top\n\nrequire root from ".." / "root"\n\nlean_lib Top\n' > "$work/top/lakefile.lean"
printf 'import Root\n\ndef Top.value : Nat := Root.value + 1\n' > "$work/top/Top.lean"
cd "$work/top"
(exec -a leap "$leap" build Top) > "$work/top.log" 2>&1 || { cat "$work/top.log" >&2; echo "leap-build smoke: leap build Top failed" >&2; exit 1; }
built=$(grep -o "Built [A-Za-z.]*" "$work/top.log" | sort -u | tr '\n' ' ')
[ "$built" = "Built Top " ] || { cat "$work/top.log" >&2; echo "leap-build smoke: leap build Top built $built, not Top alone" >&2; exit 1; }
# Top configures no test driver.
! (exec -a leap "$leap" check-test) || { echo "leap-build smoke: leap check-test found a test driver of top" >&2; exit 1; }
err=$( (exec -a leap "$leap" test) 2>&1 ) && { echo "leap-build smoke: leap test passed without a test driver" >&2; exit 1; }
[ "$err" = "error: top: no test driver configured" ] || { echo "leap-build smoke: leap test without a test driver said '$err'" >&2; exit 1; }
cd "$work/root"
printf '\n#guard Dep.lookup Lean.SMap.empty 1 == 0\n' >> Root.lean
(exec -a leap "$leap" build Root) > "$work/packed.log" 2>&1 || { cat "$work/packed.log" >&2; exit 1; }
grep -q 'Built Root ' "$work/packed.log" || { cat "$work/packed.log" >&2; exit 1; }
find "$libs" -name '*.so' | sort > "$work/packed-libs"
diff -u "$work/first-libs" "$work/packed-libs"
# Changing the exported implementation must invalidate the module library.
sed -i 's/getD 0/getD 3/' "$work/dep/Dep.lean"
sed -i 's/empty 1 == 0/empty 1 == 3/' Root.lean
(exec -a leap "$leap" build Root) > "$work/changed.log" 2>&1 || { cat "$work/changed.log" >&2; exit 1; }
grep -q 'Built Dep ' "$work/changed.log" || { cat "$work/changed.log" >&2; exit 1; }
find "$libs" -name '*.so' ! -name '*.exports.so' | sort > "$work/changed-libs"
[ -n "$(comm -13 "$work/first-libs" "$work/changed-libs")" ] || { echo "leap-build smoke: reused stale native code" >&2; exit 1; }
echo "leap-build smoke: pass"
