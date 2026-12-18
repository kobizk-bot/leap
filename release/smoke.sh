#!/usr/bin/env bash
# release/smoke.sh ROOT: whether the extracted release ROOT (leap-TAG-linux-x86_64/) compiles and loads native code on
# its own: a cold HOME, an environment of nothing but HOME and a PATH whose rustc, cargo, rustup and LLVM tools fail and
# record that they ran, and the shipped bin/leap building a workspace of two libraries: Tiny, which Lake precompiles
# (`precompileModules`), and Consumer, which imports it and evaluates its code. The build must compile Tiny's native
# code with the release's own bundled tools (sysroot: opt, llc, rust-lld and their libLLVM), load it into
# Consumer's process and print Consumer's result; a missing tool, symlink or library fails it. Exit 0 when it passes.
set -euo pipefail
root=$(realpath "$1")
for cmd in leap lean lake; do
  [ -L "$root/bin/$cmd" ] && [ "$(readlink "$root/bin/$cmd")" = leap-elab ] ||
    { echo "release/smoke.sh: $root/bin/$cmd must be a symlink to leap-elab" >&2; exit 1; }
done
[ ! -e "$root/libexec" ] || { echo "release/smoke.sh: unexpected $root/libexec" >&2; exit 1; }
[ -x "$root/bin/leap-launch" ] || { echo "release/smoke.sh: $root has no bin/leap-launch" >&2; exit 1; }
toolchains=("$root"/elan/toolchains/*/)
[ ${#toolchains[@]} = 1 ] && [ -d "${toolchains[0]}" ] ||
  { echo "release/smoke.sh: $root/elan/toolchains has no single toolchain" >&2; exit 1; }
toolchain=$(basename "${toolchains[0]}")
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
home=$work/home
mkdir -p "$home/.cache/leap/toolchains" "$work/shims" "$work/ws"
# Two installation paths with identical content. The first is disposable, including its
# toolchain directory, while the workspace and every user cache survive the upgrade.
old=$work/old
if ln "$root/metadata.json" "$work/.link-probe" 2>/dev/null; then
  rm -f "$work/.link-probe"
  cp -al "$root" "$old"
else
  cp -a --reflink=auto "$root" "$old"
fi
ln -s "$old/toolchain" "$home/.cache/leap/toolchains/$toolchain"
# Ambient Rust and LLVM tools: each records its call and fails, so that the build uses the release's own or fails.
for tool in rustc cargo rustup opt llc rust-lld ld.lld lld llvm-config; do
  printf '#!/bin/sh\necho "%s $*" >> %q\nexit 127\n' "$tool" "$work/ambient" > "$work/shims/$tool"
  chmod +x "$work/shims/$tool"
done
lean=${toolchain#leanprover--lean4---}
echo "leanprover/lean4:$lean" > "$work/ws/lean-toolchain"
cat > "$work/ws/lakefile.toml" <<'EOF'
name = "smoke"
defaultTargets = ["Consumer"]

[[lean_lib]]
name = "Tiny"
precompileModules = true

[[lean_lib]]
name = "Consumer"
EOF
cat > "$work/ws/Tiny.lean" <<'EOF'
/-- The steps of the Collatz sequence from `n` to 1. -/
def Tiny.collatz (n : Nat) : Nat := Id.run do
  let mut n := n
  let mut steps := 0
  while n != 1 do
    n := if n % 2 == 0 then n / 2 else 3 * n + 1
    steps := steps + 1
  return steps
EOF
cat > "$work/ws/Consumer.lean" <<'EOF'
import Tiny

#eval s!"smoke {Tiny.collatz 27}"
EOF
status=0
(cd "$work/ws" && env -i HOME="$home" PATH="$work/shims:/usr/local/bin:/usr/bin:/bin" LANG=C.UTF-8 \
  "$old/bin/leap" build) > "$work/build.log" 2>&1 || status=$?
fail() {
  echo "release/smoke.sh: $1; the build's output:" >&2
  tail -40 "$work/build.log" >&2
  exit 1
}
[ "$status" = 0 ] || fail "leap build exited $status"
[ ! -s "$work/ambient" ] || fail "the build ran ambient tools ($(sort -u "$work/ambient" | cut -d' ' -f1 | paste -sd, -))"
# Tiny's library, which its importer compiles (opt, llc, rust-lld) into the cache and loads, panicking when either
# fails: an ELF shared object.
libs=("$home"/.cache/leap/native/precompiled/*.so)
[ -s "${libs[0]}" ] || fail "no precompiled library in the cache"
[ "$(head -c 4 "${libs[0]}" | od -An -c | tr -d ' ')" = '177ELF' ] || fail "${libs[0]} is not an ELF file"
grep -q '"smoke 111"' "$work/build.log" || fail "Consumer did not print its result"
echo "release/smoke.sh: $(basename "$root") compiled and loaded Tiny's native code with its own tools"
# The release stays locked for a command's children. Only a conflicting lock returns 42.
status=0
(cd "$work/ws" && env -i HOME="$home" PATH=/usr/local/bin:/usr/bin:/bin LANG=C.UTF-8 \
  "$old/bin/leap" env flock -xn -E 42 "$old" true) > "$work/build.log" 2>&1 || status=$?
[ "$status" = 42 ] || fail "expected an active release lock, got exit $status"
flock -xn "$old" true || fail "release still locked after command exit"
ln -sfn "$root/toolchain" "$home/.cache/leap/toolchains/$toolchain"
rm -rf "$old"
echo '#eval s!"upgrade {Tiny.collatz 27}"' >> "$work/ws/Consumer.lean"
(cd "$work/ws" && env -i HOME="$home" PATH="$work/shims:/usr/local/bin:/usr/bin:/bin" LANG=C.UTF-8 \
  "$root/bin/leap" build) > "$work/build.log" 2>&1 || fail "build after deleting the old release failed"
grep -q '"upgrade 111"' "$work/build.log" || fail "the edited consumer did not run after the upgrade"
[ ! -s "$work/ambient" ] || fail "the upgrade build ran ambient tools"
