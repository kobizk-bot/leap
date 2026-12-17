#!/usr/bin/env bash
# release/build.sh TAG SRC SET OUT: leap's release tarball for TAG, a Linux x86_64 build of the checkout SRC at TAG's
# commit, into OUT: leap-TAG-linux-x86_64.tar.gz, its SHA256SUMS and metadata.json. SET is the artifact toolchain set of that
# commit's LeapMeta (Lean core and LeapMeta built by leap, with cadical in bin/), the base every build runs on.
#
# The tarball's directory leap-TAG-linux-x86_64/:
#   bin/leap          the command, which runs bin/leap-elab under the name `leap` with this release's environment;
#                     bin/lean and bin/lake likewise, for a binary that answers under those names (the release is
#                     then an elan toolchain)
#   bin/leap-elab     the binary (cargo's `measure` profile: fat LTO, x86-64-v3), with leap-launch beside it
#   bin/native/       the toolchain's native library, built for this binary over SET (`leap-elab native-env`)
#   programs/         pre-built helper program artifacts (`LakeOptions` resolver and `LeapServer` LSP adapter)
#   toolchain/        SET, which the installation links as leap's toolchain set (~/.cache/leap/toolchains/NAME)
#   sysroot/          the LLVM tools leap compiles native code with (opt, llc, rust-lld and their libLLVM), laid out as
#                     rustc's sysroot, which libexec/rustc reports to leap
#   libexec/rustc     answers `rustc --print sysroot` with sysroot/, and passes anything else to the PATH's rustc
#   src/lean/         Lean's sources of the toolchain's version, as a stock toolchain has them
#   elan/             an empty elan installation of the toolchain, whose prefix leap gives Lake and reads nothing of
#   metadata.json     the tag, the commit, the toolchain, the artifact format (SET/format) and LeapMeta's key
#
# Beside the tarball, OUT gets the record of the binaries' build: cargo-build.log, cargo's verbose output (its command and
# every crate's rustc invocation, the environment cargo sets for each), and build.json: the cargo command, the Rust
# toolchain (`rustc -vV`, `cargo -V`, its installed rustup components), the target and profile, the build settings the
# environment sets (named ones: the toolchain, a `RUSTC_WRAPPER` cargo runs every rustc invocation under, codegen flags,
# profile and target overrides, the C toolchain; no other variable, which may hold credentials), and each binary's
# SHA-256, GNU build-id and rustc version. The build starts from no `target/measure`, so that the log has every crate's
# invocation.
#
# Needs SRC's Rust toolchain with the llvm-tools component and elan's stock toolchain of the version, on a Linux x86_64
# machine.
set -euo pipefail
tag=$1
repo=$(realpath "$2")
set=$(realpath "$3")
out=$(realpath -m "$4")
# The Lean version the release builds (REPO's leap/lean-meta/lean-toolchain, the version's one source).
lean_toolchain=$(cat "$repo/leap/lean-meta/lean-toolchain")
toolchain=leanprover--lean4---v${lean_toolchain#leanprover/lean4:v}
name=leap-$tag-linux-x86_64
for f in format modules.txt leapmeta-key bin/cadical; do
  [ -e "$set/$f" ] || { echo "release/build.sh: $set has no $f: not an artifact toolchain set" >&2; exit 1; }
done
[ ! -e "$out" ] || { echo "release/build.sh: $out exists" >&2; exit 1; }
revision=$(git -C "$repo" rev-parse HEAD)
[ -z "$(git -C "$repo" status --porcelain --untracked-files=no)" ] || { echo "release/build.sh: the checkout has changes" >&2; exit 1; }
[ ! -e "$repo/leap/target/measure" ] || { echo "release/build.sh: $repo/leap/target/measure exists: the build's record needs every crate compiled" >&2; exit 1; }

stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cargo_args=(build --profile measure -v --bin leap-elab --bin leap-launch)
# The build's own settings, over the caller's environment (whose RUSTC_WRAPPER, for one, cargo applies). Its time is the
# commit's (SOURCE_DATE_EPOCH, which C sources' `__DATE__`/`__TIME__` take, mimalloc's among them), so that the
# binaries are the same bytes in every build of TAG with the recorded toolchain.
build_env=(LEAP_VERSION="$tag" LEAP_COMMIT="${revision:0:10}" RUSTFLAGS=-Ctarget-cpu=x86-64-v3
  SOURCE_DATE_EPOCH="$(git -C "$repo" log -1 --format=%ct "$revision")")
(cd "$repo/leap" && env "${build_env[@]}" cargo "${cargo_args[@]}") 2> "$stage/cargo-build.log" || { tail -40 "$stage/cargo-build.log" >&2; exit 1; }
root=$stage/$name
mkdir -p "$root/bin" "$root/libexec" "$root/elan/toolchains/$toolchain"
cp "$repo/leap/target/measure/leap-elab" "$repo/leap/target/measure/leap-launch" "$root/bin/"
cp -a "$set" "$root/toolchain"
# The native library is keyed by the binary's content and the toolchain's images: built for the copied binary.
LEAP_TOOLCHAIN=$root/toolchain "$root/bin/leap-elab" native-env
ls "$root/bin/native/"*.so > /dev/null

host_sysroot=$(rustc --print sysroot)
tools=lib/rustlib/x86_64-unknown-linux-gnu/bin
mkdir -p "$root/sysroot/$tools"
cp "$host_sysroot/$tools/opt" "$host_sysroot/$tools/llc" "$host_sysroot/$tools/rust-lld" "$root/sysroot/$tools/"
# Each tool finds libLLVM through its RUNPATH, relative to itself: copy what they resolve to at the same places.
for tool in opt llc rust-lld; do
  ldd "$host_sysroot/$tools/$tool" | awk '/libLLVM/ {print $3}' | while read -r lib; do
    rel=$(realpath --relative-to="$host_sysroot" "$(dirname "$lib")")/$(basename "$lib")
    mkdir -p "$root/sysroot/$(dirname "$rel")"
    [ -e "$root/sysroot/$rel" ] || cp -L "$lib" "$root/sysroot/$rel"
  done
done
for tool in opt llc rust-lld; do
  ! ldd "$root/sysroot/$tools/$tool" | grep -q 'not found' || { echo "release/build.sh: $tool misses a library" >&2; exit 1; }
done

# The commands: bin/leap-elab under each name, with this release's LLVM tools (libexec/rustc) and elan prefix. `lean`
# and `lake` (which make the release an elan toolchain, for editors' `lean --server`) only for a binary that answers
# under those names, as leap does since its language server.
commands=(leap)
[[ $(bash -c 'exec -a lean "$0" --version' "$root/bin/leap-elab" 2> /dev/null) == "Lean (version "* ]] && commands+=(lean lake)
for command in "${commands[@]}"; do
  cat > "$root/bin/$command" <<WRAPPER
#!/usr/bin/env bash
# $command: bin/leap-elab under the name \`$command\`, with this release's LLVM tools (libexec/rustc) and elan prefix.
root=\$(cd "\$(dirname "\$(readlink -f "\$0")")/.." && pwd)
export ELAN_HOME=\$root/elan
export PATH=\$root/libexec:\$PATH
exec -a $command "\$root/bin/leap-elab" "\$@"
WRAPPER
  chmod +x "$root/bin/$command"
done
# Lean's own sources, where a toolchain has them (src/lean), for editors' go-to-definition into Init, Std and Lean: the
# build machine's stock toolchain of the same version.
mkdir -p "$root/src"
cp -a "${ELAN_HOME:-$HOME/.elan}/toolchains/$toolchain/src/lean" "$root/src/lean"
cat > "$root/libexec/rustc" <<'RUSTC'
#!/usr/bin/env bash
# rustc for leap: `--print sysroot` is this release's LLVM tools' sysroot; anything else runs the PATH's own rustc.
here=$(cd "$(dirname "$(readlink -f "$0")")" && pwd)
if [ "$*" = "--print sysroot" ]; then
  echo "$(dirname "$here")/sysroot"
  exit 0
fi
PATH=$(printf '%s' "$PATH" | tr ':' '\n' | grep -vxF "$here" | paste -sd:)
exec rustc "$@"
RUSTC
chmod +x "$root/libexec/rustc"

# Pre-build `LakeOptions` (workspace resolver) and `LeapServer` (LSP adapter) over this release's toolchain so
# first-run `leap build` and `lake serve` materialize their sets without compiling from source.
LEAP_TOOLCHAIN=$root/toolchain ELAN_HOME=$root/elan PATH=$root/libexec:$PATH \
  "$root/bin/leap-elab" bundle-programs "$root/programs"

python3 - "$root/metadata.json" "$tag" "$revision" "$set" "$lean_toolchain" <<'META'
import json, sys
from pathlib import Path
out, tag, revision, set_, toolchain = sys.argv[1:]
s = Path(set_)
Path(out).write_text(json.dumps({
    "tag": tag,
    "revision": revision,
    "platform": "linux-x86_64",
    "toolchain": toolchain,
    "artifactFormat": (s / "format").read_text().strip(),
    "leapmetaKey": (s / "leapmeta-key").read_text().strip(),
}, indent=1) + "\n")
META

# The build's record: the binaries as the tarball has them, and what made them.
(cd "$repo/leap" && rustc -vV > "$stage/rustc-vV" && cargo -V > "$stage/cargo-V" &&
  rustup component list --installed > "$stage/rustup-components")
env "${build_env[@]}" python3 - "$stage/build.json" "$repo/leap" "$root/bin" "$stage" "${cargo_args[@]}" <<'RECORD'
import hashlib, json, os, re, subprocess, sys, tomllib
from pathlib import Path
out, elab, bin_, stage, *cargo_args = sys.argv[1:]
rustc = dict(l.split(': ', 1) for l in Path(stage, 'rustc-vV').read_text().splitlines()[1:] if ': ' in l)
rustc['version'] = Path(stage, 'rustc-vV').read_text().splitlines()[0]
# The toolchain's installed components: one present or not changes what the build embeds (rust-src, the paths of the
# standard library's sources in debug info).
rustc['components'] = Path(stage, 'rustup-components').read_text().split()
profiles = tomllib.loads(Path(elab, 'Cargo.toml').read_text())['profile']
# `measure` and what it inherits from Cargo.toml (`release`; cargo's own defaults beneath are the toolchain's).
profile = {'measure': profiles['measure'], 'release': profiles.get('release', {})}
# The environment's settings of the build, where set, by name: the toolchain and wrappers, codegen flags, the profile and
# target overrides cargo reads, the C toolchain build scripts use, and the release's own. Nothing else of the environment
# is recorded (it may hold credentials, such as cargo's registry tokens).
read = re.compile(r'^(RUSTFLAGS|CARGO_ENCODED_RUSTFLAGS|CARGO_BUILD_RUSTFLAGS|CARGO_BUILD_TARGET|RUSTC|RUSTC_WRAPPER|'
                  r'RUSTC_WORKSPACE_WRAPPER|RUSTC_BOOTSTRAP|RUSTUP_TOOLCHAIN|CARGO_PROFILE_(MEASURE|RELEASE)_[A-Z_]+|'
                  r'CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_(LINKER|RUSTFLAGS)|CARGO_INCREMENTAL|CC|CXX|AR|CFLAGS|CXXFLAGS|'
                  r'LDFLAGS|SOURCE_DATE_EPOCH|LEAP_VERSION|LEAP_COMMIT)$')
def elf(path):
    data = Path(path).read_bytes()
    notes = subprocess.run(['readelf', '-n', path], capture_output=True, text=True, check=True).stdout
    comment = subprocess.run(['readelf', '-p', '.comment', path], capture_output=True, text=True, check=True).stdout
    return {'sha256': hashlib.sha256(data).hexdigest(), 'size': len(data),
            'buildId': re.search(r'Build ID: ([0-9a-f]+)', notes).group(1),
            'rustc': re.search(r'(rustc version [^\n]*)', comment).group(1).strip()}
Path(out).write_text(json.dumps({
    'cargo': {'directory': elab, 'command': ['cargo', *cargo_args], 'version': Path(stage, 'cargo-V').read_text().strip()},
    'rustc': rustc,
    'target': rustc['host'],
    'profile': profile,
    'environment': {k: v for k, v in sorted(os.environ.items()) if read.match(k)},
    'binaries': {b: elf(Path(bin_, b)) for b in ['leap-elab', 'leap-launch']},
}, indent=1) + '\n')
RECORD

mkdir -p "$out"
tar -C "$stage" -czf "$out/$name.tar.gz" "$name"
cp "$root/metadata.json" "$stage/build.json" "$stage/cargo-build.log" "$out/"
(cd "$out" && sha256sum "$name.tar.gz" > SHA256SUMS)
echo "release/build.sh: $out/$name.tar.gz ($(du -h "$out/$name.tar.gz" | cut -f1))"
