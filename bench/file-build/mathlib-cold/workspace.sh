# workspace.sh, sourced by mathlib-cold.sh and bench/breadth/screen.sh: cold_workspace, the cold build's workspace in
# WORK (the caller's, which it removes): the workspace targets (WORK/targets.txt), the project at its pins with its
# packages and their native inputs (project), and leap from REPO's release build with its native library under the
# toolchain set of REPO's LeapMeta (WORK/bin), run in the sandbox (sandbox, sandboxed.sh, over cache). It reads out,
# mathlib, modules, workspace, olean, repo, shared, toolchain and work, and writes OUT/inputs.txt, OUT/workspace.txt
# and OUT/native.log.
cold_workspace() {
key=$(python3 -B "$repo/bench/remote/leapmeta-key.py" dir HEAD)
base=$shared/deps/leap/$key
expected=$(python3 -B "$repo/bench/remote/leapmeta-key.py" rev HEAD)
if [ ! -s "$base/format" ] || [ ! -x "$base/bin/cadical" ] ||
    [ "$(cat "$base/leapmeta-key" 2>/dev/null)" != "$expected" ]; then
  printf 'Shared generation %s needs toolchain %s with matching LeapMeta and cadical.\n' \
    "$REMOTE_SHARED_GENERATION" "$key" >&2
  exit 1
fi
if [ -n "$modules" ]; then
  python3 - "$modules" "$work/targets.txt" <<'TARGETS'
from pathlib import Path
import sys

source, out = map(Path, sys.argv[1:])
targets = [line.strip() for line in source.read_text().splitlines() if line.strip()]
if not targets or any(len(target.split()) != 1 for target in targets):
    raise SystemExit(f"{source}: expected one workspace target per line")
if len(set(targets)) != len(targets):
    raise SystemExit(f"{source}: duplicate workspace targets")
out.write_text("\n".join(targets) + "\n")
TARGETS
elif [ "$mathlib" = none ]; then
  printf 'A workspace without Mathlib needs its MODULES.\n' >&2
  exit 1
else
  printf 'Mathlib\n' > "$work/targets.txt"
fi
cp "$work/targets.txt" "$out/targets.txt"
case "$workspace" in
  '') reference=mathlib ;;
  projects/CompPoly) reference=comppoly ;;
  projects/CompStark) reference=compstark ;;
  aeneas-lib/backends/lean) reference=aeneas ;;
  projects/Clean) reference=clean ;;
  projects/Duper) reference=duper ;;
  projects/veil) reference=veil ;;
  projects/Strata) reference=strata ;;
  projects/Physlib) reference=physlib ;;
  projects/grh/grh) reference=grh ;;
  projects/formal-mathfin) reference=mathfin ;;
  projects/kernel-aeneas/kernel/verification/aeneas/lean) reference=kernel-aeneas ;;
  *) printf 'Unknown cold build workspace %s.\n' "$workspace" >&2; exit 1 ;;
esac

# Fetch tracked source files at each pinned commit through Git's local transport.
export GIT_ALLOW_PROTOCOL=file
if [ -z "$workspace" ]; then
  source_repo=$shared/ml-check
  project_root=$work/Mathlib
  project=$project_root
  revision=$mathlib
  packages=$shared/projects/CompPoly/.lake/packages
else
  source=$shared/$workspace
  source_repo=$(git -C "$source" rev-parse --show-toplevel)
  project_root=$work/project
  project=$(realpath -m "$project_root/$(realpath --relative-to="$source_repo" "$source")")
  revision=$(git -C "$source_repo" rev-parse HEAD)
  packages=$source/.lake/packages
fi
printf 'Leap %s\nMathlib %s\nGeneration %s\nToolchain %s\nWorkspace %s\nProject %s\nOleans %s\n' \
  "$(git rev-parse HEAD)" "$mathlib" "$REMOTE_SHARED_GENERATION" "$key" "$reference" "$revision" "${olean:-none}" |
  tee "$out/inputs.txt"
git init -q "$project_root"
git -C "$project_root" fetch -q --depth=1 "$source_repo" "$revision"
git -C "$project_root" checkout -q --detach FETCH_HEAD
git -C "$project_root" remote add origin "$(git -C "$source_repo" remote get-url origin)"
test "$(cat "$project/lean-toolchain")" = "$LEAN_TOOLCHAIN"
test ! -e "$project/.lake"
python3 - "$project" "$packages" "$olean" <<'PACKAGES'
import json
from pathlib import Path
import subprocess
import sys

project, pinned = map(Path, sys.argv[1:3])
olean = sys.argv[3] == "olean"

def git(checkout, *args):
    subprocess.run(["git", "-C", checkout, *args], check=True)

manifest = json.loads((project / "lake-manifest.json").read_text())
packages = project / manifest["packagesDir"]
packages.mkdir(parents=True)
for package in manifest["packages"]:
    if package["type"] == "path":
        continue
    name = package["name"]
    # Lake renders escaped names in the manifest and uses the unescaped name for the directory.
    if name.startswith("«") and name.endswith("»"):
        name = name[1:-1]
    revision = package["rev"]
    source = (pinned / name).resolve()
    actual = subprocess.check_output(["git", "-C", source, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise SystemExit(f"{source}: expected pinned revision {revision}, found {actual}")
    checkout = packages / name
    git(packages, "init", "-q", checkout)
    git(checkout, "fetch", "-q", "--depth=1", source, revision)
    git(checkout, "checkout", "-q", "--detach", "FETCH_HEAD")
    git(checkout, "remote", "add", "origin", package["url"])
    # Stock's build of the package, hard-linked (the shared data's roots are hidden from the build): nothing writes to it.
    if olean and (source / ".lake/build").is_dir():
        (checkout / ".lake").mkdir()
        subprocess.run(["cp", "-RlL", source / ".lake/build", checkout / ".lake/build"], check=True)
PACKAGES
# Stock's build of the root package.
if [ -n "$olean" ]; then
  root_build=$shared/$workspace/.lake/build
  [ -n "$workspace" ] || root_build=$source_repo/.lake/build
  test -d "$root_build"
  mkdir -p "$project/.lake"
  cp -RlL "$root_build" "$project/.lake/build"
fi
# The packages' downloaded native inputs (native-inputs.txt), which the build cannot fetch.
while read -r input_workspace input_package input_path; do
  case "$input_workspace" in ''|'#'*) continue ;; esac
  [ "$input_workspace" = "$workspace" ] || continue
  input_target=$project/.lake/packages/$input_package/$input_path
  mkdir -p "$(dirname "$input_target")"
  cp -a "$packages/$input_package/$input_path" "$input_target"
done < "$repo/bench/file-build/mathlib-cold/native-inputs.txt"
# The sources whose coverage the build's audit checks: Mathlib's, or a workspace without Mathlib's root package's.
if [ "$mathlib" = none ]; then
  if [ -e "$project/.lake/packages/mathlib" ]; then
    printf 'Workspace %s has Mathlib: give its PIN.\n' "$workspace" >&2
    exit 1
  fi
  sources=$project
  scope_sources=package
else
  sources=$project
  if [ -n "$workspace" ]; then
    sources=$project/.lake/packages/mathlib
  fi
  if [ "$(git -C "$sources" rev-parse HEAD)" != "$mathlib" ]; then
    printf 'Expected Mathlib revision %s in %s.\n' "$mathlib" "$sources" >&2
    exit 1
  fi
  scope_sources=mathlib
fi
printf '%s\n' "$project" > "$out/workspace.txt"

mkdir -p "$work/cache/toolchains" "$work/empty" "$work/tmp" "$work/bin" "$work/elan/toolchains/$toolchain"
ln -s "$base" "$work/cache/toolchains/$toolchain"
# leap, and the launcher it writes executables from (`launch::write_executable`: `leap-launch` beside it).
cp --reflink=auto "$repo/leap/target/release/leap-elab" "$repo/leap/target/release/leap-launch" "$work/bin/"
ln -s leap-elab "$work/bin/leap"
# The toolchain's native library ships with leap, as stock's libleanshared ships with its toolchain: built for this
# binary from the toolchain set before the build, next to the binary, where the build loads it.
LEAP_TOOLCHAIN=$base "$repo/leap/native.sh" "$work/bin/leap-elab" > "$out/native.log" 2>&1
cache=$(readlink -m "$HOME/.cache/leap")
mkdir -p "$cache"
stock_elan=${ELAN_HOME:-$HOME/.elan}
sandbox=("$repo/bench/file-build/mathlib-cold/sandboxed.sh" "$work" "$cache" "$stock_elan" "$shared")
}
