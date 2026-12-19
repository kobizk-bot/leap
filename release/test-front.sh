#!/usr/bin/env bash
# release/test-front.sh LEAP_ELAB: tests install.sh, the version-free front (leap-launch) and leap's `update` and
# `toolchain` commands (LEAP_ELAB, a built leap-elab with leap-launch beside it) against stub releases at file:// URLs,
# laid out as the repository's files and GitHub's release downloads, in a scratch HOME: an install of the layout before
# the Lean version was in it moving over, each project running its Lean version's newest release, a missing one
# installed on first use, an unsupported one refused, `leap update` and `--prune` across Lean versions, and
# `leap toolchain remove` moving `current`.
set -euo pipefail
elab=$(realpath "$1")
launch=$(dirname "$elab")/leap-launch
[ -x "$launch" ] || { echo "release/test-front.sh: missing leap-launch beside $elab" >&2; exit 1; }
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
site=$tmp/site
export HOME=$tmp/home LEAP_RELEASE_URL=file://$site LEAP_DOWNLOAD_URL=file://$site/download LEAP_TEST_ELAB=$elab
export PATH=/usr/local/bin:/usr/bin:/bin
unset LEAP_HOME ELAN_HOME LEAP_GITHUB_TOKEN
mkdir -p "$site/release" "$site/download" "$HOME"
cp "$here/../install.sh" "$site/"

fail() { echo "release/test-front.sh: $*" >&2; exit 1; }
expect() { [ "$1" = "$2" ] || fail "$3: got '$1', expected '$2'"; }

# A stub release, published and listed: its commands print their name, their release's tag and their arguments;
# `leap`'s `update` and `toolchain` run LEAP_ELAB.
stub() {
  local tag=$1 lean=$2 name=leap-$1-linux-x86_64
  local root=$tmp/build/$name dir=$site/download/$tag
  mkdir -p "$root/bin" "$root/toolchain" "$dir"
  cat > "$root/bin/leap" <<'STUB'
#!/usr/bin/env bash
name=${0##*/}
if [ "$name" = leap ]; then
  for arg in "$@"; do
    case $arg in
      update | self-update | toolchain) exec -a leap "$LEAP_TEST_ELAB" "$@" ;;
      -*) ;;
      *) break ;;
    esac
  done
fi
root=$(cd "$(dirname "$0")/.." && pwd -P)
echo "$name ${root##*/} $*"
STUB
  chmod 755 "$root/bin/leap"
  cp "$root/bin/leap" "$root/bin/lean"
  cp "$root/bin/leap" "$root/bin/lake"
  cp "$launch" "$root/bin/leap-launch"
  tar -C "$tmp/build" -czf "$dir/$name.tar.gz" "$name"
  (cd "$dir" && sha256sum "$name.tar.gz" > SHA256SUMS)
  bash "$here/index.sh" "$site/release" "$tag" "$lean"
}
project() { mkdir -p "$tmp/$1/sub" && echo "leanprover/lean4:v$2" > "$tmp/$1/lean-toolchain"; }

active=$(sed -n 's/^leanprover\/lean4:v//p' "$here/../leap/lean-meta/lean-toolchain")
[ -n "$active" ] || fail "could not read Lean version from leap/lean-meta/lean-toolchain"
active_series=${active%.*}

# Publish the active Lean version first so release/index.sh's active-release check passes on every stub.
stub "$active_series-0.6" "$active"
stub v0.1.5 4.35.0
stub 4.35-0.6 4.35.0
project p35 4.35.0
project p_active "$active"
project p30 4.30.0

# An install of the layout before the Lean version was in it: releases/TAG, bin/leap a link into current.
mkdir -p "$HOME/.leap/releases" "$HOME/.leap/bin" "$HOME/.cache/leap/toolchains"
tar -C "$HOME/.leap/releases" -xzf "$site/download/v0.1.5/leap-v0.1.5-linux-x86_64.tar.gz"
mv "$HOME/.leap/releases/leap-v0.1.5-linux-x86_64" "$HOME/.leap/releases/v0.1.5"
ln -s releases/v0.1.5 "$HOME/.leap/current"
ln -s ../current/bin/leap "$HOME/.leap/bin/leap"

# Installing the first release under the `<Lean version>-0.<n>` scheme migrates releases/v0.1.5 and installs the front.
sh "$site/install.sh" 4.35-0.6 > /dev/null
leap=$HOME/.leap/bin/leap
[ -f "$leap" ] && [ ! -L "$leap" ] || fail "bin/leap is not the front"
[ "$(head -c 4 "$leap" | od -An -c | tr -d ' ')" = '177ELF' ] || fail "bin/leap is not an ELF binary"
[ ! -e "$HOME/.leap/releases" ] && [ -x "$HOME/.leap/toolchains/4.35.0/v0.1.5/bin/leap" ] || fail "releases/ did not move"
expect "$(readlink "$HOME/.leap/current")" toolchains/4.35.0/4.35-0.6 "current after the update"
for command in leap lean lake; do
  expect "$(readlink "$HOME/.leap/front/bin/$command")" ../../bin/leap "front/bin/$command"
done

# Each project runs its Lean version's newest release, under the name the front is run as.
expect "$(cd "$tmp/p35" && "$leap" build X)" "leap 4.35-0.6 build X" "leap in a Lean 4.35.0 project"
expect "$(cd "$tmp/p35/sub" && "$HOME/.leap/front/bin/lake" serve)" "lake 4.35-0.6 serve" "lake below a Lean 4.35.0 project"
expect "$(cd "$tmp/p35" && "$HOME/.leap/front/bin/lean" --version)" "lean 4.35-0.6 --version" "lean in a Lean 4.35.0 project"
expect "$(cd "$tmp" && "$leap" -d p35 build)" "leap 4.35-0.6 -d p35 build" "leap -d"
expect "$(cd "$tmp" && "$leap" -q --dir=p35/sub build)" "leap 4.35-0.6 -q --dir=p35/sub build" "leap --dir="
expect "$(cd "$tmp" && "$leap" --version)" "leap 4.35-0.6 --version" "leap outside a project"

# A Lean version without its toolchain installed: installed on first use. Its line is newer: current moves to it.
expect "$(cd "$tmp/p35" && "$leap" -j 4 -d ../p_active build 2> /dev/null)" "leap $active_series-0.6 -j 4 -d ../p_active build" "first use of Lean $active"
expect "$(readlink "$HOME/.leap/current")" "toolchains/$active/$active_series-0.6" "current after installing Lean $active"
expect "$(readlink "$HOME/.cache/leap/toolchains/leanprover--lean4---v$active")" "$HOME/.leap/toolchains/$active/$active_series-0.6/toolchain" "toolchain link"

# A Lean version leap has no release for: refused with the ones it has.
if out=$(cd "$tmp/p30" && "$leap" build 2>&1); then fail "Lean 4.30.0 was not refused: $out"; fi
case $out in *"leap has no release for Lean 4.30.0: it supports Lean 4.35.0, $active"*) ;; *) fail "refusal: $out" ;; esac

# `leap update` updates each installed Lean version; `--prune` keeps the newest of each and current.
stub 4.35-0.7 4.35.0
out=$(cd "$tmp/p35" && "$leap" update)
case $out in *"Lean 4.35.0: updated leap from 4.35-0.6 to 4.35-0.7."*"Lean $active: leap is up to date ($active_series-0.6)."*) ;; *) fail "update: $out" ;; esac
expect "$(readlink "$HOME/.leap/current")" "toolchains/$active/$active_series-0.6" "current after the update of Lean 4.35.0"
expect "$(cd "$tmp/p35" && "$leap" build)" "leap 4.35-0.7 build" "leap after the update"
"$leap" update --prune > /dev/null
expect "$(ls "$HOME/.leap/toolchains/4.35.0")" 4.35-0.7 "Lean 4.35.0 after --prune"

# `leap toolchain remove` of current's Lean version moves current to the newest left.
out=$("$leap" toolchain list)
case $out in *"Lean 4.35.0: 4.35-0.7"*"Lean $active: $active_series-0.6 (current)"*"Lean $active: $active_series-0.6 (active)"*) ;; *) fail "list: $out" ;; esac
"$leap" toolchain remove "$active" > /dev/null
expect "$(readlink "$HOME/.leap/current")" toolchains/4.35.0/4.35-0.7 "current after removing Lean $active"
expect "$(cd "$tmp" && "$leap" --version)" "leap 4.35-0.7 --version" "leap outside a project after the removal"
if "$leap" toolchain remove 4.35.0 2> /dev/null; then fail "the only Lean version was removed"; fi
echo "release/test-front.sh: ok"
