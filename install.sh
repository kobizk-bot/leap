#!/bin/sh
# install.sh [TAG]: install leap, the release TAG (the latest one by default), into $LEAP_HOME (~/.leap):
#   curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh
#   curl -fsSL https://raw.githubusercontent.com/zksecurity/leap/main/install.sh | sh -s -- 4.35-0.6
# A release is a leap toolchain for one Lean version (LEAN, e.g. 4.35.0, from the site's tags.txt). It downloads the
# release's tarball, checks it against the release's SHA256SUMS, unpacks it into $LEAP_HOME/toolchains/LEAN/TAG, makes
# it $LEAP_HOME/current when LEAN is the newest line installed, and links its toolchain set where leap reads it
# (~/.cache/leap/toolchains/leanprover--lean4---vLEAN). It installs the site's version-free front (front.sh) as
# $LEAP_HOME/bin/leap, which runs each project's Lean version's toolchain, and as the `lean`, `lake` and `leap` of
# $LEAP_HOME/front/bin; puts $LEAP_HOME/bin on PATH in new shells (the user's POSIX shell profiles, and fish's conf.d),
# and, with elan installed, links $LEAP_HOME/front as the elan toolchain `leap`. Then `leap build` in a project on a
# Lean version leap has builds it, as `lake build` does. Releases an earlier install put
# in $LEAP_HOME/releases/TAG (all of Lean 4.35.0) move to $LEAP_HOME/toolchains/4.35.0/TAG.
# leap needs Linux on x86_64 with AVX2 (x86-64-v3), git, a C compiler (`cc`, for projects with C code) and `nm`.
set -eu
url=${LEAP_RELEASE_URL:-https://leap.mitscha-baude.at}
home=${LEAP_HOME:-$HOME/.leap}

fail() { echo "install.sh: $*" >&2; exit 1; }
[ "$(uname -s)" = Linux ] && [ "$(uname -m)" = x86_64 ] || fail "leap runs on Linux x86_64 only"
grep -qw avx2 /proc/cpuinfo || fail "leap needs a CPU with AVX2 (x86-64-v3)"
for tool in curl tar sha256sum git cc nm; do
  command -v "$tool" > /dev/null || fail "leap needs $tool; install it first"
done

tag=${1:-$(curl -fsSL "$url/latest")}
case $tag in v[0-9]* | [0-9]*.*-[0-9]*.*) ;; *) fail "not a release tag: $tag" ;; esac
lean=$(curl -fsSL "$url/tags.txt" | awk -v t="$tag" '$1 == t {print $2; exit}')
[ -n "$lean" ] || fail "no release $tag at $url (its tags.txt)"
toolchain=leanprover--lean4---v$lean
name=leap-$tag-linux-x86_64
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "Downloading leap $tag"
curl -fSL --progress-bar -o "$tmp/$name.tar.gz" "$url/releases/$lean/$tag/$name.tar.gz"
echo "Verifying and extracting leap $tag..."
curl -fsSL -o "$tmp/SHA256SUMS" "$url/releases/$lean/$tag/SHA256SUMS"
(cd "$tmp" && sha256sum -c --quiet SHA256SUMS) || fail "the download does not match the release's SHA256SUMS"

# An earlier install's releases (releases/TAG, before the layout named the Lean version: all Lean 4.35.0) move to
# toolchains/4.35.0/TAG, with current and the toolchain link following them. Only a whole release moves, and never over
# one there already: an older leap left running by `leap update` may write a stub releases/TAG back after the move.
if [ -d "$home/releases" ]; then
  mkdir -p "$home/toolchains/4.35.0"
  for old in "$home"/releases/v*; do
    [ -d "$old" ] || continue
    if [ -x "$old/bin/leap" ] && [ ! -e "$home/toolchains/4.35.0/${old##*/}" ]; then
      mv "$old" "$home/toolchains/4.35.0/${old##*/}"
    else
      rm -rf "$old"
    fi
  done
  case $(readlink "$home/current" 2> /dev/null) in
    releases/*) ln -sfn "toolchains/4.35.0/$(readlink "$home/current" | cut -d/ -f2)" "$home/current"
      ln -sfn "$home/current/toolchain" "$HOME/.cache/leap/toolchains/leanprover--lean4---v4.35.0" ;;
  esac
  rm -rf "$home/releases"
fi

dir=$home/toolchains/$lean/$tag
mkdir -p "$home/toolchains/$lean" "$home/bin"
rm -rf "$dir.tmp"
mkdir "$dir.tmp"
tar -C "$dir.tmp" -xzf "$tmp/$name.tar.gz"
# Reinstalling a tag replaces the executable and the artifacts its commands open lazily.
if [ -d "$dir" ]; then
  (
    if ! flock -xn 9; then
      rm -rf "$dir.tmp"
      fail "$dir is in use; retry after its commands finish"
    fi
    rm -rf "$dir"
  ) 9< "$dir"
fi
mv "$dir.tmp/$name" "$dir"
rmdir "$dir.tmp"
# current is the newest line installed: it moves to this release unless that is of an older Lean version.
current_lean=$(readlink "$home/current" 2> /dev/null | cut -d/ -f2)
if [ -z "$current_lean" ] || [ "$(printf '%s\n%s\n' "$current_lean" "$lean" | sort -V | tail -n 1)" = "$lean" ]; then
  ln -sfn "toolchains/$lean/$tag" "$home/current"
fi
mkdir -p "$HOME/.cache/leap/toolchains"
ln -sfn "$dir/toolchain" "$HOME/.cache/leap/toolchains/$toolchain"

# The front, written beside its place and renamed into it (an earlier install's bin/leap was a link into current).
curl -fsSL -o "$home/bin/leap.tmp" "$url/front.sh" || fail "could not download $url/front.sh"
chmod 755 "$home/bin/leap.tmp"
mv -f "$home/bin/leap.tmp" "$home/bin/leap"
mkdir -p "$home/front/bin"
for command in leap lean lake; do
  ln -sfn ../../bin/leap "$home/front/bin/$command"
done

# leap's bin on PATH in new shells: a line in each POSIX shell profile the user has (~/.profile only when there is no
# other profile and no fish), and fish's own conf.d file when fish is the login shell or configured.
line="export PATH=\"$home/bin:\$PATH\""
changed=
for profile in "$HOME/.bash_profile" "$HOME/.bashrc" "$HOME/.zshrc" "$HOME/.profile"; do
  [ -e "$profile" ] || continue
  grep -qxF "$line" "$profile" || printf '\n# leap\n%s\n' "$line" >> "$profile"
  changed="$changed ~/${profile#"$HOME/"}"
done
fish=
case ${SHELL:-} in *fish) fish=1 ;; esac
[ -d "$HOME/.config/fish" ] && fish=1
if [ -n "$fish" ]; then
  mkdir -p "$HOME/.config/fish/conf.d"
  printf '# leap\nfish_add_path %s\n' "$home/bin" > "$HOME/.config/fish/conf.d/leap.fish"
  changed="$changed ~/.config/fish/conf.d/leap.fish"
fi
if [ -z "$changed" ]; then
  printf '\n# leap\n%s\n' "$line" >> "$HOME/.profile"
  changed=" ~/.profile"
fi
case ${SHELL:-} in *fish) now="fish_add_path $home/bin" ;; *) now=$line ;; esac

# The front is an elan toolchain: linked as `leap`, so that editors run leap's language server, of the project's Lean
# version, in a project whose active elan toolchain is `leap`.
# `leap update` runs this under leap's launcher, whose ELAN_HOME is the release's own elan directory (for Lake): the
# user's elan is the one outside $LEAP_HOME.
case ${ELAN_HOME:-} in "$home"/*) unset ELAN_HOME ;; esac
elan=$(command -v elan 2> /dev/null || true)
if [ -z "$elan" ] && [ -x "${ELAN_HOME:-$HOME/.elan}/bin/elan" ]; then
  elan="${ELAN_HOME:-$HOME/.elan}/bin/elan"
fi
if [ -n "$elan" ]; then
  # An earlier install's link (an upgrade, a re-run) is replaced: elan refuses to link over one.
  "$elan" toolchain uninstall leap > /dev/null 2>&1 || true
  "$elan" toolchain link leap "$home/front" > /dev/null
  echo "Linked it as the elan toolchain \`leap\`: \`elan override set leap\` in a project makes its editor use leap."
fi
echo "Installed leap $tag in $dir: \`leap build\` in a Lean $lean project builds it."
echo "Added leap to PATH for new shells in$changed; for this shell, run: $now"
