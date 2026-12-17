#!/usr/bin/env bash
# cadical.sh SET PREVIOUS: cadical, the SAT solver `bv_decide` runs, in the toolchain set SET as SET/bin/cadical (and
# SET/bin/cadical.commit, the source commit), where `bv_decide` finds it beside the runtime's `IO.appPath`, SET/bin/lean,
# as in stock's installation. Built from cadical's source at the revision Lean 4.35's toolchain builds (CMakeLists.txt:
# rel-2.1.2) with its flags (src/cadical.mk), or copied from the set PREVIOUS when PREVIOUS has that commit's.
set -euo pipefail
set=$1 previous=$2
tag=rel-2.1.2 commit=3ff42f04384489916f017acd6d5e7cbfa7257be7
mkdir -p "$set/bin"
# The build runs in the clone: SET as an absolute path.
set=$(cd "$set" && pwd)
if [ "$(cat "$previous/bin/cadical.commit" 2> /dev/null)" = "$commit" ]; then
  cp "$previous/bin/cadical" "$set/bin/cadical"
  echo "$commit" > "$set/bin/cadical.commit"
  exit 0
fi
src=$(mktemp -d)
trap 'rm -rf "$src"' EXIT
git clone --quiet --depth 1 --branch "$tag" https://github.com/arminbiere/cadical "$src/cadical"
got=$(git -C "$src/cadical" rev-parse HEAD)
[ "$got" = "$commit" ] || { echo "cadical.sh: $tag is $got, not $commit" >&2; exit 1; }
cd "$src/cadical"
# src/cadical.mk: every source but the model-based tester's, `-std=c++11 -O3 -DNDEBUG -DNBUILD`, with the toolchain's
# `-DNCLOSEFROM`.
ls src/*.cpp | grep -v mobical | xargs -P "$(nproc)" -I{} sh -c \
  'c++ -std=c++11 -O3 -DNDEBUG -DNBUILD -DNCLOSEFROM -c "$1" -o "$(basename "$1" .cpp).o"' _ {}
c++ -o "$set/bin/cadical" *.o
echo "$commit" > "$set/bin/cadical.commit"
