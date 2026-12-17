#!/usr/bin/env bash
# run.sh MATHLIB [OPTION=VALUE...]: re-elaborate files.txt with Mathlib's options plus the
# given ones; one line per file with lean's exit code and number of errors.
#
# MATHLIB is a fully built Mathlib at 56a005855e. Run under `lake env` of a project whose
# LEAN_PATH holds the built Mathlib and its dependencies.
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "$1" && pwd); shift
: "${LEAN_PATH:?run under lake env}"
opts="$(cat "$here/../elaboration-profile/mathlib-options") ${*/#/-D}"
run() {
  out=$(timeout 600 lean $opts "$mathlib/$1" 2>&1); rc=$?
  echo "$1 rc=$rc errors=$(grep -c ': error' <<<"$out")"
}
export -f run; export mathlib opts
xargs -P12 -I{} bash -c 'run {}' < "$here/files.txt"
