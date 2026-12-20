#!/usr/bin/env bash
# lane-run bench/gate/shard-projects.sh OUT [MODULE...]: the CI's project builds, on one gate VM in the candidate's
# checkout: CompPoly's, CompStark's and Aeneas's guard modules (bench/file-build/guards.txt), or of them MODULEs (each
# project's by its name's first component), with the project modules they import, the three at once, each over its
# project's published dependency set (main's artifacts of Mathlib and the packages below it, so that only the project's
# own modules elaborate), as the landing guard builds them (validate-part.sh guard-P): OUT/files/P.
set -uo pipefail
out=$1
shift
mkdir -p "$out"
status=0
pids=()
for p in comppoly compstark aeneas; do
  prefixes=$(awk -v p="$p" '$1 == p {split($2, n, "."); seen[n[1]]=1} END {for (k in seen) print k}' bench/file-build/guards.txt | paste -sd'|' -)
  if [ $# = 0 ]; then
    mapfile -t targets < <(awk -v p="$p" '$1 == p {print $2}' bench/file-build/guards.txt)
  else
    mapfile -t targets < <(printf '%s\n' "$@" | grep -E "^($prefixes)\.")
  fi
  [ ${#targets[@]} != 0 ] || continue
  bash bench/validate-part.sh . "$out" "guard-$p" "${targets[@]}" > "$out/projects-$p.log" 2>&1 &
  pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid" || status=1; done
# OUT/files keeps each project's statuses and logs; drop build artifacts so lane-run does not copy them back.
if [ -d "$out/files" ]; then
  find "$out/files" -mindepth 2 -type f ! -name status.jsonl -delete
  find "$out/files" -mindepth 2 -type l -delete
fi
exit "$status"
