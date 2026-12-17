#!/usr/bin/env bash
# restage-check.sh OUT P: file-build project P (validate-part.sh's files-P) three times, its zygote's kernel worker
# restaging never, after every few modules it installs, and at the default threshold (LEAP_KERNEL_RESTAGE_BYTES), and
# compare the builds' artifact digests module by module; exits 1 when any differs. Each build's restages are counted
# from its log. Run it on a VM: bash bench/restage-check.sh OUT P.
set -uo pipefail
out=$1
p=$2
here=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$out"
for config in never:18446744073709551615 often:4096 default:; do
  name=${config%%:*}
  bytes=${config#*:}
  if [ -n "$bytes" ]; then export LEAP_KERNEL_RESTAGE_BYTES=$bytes; else unset LEAP_KERNEL_RESTAGE_BYTES; fi
  bash "$here/bench/validate-part.sh" "$here" "$out/$name" "files-$p" > "$out/$name.part.log" 2>&1
  python3 - "$out/$name/files/$p/status.jsonl" "$out/$name.artifacts" <<'PY'
import json, sys
status, out = sys.argv[1:]
rows = [json.loads(line) for line in open(status)]
open(out, 'w').write(''.join(f"{r['module']} {r.get('status')} {r.get('artifact')}\n" for r in sorted(rows, key=lambda r: r['module'])))
PY
  echo "$name: $(wc -l < "$out/$name.artifacts") modules, $(grep -c '^kernel restage [0-9]*: ' "$out/$name/files/$p.log") restages, $(grep -c 'restage .* skipped' "$out/$name/files/$p.log") skipped"
done
status=0
for name in often default; do
  if cmp -s "$out/never.artifacts" "$out/$name.artifacts"; then
    echo "$name: every artifact identical to never restaging"
  else
    echo "$name: artifacts differ from never restaging:"
    diff "$out/never.artifacts" "$out/$name.artifacts" | head -20
    status=1
  fi
done
exit $status
