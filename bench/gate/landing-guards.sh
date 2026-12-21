#!/usr/bin/env bash
# The static checks on a candidate merged with its target, shared by land and PR checks.
set -euo pipefail
remote=$(dirname "$(readlink -f "$0")")
checked=$1 head=$2
python3 -B "$remote/reverts.py" "$checked" "$head" || exit 1
# Generated call stubs (calls.rs) that a text merge of two sides' calls left pointing at other rows compile, and
# fail at run time.
python3 -B "$remote/../gate/calls-check.py" "$head" >&2 ||
  { echo "land: after the merge, calls.rs does not match calls.list (above): regenerate it on your VM, commit, push and run land again" >&2; exit 1; }
# The heartbeat ratchet: every place leap charges, counts, sets or reads heartbeats is in bench/gate/heartbeats.tsv,
# whose changes carry a reason naming lab/ideas/heartbeats.md and go through the orchestrator.
python3 -B "$remote/../gate/heartbeat-check.py" check "$checked" "$head" >&2 ||
  { echo "land: the heartbeat sites changed (above): heartbeat differences are fixed by the proper metric, never by tuning a charge for a case; ask the orchestrator" >&2; exit 1; }
# Shell scripts that do not parse fail only when something runs them, often a nightly hours after the landing.
python3 -B "$remote/../gate/shell-syntax.py" "$head" ||
  { echo "land: after the merge, these shell scripts do not parse (above): fix them and push again" >&2; exit 1; }
# The unsafe ratchet: no Rust file of the elaborator's crates has more `unsafe` sites or raw-object idioms than main's
# budget table gives it (a new file 0). A landing that lowers a count lowers its budget at the push (lower_budget).
over=$(python3 -B "$remote/../gate/unsafe-budget.py" check "$checked" "$head") || {
  echo "land: these files have more Rust \`unsafe\` sites or raw-object idioms (inc(, dec(, as O, .raw(), from_raw(, ctor_get() than their budget in bench/gate/unsafe-budget.tsv, which only the orchestrator raises: use the typed layer (Obj, Ref, views, prim!) instead, or ask the orchestrator for an exception:" >&2
  echo "$over" >&2
  exit 1
}
