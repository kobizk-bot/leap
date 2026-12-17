# Functions of the dependency lane (deps-lane.sh) and of the dependency sets' rebuild (deps-sets.sh), sourced after
# lib.sh, with OUT (the run's directory) in $out, the checkout in $tree and the checkout's shared-data series selected
# (lib.sh's shared_series).

# on_host PATH: the host's copy of PATH, a path the parts' VMs read: one in their copy of the shared data
# (/home/agent/code/leap-scratch) is in the series' working copy (SHARED) here.
on_host() { case $1 in /home/agent/code/leap-scratch/*) echo "$SHARED/${1#/home/agent/code/leap-scratch/}" ;; *) echo "$1" ;; esac; }

# dedupe SET: SET's artifacts become hard links to the same-named artifacts of the published set and other parts' sets.
dedupe() {
  python3 - "$1" "$SHARED/deps"/* "$out"/*/set <<'PY'
import os, sys
new, *others = sys.argv[1:]
have = {}
for o in others:
    d = os.path.join(o, 'artifacts')
    if os.path.realpath(o) != os.path.realpath(new) and os.path.isdir(d):
        for f in os.listdir(d):
            have.setdefault(f, os.path.join(d, f))
d = os.path.join(new, 'artifacts')
for f in os.listdir(d):
    p, q = os.path.join(d, f), have.get(f)
    if q and not os.path.samefile(p, q) and os.path.getsize(p) == os.path.getsize(q):
        os.unlink(p)
        os.link(q, p)
PY
}

# part P DEPS ENV...: part P over the set of part DEPS (none for core), with ENV for its remote-run. DEPS's set is this
# run's when the run has part DEPS (OUT/parts.txt), once that part has ended: a part whose DEPS part is incomplete is
# incomplete too. Otherwise it is the published one (deps_sets), which every VM has at the host's path; DEPS `leap` is
# the complete artifact toolchain set the run's revision reads (deps/leap/DIR, leapmeta-key.py), or the run's own when
# it has part leap (deps-part.sh: that set made over the run's lean part, our own Lean core). A part over a set made
# from our own Lean core (`leap`, or a set with a `toolchain` file) runs on that `leap` set, the only toolchain whose
# LeapMeta the revision's binary accepts and whose Lean core the set was built over. A part's end is
# OUT/P.ended, complete or not, however the part ends (it runs in a background subshell, whose EXIT trap writes it):
# its dependents wait for it.
part() {
  local p=$1 deps=$2 s try t input= toolchain=
  # shellcheck disable=SC2064 # the part's file now: the trap runs after part's locals are gone
  trap "touch '$out/$1.ended'" EXIT
  local leap=/home/agent/code/leap-scratch/deps/leap/$(python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$(git -C "$tree" rev-parse HEAD)")
  shift 2
  if [ -e "$out/$p.done" ]; then touch "$out/$p.ended"; return 0; fi
  if [ -n "$deps" ] && grep -qx "$deps" "$out/parts.txt"; then
    while [ ! -e "$out/$deps.ended" ]; do sleep 60; done
    if [ ! -e "$out/$deps.done" ]; then
      echo "$p: not built, $deps incomplete" >> "$out/timing.txt"
      touch "$out/$p.ended"
      return 0
    fi
    input=$out/$deps/set
    set -- "$@" "REMOTE_INPUT=$input"
  elif [ "$deps" = leap ]; then
    input=$leap
  elif [ -n "$deps" ]; then
    input=/home/agent/code/leap-scratch/deps/$(deps_sets | awk -v p="$deps" '$2 == p {print $1; exit}')
  fi
  # The parts after the run's own leap part (they wait for it through their inputs) run on its set.
  [ "$p" = leap ] || [ ! -e "$out/leap.done" ] || leap=$out/leap/set
  # Every part outside the core/toolchain bootstrap needs the artifact toolchain set of the run's revision: the leap
  # programs its build starts run on it (deps-part.sh installs it), and a part over our own Lean core builds on it.
  case $p in
    toolchain|core|lean|leap) ;;
    *)
      if [ ! -s "$(on_host "$leap")/format" ]; then
        echo "$p: not built, no artifact toolchain set $leap" >> "$out/timing.txt"
        touch "$out/$p.ended"
        return 0
      fi
      ;;
  esac
  [ "$deps" != leap ] && [ ! -s "$(on_host "$input")/toolchain" ] || toolchain=$leap
  # The run's own toolchain set reaches the VM as the run's sets do, as an input.
  case $toolchain in "$out"/*) [ "$toolchain" = "$input" ] || set -- "$@" "REMOTE_INPUT=$input:$toolchain" ;; esac
  local bootstrap=
  # A format rebuild's or new series' own stock seed is the first set of that format/version.
  if [[ "$p" = core || "$p" = lean ]] && { [ -s "$out/format-key" ] || { [ ! -s "$SHARED/deps/ours/format" ] && grep -qx toolchain "$out/parts.txt"; }; }; then
    while [ ! -e "$out/toolchain.ended" ]; do sleep 60; done
    if [ ! -e "$out/toolchain.done" ]; then
      echo "$p: not built, toolchain seed incomplete" >> "$out/timing.txt"
      touch "$out/$p.ended"
      return 0
    fi
    bootstrap=$out/toolchain/set
    set -- "$@" "REMOTE_INPUT=${input:+$input:}$bootstrap"
  fi
  t=$(date +%s)
  for try in 1 2; do
    s=0
    (cd "$tree" && env "$@" "$REMOTE_DIR/remote-run" bench/lanes/deps-part.sh "$out" "$p" "$input" "$bootstrap" "$toolchain") >> "$out/$p.remote.log" 2>&1 || s=$?
    if jq -e '.complete' "$out/$p/summary.json" > /dev/null 2>&1 && [ -s "$out/$p/set/modules.txt" ] &&
      [ -s "$out/$p/set/format" ] && [ "$s" != 255 ]; then
      dedupe "$out/$p/set" || echo "$p: its set is complete, but sharing its artifacts with the other sets failed" >> "$out/timing.txt"
      touch "$out/$p.done"
      # The dashboard's Aeneas end to end reads parts as they complete.
      python3 -B "$HOME/code/leap-internal/bench-internal/dashboard/collect.py" > /dev/null || true
      break
    fi
  done
  echo "$p: exit $s, $(( $(date +%s) - t )) s" >> "$out/timing.txt"
  touch "$out/$p.ended"
}

# deps_sets: the published sets, one NAME PART line each: deps/NAME is part PART's set (core's for our builds of Lean
# and Lake; toolchain's, stock's Lean core, for the builds over Lean core alone, such as the Lean test suite's; mathlib's
# for CompPoly and Aeneas; compstark-deps's for CompStark; strata-deps's and veil-deps's for Strata and Veil; lean's, our own build of Lean core with its IR, for the
# toolchain built by leap).
deps_sets() { printf '%s\n' 'core core' 'lean toolchain' 'comppoly mathlib' 'aeneas mathlib' 'compstark compstark-deps' 'strata strata-deps' 'veil veil-deps' 'ours lean'; }

# deps_stale: whether the set of any part the run completed differs from the published one in format or modules, or
# the run's toolchain set (part leap) from its revision's published one in its core-key, which the run's sets, the same
# as the published ones when its changes left our Lean core's build as it was, then record.
deps_stale() {
  local p part
  [ ! -e "$out/leap.done" ] || [ "$(cat "$out/leap/set/core-key")" = "$(cat "$SHARED/deps/leap/$(python3 -B "$HOME/code/leap/bench/leapmeta-key.py" dir "$(cat "$out/revision")")/core-key" 2> /dev/null)" ] || return 0
  while read -r p part; do
    [ -e "$out/$part.done" ] || continue
    [ "$(cat "$out/$part/set/format" "$out/$part/set/modules.txt" | sha256sum)" = \
      "$(cat "$SHARED/deps/$p/format" "$SHARED/deps/$p/modules.txt" 2> /dev/null | sha256sum)" ] || return 0
  done < <(deps_sets)
  return 1
}
