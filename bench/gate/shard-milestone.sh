#!/usr/bin/env bash
# bench/gate/shard-milestone.sh SHAPE OUT REFERENCE: the memory milestone's matched measurements on one VM, in the measured
# checkout (stateless-run's, profile milestone:REFERENCE), in the order head, reference, reference, head: this
# checkout's leap build of SHAPE (bench/memory-milestone/run.sh) into OUT, the earlier revision REFERENCE's into
# OUT/reference and OUT/reference-2, and this checkout's again into OUT/repeat. The reference is the checkout of it alone
# that stateless-run made (/home/agent/milestone-reference), its measured build (bench/measure-build.sh, its log
# OUT/reference-build.log), measured by this checkout's run.sh. Each order pairs a head and a reference measurement next
# to each other (head first, then head second), so that a host whose load changes over the hours slows both sides of
# one of them (verdict.py, nightly-bisect.py). Each measurement has a home and caches of its own (run.sh's). REFERENCE
# `none`: the head's measurement alone. The exit status is the head's first measurement's.
set -uo pipefail
shape=$1 out=$2 reference=$3
here=$(pwd)
status=0
bash bench/memory-milestone/run.sh leap "$shape" "$out" || status=$?
if [ "$reference" != none ]; then
  log=$out/reference-build.log ref=/home/agent/milestone-reference
  head_bin=$(mktemp -d)
  # The reference builds in this checkout's target directory (its dependencies compiled already), from this checkout's
  # LeapMeta build, which lake brings up to the reference's; this checkout's binaries are kept aside for its repeat.
  cp -a "$here/leap/target/measure/leap-elab" "$here/leap/target/measure/leap-launch" "$head_bin/"
  ref_crate=$([ -f "$ref/leap/Cargo.toml" ] && echo leap || echo elab)
  if [ "$(git -C "$ref" rev-parse HEAD 2> "$log")" = "$reference" ] &&
     cp -a "$here/leap/lean-meta/.lake" "$ref/$ref_crate/lean-meta/" &&
     bash bench/measure-build.sh "$ref" "$here/leap/target" >> "$log" 2>&1 &&
     mkdir -p "$ref/$ref_crate/target/measure" &&
     cp -a "$here/leap/target/measure/leap-elab" "$here/leap/target/measure/leap-launch" "$ref/$ref_crate/target/measure/"; then
    for side in reference reference-2; do
      (cd "$ref" && bash "$here/bench/memory-milestone/run.sh" leap "$shape" "$out/$side") >> "$log" 2>&1 ||
        echo "shard-milestone.sh: the reference's measurement into $side exited $?" >> "$log"
    done
  else
    echo "shard-milestone.sh: no measured build of the reference $reference" >> "$log"
  fi
  cp -a "$head_bin/leap-elab" "$head_bin/leap-launch" "$here/leap/target/measure/"
  bash bench/memory-milestone/run.sh leap "$shape" "$out/repeat" >> "$log" 2>&1 ||
    echo "shard-milestone.sh: the head's repeat exited $?" >> "$log"
fi
exit "$status"
