#!/usr/bin/env bash
# bench/gate/shard-fixtures.sh OUT: the elaborator's checkpoint and fixture tests (leap/tests/checkpoints.rs, run by
# bench/gate/checkpoints.sh) on the merge, into OUT/checkpoints, then OUT/fixtures.json (fixtures_verdict.py): whether the run completed and
# accounts for its failures, how many passed, the failing tests each with its first line, and apart from them the tests that stopped only for
# want of stock's export of a new fixture, which validation's fixtures part makes (fixture-stock.py): until it has, such
# a test is unchecked, not failed. The merge queue's fixtures job (bench/ci/job.sh) judges OUT/fixtures.json.
set -uo pipefail
out=$1
mkdir -p "$out"
bash bench/gate/checkpoints.sh "$out/checkpoints"
python3 -B bench/gate/fixtures_verdict.py "$out/checkpoints" > "$out/fixtures.json"
