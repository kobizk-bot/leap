#!/usr/bin/env bash
# bench/ci/baseline.sh choose SET | take ID TAG: the published baseline of the CI's projects (release/README.md's binary
# cache: the nightly build of main's dependency modules of CompPoly, CompStark and Aeneas's Lean backend), which the
# core-tests job's project guards build over in place of the shared data's dependency sets when it fits the merge.
#   choose SET   whether it fits the merge whose artifact toolchain set is SET: main.json's producer and the latest
#                release (release/tags.txt's last line), whose binary takes the baseline, both have SET's Lean core and
#                artifact format. Prints "ID TAG", the producer's ID and the release, or nothing.
#   take ID TAG  in each project (PROJECTS), its packages cloned at its manifest's pins (shallow, from their remotes), TAG
#                installed with install.sh into a home of its own, and `leap cache get --baseline=ID` run by TAG's leap,
#                which writes and selects the project's set (.lake/leap/baselines, bench/project-set.sh reads it).
set -euo pipefail
scratch=$HOME/code/leap-scratch
PROJECTS="projects/CompPoly projects/CompStark aeneas-lib/backends/lean"
server=https://leap.mitscha-baude.at/cache
releases=https://github.com/zksecurity/leap/releases/download
case $1 in
  choose)
    set=$2
    [ -s "$set/modules.txt" ] && [ -s "$set/format" ] || exit 0
    core=$(grep -v '^LeapMeta' "$set/modules.txt" | sha256sum | cut -c1-64)
    format=$(cat "$set/format")
    read -r tag lean < <(tail -1 release/tags.txt)
    # A merge of another Lean version than the latest release's (next's, before its series ships) takes none.
    [ "$(sed -n 's/.*:v//p' leap/lean-meta/lean-toolchain)" = "$lean" ] || exit 0
    # Each request bounded: a stalled connection falls back to the shared data's sets well within the runner's wait.
    id=$(curl -fsS --max-time 30 "$server/$lean/$format/producers/main.json" | python3 -c 'import json, sys; print(json.load(sys.stdin)["buildId"])') || exit 0
    curl -fsS --max-time 30 "$server/$lean/$format/producers/$id.json" -o /tmp/baseline-producer.json || exit 0
    curl -fsSL --max-time 30 "$releases/$tag/metadata.json" -o /tmp/baseline-release.json || exit 0
    python3 - "$core" "$format" /tmp/baseline-producer.json /tmp/baseline-release.json <<'PY' || exit 0
import json, sys
core, format, producer, release = sys.argv[1], sys.argv[2], json.load(open(sys.argv[3])), json.load(open(sys.argv[4]))
sys.exit(not (producer['coreId'] == release['coreId'] == core and release['artifactFormat'] == format))
PY
    echo "$id $tag"
    ;;
  take)
    id=$2 tag=$3
    home=$HOME/.ci/release
    rm -rf "$home" && mkdir -p "$home"
    HOME=$home ELAN_HOME=$home/.elan sh install.sh "$tag" > "$home.install.log" 2>&1 || { cat "$home.install.log"; exit 1; }
    leap=$home/.leap/bin/leap
    pids=()
    for p in $PROJECTS; do
      (
        set -euo pipefail
        dir=$scratch/$p
        python3 - "$dir" <<'PY'
import json, os, subprocess, sys
dir = sys.argv[1]
for p in json.load(open(os.path.join(dir, 'lake-manifest.json')))['packages']:
    if p.get('type') != 'git':
        continue
    d = os.path.join(dir, '.lake/packages', p['name'])
    os.makedirs(d, exist_ok=True)
    git = lambda *a: subprocess.run(['git', '-C', d, *a], check=True, capture_output=True)
    git('init', '-q')
    git('remote', 'add', 'origin', p['url'])
    git('fetch', '-q', '--depth', '1', 'origin', p['rev'])
    git('checkout', '-q', '--detach', 'FETCH_HEAD')
PY
        cd "$dir" && HOME=$home ELAN_HOME=$home/.elan "$leap" cache get --baseline="$id"
      ) > "$HOME/.ci/baseline-${p//\//-}.log" 2>&1 &
      pids+=($!)
    done
    status=0
    for pid in "${pids[@]}"; do wait "$pid" || status=1; done
    for p in $PROJECTS; do tail -3 "$HOME/.ci/baseline-${p//\//-}.log"; done
    exit "$status"
    ;;
  *) echo "usage: bench/ci/baseline.sh choose SET | take ID TAG" >&2; exit 2 ;;
esac
