#!/usr/bin/env bash
# bench/ci/baseline.sh choose SET | take ID TAG: the published baseline of the CI's projects (release/README.md's binary
# cache: the nightly build of main's dependency modules of CompPoly, CompStark and Aeneas's Lean backend), which the
# core-tests job's project guards build over in place of the shared data's dependency sets when it fits the merge.
#   choose SET   whether it fits the merge whose artifact toolchain set is SET: main.json's producer and the newest
#                release of its Lean version (release/tags.txt), whose binary takes the baseline, both have SET's Lean core and
#                artifact format. Prints "ID TAG", the producer's ID and the release, or nothing when none fits (no
#                producer published for SET's Lean version and format, or another core). Fails, saying why, when it
#                cannot tell: a request that fails or times out, or metadata it cannot read.
#   take ID TAG  in each project (PROJECTS), its packages cloned at its manifest's pins (shallow, from their remotes), TAG
#                installed with install.sh into a home of its own, and `leap cache get --baseline=ID` run by TAG's leap,
#                which writes and selects the project's set (.lake/leap/baselines, bench/project-set.sh reads it).
set -euo pipefail
scratch=$HOME/code/leap-scratch
PROJECTS="projects/CompPoly projects/CompStark aeneas-lib/backends/lean"
server=https://leap.mitscha-baude.at/cache
releases=https://github.com/zksecurity/leap/releases/download
# fetch URL FILE: URL into FILE, bounded (30 s); 1 when there is nothing there (HTTP 404), 2 when the request failed.
fetch() {
  local code
  code=$(curl -sSL --max-time 30 -o "$2" -w '%{http_code}' "$1") || { echo "baseline.sh: fetching $1 failed" >&2; return 2; }
  case $code in
    200) return 0 ;;
    404) return 1 ;;
    *) echo "baseline.sh: fetching $1: HTTP $code" >&2; return 2 ;;
  esac
}
case $1 in
  choose)
    set=$2
    # The newest release of the merge's own Lean version (tags.txt is in version order). A version without a release
    # (next's, before its series ships) takes none.
    lean=$(sed -n 's/.*:v//p' leap/lean-meta/lean-toolchain) && [ -n "$lean" ] && [ -s release/tags.txt ] ||
      { echo "baseline.sh: no Lean version in leap/lean-meta/lean-toolchain, or no release/tags.txt" >&2; exit 1; }
    tag=$(awk -v l="$lean" '$2 == l {t = $1} END {print t}' release/tags.txt)
    [ -n "$tag" ] || exit 0
    format=$(cat "$set/format" 2> /dev/null) && [[ $format =~ ^[0-9a-f]{64}$ ]] && [ -s "$set/modules.txt" ] ||
      { echo "baseline.sh: $set has no artifact format (64 hex digits) or no modules" >&2; exit 1; }
    core=$(grep -v '^LeapMeta' "$set/modules.txt" | sha256sum | cut -c1-64)
    # The answers in a directory of this run's own: the CI's runner asks for several merges at once on one host.
    tmp=$(mktemp -d) || { echo "baseline.sh: no temporary directory" >&2; exit 1; }
    trap 'rm -rf "$tmp"' EXIT
    # No producer published for this Lean version and format: none fits. Any other failure is the job's error.
    main=$server/$lean/$format/producers/main.json
    fetch "$main" "$tmp/main.json" || { [ $? = 1 ] && exit 0; exit 1; }
    id=$(python3 - "$tmp/main.json" <<'PY'
import json, re, sys
b = json.load(open(sys.argv[1])).get('buildId')
if not (isinstance(b, str) and re.fullmatch('[0-9a-f]{64}', b)):
    sys.exit('no build ID (64 hex digits)')
print(b)
PY
    ) || { echo "baseline.sh: $main names no producer" >&2; exit 1; }
    producer=$server/$lean/$format/producers/$id.json release=$releases/$tag/metadata.json
    fetch "$producer" "$tmp/producer.json" || { [ $? = 2 ] || echo "baseline.sh: $producer is missing" >&2; exit 1; }
    fetch "$release" "$tmp/release.json" || { [ $? = 2 ] || echo "baseline.sh: $release is missing" >&2; exit 1; }
    # Each identity read and checked (64 hex digits, as the cache's publisher writes them) before any is compared: only
    # a valid other core or format is no fit.
    fits=$(python3 - "$id" "$core" "$format" "$tmp/producer.json" "$tmp/release.json" <<'PY'
import json, re, sys
id, core, format = sys.argv[1:4]
producer, release = json.load(open(sys.argv[4])), json.load(open(sys.argv[5]))
fields = {'producer buildId': producer.get('buildId'), 'producer coreId': producer.get('coreId'),
          'release coreId': release.get('coreId'), 'release artifactFormat': release.get('artifactFormat')}
bad = [k for k, v in fields.items() if not (isinstance(v, str) and re.fullmatch('[0-9a-f]{64}', v))]
if bad:
    sys.exit('not 64 hex digits: ' + ', '.join(bad))
if producer['buildId'] != id:
    sys.exit(f"the producer's build ID {producer['buildId']} is not main.json's {id}")
fit = producer['coreId'] == core and release['coreId'] == core and release['artifactFormat'] == format
print('yes' if fit else 'no')
PY
    ) || { echo "baseline.sh: the producer's ($producer) or the release's ($release) metadata is not readable" >&2; exit 1; }
    [ "$fits" = yes ] || exit 0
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
