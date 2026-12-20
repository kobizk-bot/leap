#!/usr/bin/env bash
# release/cache-baseline.sh RELEASE PROJECT OUT: the baseline of the Lake project PROJECT that the release build RELEASE
# (release/build.sh's output, its tarball and metadata.json: the nightly build of main) makes, which `leap cache get
# --baseline=ID` takes (ID the build's buildId; release/README.md's binary cache section). RELEASE unpacked into a HOME
# of its own; a copy of PROJECT's sources and its packages' sources (with their git directories, without any build),
# each package a clean checkout of the revision PROJECT's manifest pins; the workspace plan's dependency modules alone
# built from source, nothing downloaded (`leap cache build-baseline`), then again in a copy at a path one character
# longer, which verifies the entries of modules whose elaboration read their path; and the baseline packed
# (`leap cache pack-baseline OUT`: OUT/NAME/LEAN/FORMAT/baselines/KEY.json.zst with its pack, and OUT/NAME.baseline.json,
# what KEY is of), refused when a module is not portable. Then the client's check: in a fresh HOME and copy of the
# project, `leap cache get --baseline=ID` takes it from OUT, served here. OUT/packages.tsv lists NAME REV KEY, from which
# the caller recomputes each key (release/cache-key.py --baseline) and puts it on the server (release/cache-publish.sh,
# ROLE baseline). The builds run PROJECT's and its packages' code: they belong on a machine of their own.
set -euo pipefail
release=$(realpath "$1") project=$(realpath "$2") out=$(realpath -m "$3")
fail() { echo "release/cache-baseline.sh: $*" >&2; exit 1; }
[ ! -e "$out" ] || fail "$out exists"
tarball=$(ls "$release"/leap-*-linux-x86_64.tar.gz)
meta=$release/metadata.json
field() { python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$meta" "$1"; }
lean=$(field toolchain | sed -n 's/^leanprover\/lean4:v//p') format=$(field artifactFormat) id=$(field buildId)
[[ $lean =~ ^[0-9]+\.[0-9]+\.[0-9]+$ && $format =~ ^[0-9a-f]{64}$ && $id =~ ^[0-9a-f]{64}$ ]] || fail "$meta: not a release build's metadata"
work=$(mktemp -d)
trap 'kill "${server:-}" 2> /dev/null || true; rm -rf -- "$work"' EXIT
mkdir -p "$out"
log=$out/build.log
tar -C "$work" -xzf "$tarball"
rel=$(ls -d "$work"/leap-*-linux-x86_64)
# home DIR: a fresh HOME on RELEASE's toolchain set.
home() { mkdir -p "$1/.cache/leap/toolchains"; ln -s "$rel/toolchain" "$1/.cache/leap/toolchains/leanprover--lean4---v$lean"; }
leap() { (exec -a leap "$rel/bin/leap-elab" "$@"); }
# copy FROM TO: FROM's sources and its packages' (.lake/packages/NAME, each a directory or a link to one), with their git
# directories and the links they track, without any build.
copy() {
  mkdir "$2"
  tar -C "$1" --exclude=./.lake -cf - . | tar -C "$2" -xf -
  local p
  for p in "$1"/.lake/packages/*; do
    [ -d "$p" ] || continue
    mkdir -p "$2/.lake/packages/${p##*/}"
    tar -C "$(realpath "$p")" --exclude=./.lake -cf - . | tar -C "$2/.lake/packages/${p##*/}" -xf -
  done
}
export HOME=$work/home
home "$HOME"
dir=$work/a
copy "$project" "$dir"
python3 - "$dir" <<'PY' || fail "a package of $project is not a clean checkout of its pinned revision"
import json, os, subprocess, sys
root = sys.argv[1]
manifest = json.load(open(os.path.join(root, 'lake-manifest.json')))
packages = os.path.join(root, manifest.get('packagesDir', '.lake/packages'))
for p in manifest['packages']:
    if p.get('type') != 'git':
        continue
    checkout = os.path.join(packages, p['name'])
    git = lambda *a: subprocess.run(['git', '-C', checkout, *a], capture_output=True, text=True, check=True).stdout.strip()
    if git('rev-parse', 'HEAD') != p['rev'] or git('status', '--porcelain', '--untracked-files=no'):
        sys.exit(f'{checkout}: not a clean checkout of {p["rev"]}')
PY
(cd "$dir" && leap cache build-baseline) >> "$log" 2>&1 || fail "the dependency modules did not build ($log)"
copy "$dir" "$work/ab"
(cd "$work/ab" && leap cache build-baseline) >> "$log" 2>&1 || fail "the dependency modules did not build again ($log)"
(cd "$work/ab" && leap cache pack-baseline "$out") > "$out/packages.txt" 2>> "$log" || fail "packing the baseline failed ($log)"
tr ' ' '\t' < "$out/packages.txt" > "$out/packages.tsv"
rm "$out/packages.txt"
[ -s "$out/packages.tsv" ] || fail "the baseline holds no package"
# The client's check: the baseline served as the server would serve it, with the producer's metadata, taken in a fresh
# HOME and copy of the project.
served=$work/served/$lean/$format
mkdir -p "$served/producers"
while IFS=$'\t' read -r name _ _; do cp -al --update=none "$out/$name/$lean/$format/." "$served/"; done < "$out/packages.tsv"
python3 -c 'import json, sys; m = json.load(open(sys.argv[1])); print(json.dumps({k: m[k] for k in ("buildId", "baseKey", "coreId")}))' "$meta" > "$served/producers/$id.json"
python3 - "$work/served/$lean" "$work/port" <<'PY' &
# A server of DIR that answers range requests, as the leap cache's server does; its port in PORT once it listens.
import http.server, os, sys
root, port = sys.argv[1], sys.argv[2]
class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        path = os.path.join(root, self.path.lstrip('/'))
        if '..' in self.path or not os.path.isfile(path):
            return self.send_error(404)
        data = open(path, 'rb').read()
        status, body = 200, data
        spec = self.headers.get('Range')
        if spec and spec.startswith('bytes='):
            a, b = spec[len('bytes='):].split('-')
            status, body = 206, data[int(a):(int(b) + 1 if b else len(data))]
        self.send_response(status)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)
    def log_message(self, *args):
        pass
server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Handler)
open(port + '.tmp', 'w').write(str(server.server_address[1]))
os.rename(port + '.tmp', port)
server.serve_forever()
PY
server=$!
for _ in $(seq 100); do [ -s "$work/port" ] && break; sleep 0.1; done
[ -s "$work/port" ] || fail "the check's server did not start"
export HOME=$work/client LEAP_CACHE_URL=http://127.0.0.1:$(cat "$work/port")
home "$HOME"
copy "$project" "$work/client-ws"
(cd "$work/client-ws" && leap cache get --baseline="$id") >> "$log" 2>&1 || fail "the client did not take the baseline ($log)"
echo "release/cache-baseline.sh: $(wc -l < "$out/packages.tsv") packages packed and taken: $(cut -f1 "$out/packages.tsv" | tr '\n' ' ')"
