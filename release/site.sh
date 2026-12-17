#!/usr/bin/env bash
# release/site.sh ROOT: copy the release site's files into the web root ROOT: ROOT/front.sh (the version-free `leap`
# launcher that install.sh downloads), ROOT/CHANGELOG.md (from the top-level CHANGELOG.md), and ROOT/README.md with
# ROOT/index.html rendering it (pandoc) from the top-level README.md, appending the measured footprint of the release in
# ROOT/footprint.json (release/footprint.sh). The public install.sh is hosted directly from GitHub.
set -euo pipefail
root=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/.." && pwd)
# Each site file is written beside its place and renamed into it.
put() { chmod 644 "$root/$1.tmp" && mv "$root/$1.tmp" "$root/$1"; }
cp "$here/front.sh" "$root/front.sh.tmp" && put front.sh
cp "$repo/CHANGELOG.md" "$root/CHANGELOG.md.tmp" && put CHANGELOG.md
python3 - "$root" "$repo/README.md" > "$root/README.md.tmp" <<'SIZES'
import json, os, sys
root, readme = sys.argv[1:]
text = open(readme).read()
fp_path = os.path.join(root, "footprint.json")
if os.path.isfile(fp_path):
    f = json.load(open(fp_path))
    tag = f["tag"]
    lean = {t: v for t, v in (line.split() for line in open(os.path.join(root, "tags.txt")))}[tag]
    def size(n):
        return f"{n / 1e6:.0f} MB" if n < 1e9 else f"{n / 1e9:.1f} GB"
    compressed = size(os.path.getsize(os.path.join(root, "releases", lean, tag, f"leap-{tag}-linux-x86_64.tar.gz")))
    unpacked = size(f["installBytes"])
    download = size(os.path.getsize(os.path.join(root, "cache", lean, f["cacheArchive"])))
    cache = size(f["cacheBytes"])
    note = (
        f"\nRelease `{tag}` downloads {compressed} and takes {unpacked} installed; "
        f"a first build using the matching Mathlib cache downloads another {download} and leaves {cache} in `~/.cache/leap`.\n"
    )
    anchor = "\n### Upgrading, toolchains, and troubleshooting\n"
    if anchor in text:
        text = text.replace(anchor, note + anchor, 1)
    else:
        text = text.rstrip() + "\n" + note
sys.stdout.write(text)
SIZES
put README.md
pandoc --standalone --from gfm --to html5 --metadata title=leap --metadata pagetitle=leap \
  --include-in-header=<(cat <<'STYLE'
<style>
body { max-width: 46rem; margin: 2rem auto; padding: 0 1rem; font: 16px/1.55 system-ui, sans-serif; color: #1f2328; background: #fff; }
header#title-block-header { display: none; }
pre, code { font: 14px/1.45 ui-monospace, monospace; background: #f6f8fa; }
pre { padding: .8rem 1rem; overflow-x: auto; border-radius: 6px; }
code { padding: .1em .3em; border-radius: 4px; }
pre code { padding: 0; }
a { color: #0969da; }
@media (prefers-color-scheme: dark) {
  body { color: #e6edf3; background: #0d1117; }
  pre, code { background: #161b22; }
  a { color: #4493f8; }
}
</style>
STYLE
) "$root/README.md" -o "$root/index.html.tmp" && put index.html
