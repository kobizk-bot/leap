#!/usr/bin/env python3
"""public-check.py [PATH...]: every reference a public file makes to our infrastructure or to an internal file. The
public repository is this tree without INTERNAL. Checks the tracked public files under each PATH (default: all of them)
and prints one finding per line, FILE:LINE: KIND: TEXT; exits 1 if it printed any."""
import os, re, subprocess, sys
from pathlib import Path

ROOT = Path.home() / 'code/leap'
INTERNAL = ('agents/', 'AGENTS.md', 'bench-internal/', 'lab-internal/')

# Infrastructure a public file must not depend on or name: the host's paths, the shared data, the VM pool and the tailnet.
INFRA = [
    ('host path', re.compile(r'/home/agent\b|~/code/|\$HOME/code/|~/sites/|~/scratch/')),
    ('shared data', re.compile(r'leap-scratch')),
    ('Boat VM', re.compile(r'\bbx_[a-z0-9]{8}\b|\bboat (ssh|new|fork|info|start|stop|ls|rm)\b')),
    ('tailnet', re.compile(r'\.ts\.net\b|\btailscale\b')),
    ('remote-run', re.compile(r'\bremote-run\b|\bheavy-run\b')),
]
# Repository paths: a token naming something under a top-level directory, or a relative markdown link.
TOP = r'(?:agents|bench|bench-internal|kernel|lab|lab-internal|leap|release|\.agents)'
PATH = re.compile(r'(?<![\w.@/-])((?:\.\.?/)*' + TOP + r'/[\w./@+-]*)')
LINK = re.compile(r'\]\(([^)\s#]+)')


def internal(path):
    return any(path == p.rstrip('/') or path.startswith(p) for p in INTERNAL)


def main():
    files = subprocess.run(['git', '-C', ROOT, 'ls-files', '-z', '--', *(sys.argv[1:] or ['.'])],
                           capture_output=True, check=True, text=True).stdout.split('\0')
    found = 0
    for f in sorted(f for f in files if f and not internal(f)):
        try:
            text = (ROOT / f).read_bytes()
        except OSError:
            continue
        if b'\0' in text[:8192]:
            continue
        here = os.path.dirname(f)
        for n, line in enumerate(text.decode('utf-8', 'replace').splitlines(), 1):
            hits = [(kind, m.group(0)) for kind, r in INFRA for m in r.finditer(line)]
            for ref in sorted({m.group(1) for m in PATH.finditer(line)} | {m.group(1) for m in LINK.finditer(line)}):
                if '://' in ref:
                    continue
                ref = ref.rstrip('.,:;')
                targets = {os.path.normpath(os.path.join(here, ref)), os.path.normpath(re.sub(r'^(\.\.?/)+', '', ref))}
                if any(internal(t) for t in targets if not t.startswith('..')):
                    hits.append(('internal path', ref))
            for kind, t in hits:
                print(f'{f}:{n}: {kind}: {t}')
                found += 1
    return 1 if found else 0


if __name__ == '__main__':
    sys.exit(main())
