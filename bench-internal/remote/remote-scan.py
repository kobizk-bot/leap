#!/usr/bin/env python3
"""remote-scan.py: before the public zksecurity/leap exists, find every git remote that would push to it. Once the old
repository is renamed to zksecurity/leap-internal, GitHub redirects the old name to it only until a repository of that
name exists again: from then on a remote still naming zksecurity/leap pushes to the public repository. The scan reads
the remotes (url, pushurl, and insteadOf rewrites, global config included) of every git repository on this host under
$HOME and on every Boat VM of the account (over boat ssh, under /home/agent and /home/user; at most five levels down),
and prints each that names
zksecurity/leap but not leap-internal (credentials in a URL masked). A stopped VM cannot be read: it is named as
unscanned, to be resumed and scanned or deleted. Saved snapshots cannot be read either: their names are listed, to be
made again from repointed VMs. Exits 0 only when nothing points at zksecurity/leap and every VM was scanned."""
import json
import re
import subprocess
import sys
from pathlib import Path

# A remote of the old name: github.com/zksecurity/leap, its .git form, an ssh one; not leap-internal, not another repo.
OLD = re.compile(r'github\.com[:/]+zksecurity/leap(\.git)?/?$')
MASK = re.compile(r'//[^/@]*@')

# The scan of one machine, run there by python3 -I: every repository's remotes as JSON lines (repository, key, value).
SCAN = r'''
import json, os, subprocess, sys
roots, seen = sys.argv[1:], set()
def remotes(args, where):
    out = subprocess.run(['git', *args, '--get-regexp', r'^(remote\..*\.(url|pushurl)|url\..*\.(insteadof|pushinsteadof))$'],
                         capture_output=True, text=True, cwd='/').stdout
    for line in out.splitlines():
        key, _, value = line.partition(' ')
        print(json.dumps([where, key, value]))
remotes(['config', '--global'], 'global')
remotes(['config', '--system'], 'system')
# Repositories at most five levels below a root (clones, worktrees, the agents' checkouts); deeper ones are build inputs.
for root in roots:
    for top, dirs, files in os.walk(root):
        if top.count('/') - root.rstrip('/').count('/') >= 5:
            dirs[:] = []
        if '.git' in dirs or '.git' in files:
            common = subprocess.run(['git', '-C', top, 'rev-parse', '--git-common-dir'], capture_output=True, text=True).stdout.strip()
            common = os.path.realpath(os.path.join(top, common)) if common else top
            if common not in seen:
                seen.add(common)
                remotes(['-C', top, 'config', '--local'], common)
            # A repository's own tree holds no repository of ours (its packages and submodules are others').
            dirs[:] = []
            continue
        # Build outputs and the shared data's generations hold no repositories.
        dirs[:] = [d for d in dirs if d not in ('target', '.lake', 'node_modules', '.cache', 'proc', 'generations', 'trash')]
'''


def bad(lines, machine):
    found = []
    for line in lines.splitlines():
        try:
            where, key, value = json.loads(line)
        except ValueError:
            continue
        if OLD.search(value.strip()):
            found.append(f'{machine}\t{where}\t{key}\t{MASK.sub("//***@", value.strip())}')
    return found


def scan_host():
    run = subprocess.run([sys.executable, '-I', '-c', SCAN, str(Path.home())], capture_output=True, text=True)
    return bad(run.stdout, 'host')


def main():
    findings, unscanned = scan_host(), []
    sandboxes = json.loads(subprocess.check_output(['boat', 'list', '--all', '--json'], timeout=120))['sandboxes']
    for vm in sandboxes:
        name = f"{vm['id']} ({vm.get('name') or ''})"
        if vm.get('state') not in ('ready', 'idle', 'running'):
            unscanned.append(f"{name}: {vm.get('state')}")
            continue
        run = subprocess.run(['timeout', '600', 'boat', 'ssh', vm['id'], '--', 'sudo', 'python3', '-I', '-', '/home/agent', '/home/user'],
                             input=SCAN, capture_output=True, text=True)
        if run.returncode:
            unscanned.append(f'{name}: the scan failed ({run.returncode}): {run.stderr.strip()[-200:]}')
            continue
        findings += bad(run.stdout, name)
    snapshots = json.loads(subprocess.check_output(['boat', 'snapshots', '--json'], timeout=120)).get('named', [])
    for line in findings:
        print('points at zksecurity/leap:', line)
    for line in unscanned:
        print('unscanned:', line)
    print('saved snapshots, to be made again from repointed VMs:', ', '.join(s['name'] for s in snapshots) or 'none')
    print(f'{len(findings)} remotes point at zksecurity/leap; {len(unscanned)} VMs unscanned; '
          f'{len(sandboxes) - len(unscanned)} VMs and this host scanned')
    return 0 if not findings and not unscanned else 1


if __name__ == '__main__':
    sys.exit(main())
