#!/usr/bin/env python3
"""lease-hours.py [HOURS]: the pool's use over the last HOURS (24 by default), for sizing it: per role, the VM hours Boat
billed (boat usage) and their dollars, the slot hours leased (~/code/leap-scratch/remote/leases.log, lib.sh's lease_log:
a slot's lease runs from its lease line to the VM's next release line for that slot), and the share of the billed
slot hours that were leased."""
import json
import os
from pathlib import Path
import subprocess
import sys
import time

R = Path(os.environ.get('REMOTE_STATE', Path.home() / 'code/leap-scratch/remote'))
SLOTS = {'shared': 2}
hours = float(sys.argv[1]) if len(sys.argv) > 1 else 24
now = time.time()
start = now - hours * 3600


def boat(*args):
    return json.loads(subprocess.run(['boat', *args, '--json'], capture_output=True, text=True, check=True).stdout)


roles = {f[0]: f[1] for f in (line.split() for line in (R / 'pool.tsv').read_text().splitlines()) if len(f) >= 2}
leased, open_since = {}, {}
log = R / 'leases.log'
for line in log.read_text().splitlines() if log.is_file() else []:
    # Each line: time, event, VM, slot (lines from before releases named their slot have no slot: skipped).
    if len(line.split()) < 4 or not line.split()[0].isdigit():
        continue
    t, event, vm, slot, *_ = line.split()
    t = float(t)
    if event == 'lease':
        open_since.setdefault((vm, slot), t)
    elif (vm, slot) in open_since:
        begin = open_since.pop((vm, slot))
        leased[vm] = leased.get(vm, 0) + max(0, t - max(begin, start))
for (vm, _), begin in open_since.items():
    leased[vm] = leased.get(vm, 0) + max(0, now - max(begin, start))
since = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(start))
table = {}
# Every VM of the pool, stopped ones included (`boat list` shows the running ones).
for vm in roles:
    if not vm.startswith('bx_'):
        continue
    usage = boat('usage', vm, '--since', since)
    role = roles[vm]
    ran = usage['seconds'] / usage['billingMultiplier'] / 3600
    row = table.setdefault(role, [0, 0, 0, 0])
    row[0] += 1
    row[1] += ran
    row[2] += leased.get(vm, 0) / 3600
    row[3] += usage['dollars']
print(f'last {hours:g} h: per role, VMs, VM hours run, slot hours leased, share of slot hours leased, $')
for role, (vms, ran, held, dollars) in sorted(table.items()):
    share = held / (ran * SLOTS.get(role, 1)) if ran else 0
    print(f'  {role}: {vms} VMs, {ran:.1f} h run, {held:.1f} slot h leased, {100 * share:.0f}% leased, ${dollars:.2f}')
print(f'  total: ${sum(r[3] for r in table.values()):.2f}')
