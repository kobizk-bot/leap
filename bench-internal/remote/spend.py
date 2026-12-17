#!/usr/bin/env python3
"""spend.py [DAY]: the Boat spend of UTC day DAY (YYYY-MM-DD, by default today so far) per VM and per role, with the
pool VMs' idle hours, led by the day before's total and split per group, into ~/code/leap-scratch/spend/DAY.{md,json},
and today's also into the dashboard's site (current/spend.{md,json}). Each VM's dollars and hours are Boat's (`boat
usage` over the day). Its role is the pool's (pool.tsv), the worker it belongs to (remote/vms.tsv), kernel (named leap-kernel-* or seeded for
the kernel, remote/kernel-seed-ID.log) or other. A pool VM's idle hours are its billed hours without a slot leased
(leases.log); another VM's, those its busy samples (busy.log, every five minutes) found it idle, each sample standing
for the time to the next one, ten minutes at most. The VMs counted are those Boat lists, the persistent ones an earlier run saw
(spend/vms.tsv) and those leased that day, read from Boat 8 at a time; the CI's and nightlies' ephemeral VMs, once deleted, from
the usage stateless-run.sh recorded when it deleted each (remote/stateless/usage.tsv, by the day of deletion). A deleted
VM's usage often can't be read: a finished day's 'unread' group is Boat's wallet total for the day minus the VMs
counted."""
import datetime, json, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HOME = Path.home()
R = HOME / 'code/leap-scratch/remote'
OUT = HOME / 'code/leap-scratch/spend'
SITE = HOME / 'sites/leap/current'

now = datetime.datetime.now(datetime.timezone.utc)
day = datetime.date.fromisoformat(sys.argv[1]) if len(sys.argv) > 1 else now.date()
start = datetime.datetime.combine(day, datetime.time(), datetime.timezone.utc)
end = min(start + datetime.timedelta(days=1), now)


def boat(*args):
    return json.loads(subprocess.run(['boat', *args, '--json'], capture_output=True, text=True, check=True).stdout)


pool = {}
for line in (R / 'pool.tsv').read_text().splitlines():
    f = line.split()
    if f and f[0].startswith('bx_'):
        pool[f[0]] = 'pool ' + ' '.join(f[1:])
owners = {f[0]: f[1] for f in (line.split('\t') for line in (R / 'vms.tsv').read_text().splitlines()) if len(f) > 1}


def role(vm, name):
    if vm in pool:
        return pool[vm]
    if vm in owners:
        return 'kernel' if owners[vm] == 'kernel' else 'worker ' + owners[vm]
    if name.startswith('leap-kernel-') or (R / f'kernel-seed-{vm}.log').exists():
        return 'kernel'
    if name.startswith('leap-ci-'):
        return 'ci'
    if name.startswith('leap-nightly-'):
        return 'nightly'
    return 'other ' + (name or 'deleted')


def leased_hours(vm):
    """Hours of the day the pool VM had at least one slot leased, from its lease events."""
    s, e = start.timestamp(), end.timestamp()
    held, since, leased = set(), s, 0.0
    for line in (R / 'leases.log').read_text().splitlines():
        f = line.split()
        if len(f) < 4 or f[2] != vm or f[1] not in ('lease', 'release'):
            continue
        t = min(max(int(f[0]), s), e)
        if held:
            leased += t - since
        since = t
        (held.add if f[1] == 'lease' else held.discard)(f[3])
    if held:
        leased += e - since
    return leased / 3600


def sampled_idle_hours():
    """Per VM outside the pool, the hours of the day its busy samples found it idle."""
    s, e = start.timestamp(), end.timestamp()
    samples = {}
    path = R / 'busy.log'
    for line in path.read_text().splitlines() if path.exists() else []:
        f = line.split()
        if len(f) >= 3 and s - 600 <= int(f[0]) < e:
            samples.setdefault(f[2], []).append((int(f[0]), f[1]))
    idle = {}
    for vm, xs in samples.items():
        xs.sort()
        total = 0.0
        for k, (t, state) in enumerate(xs):
            if state == 'idle':
                stop = min(xs[k + 1][0] if k + 1 < len(xs) else e, t + 600, e)
                total += max(0, stop - max(t, s))
        idle[vm] = total / 3600
    return idle


sampled = sampled_idle_hours()
OUT.mkdir(parents=True, exist_ok=True)
seen = {}
if (OUT / 'vms.tsv').exists():
    for line in (OUT / 'vms.tsv').read_text().splitlines():
        vm, typ, name = line.split('\t')
        seen[vm] = (typ, name)
ephemeral = set()
if (R / 'stateless/vms.tsv').exists():
    for line in (R / 'stateless/vms.tsv').read_text().splitlines():
        parts = line.split('\t')
        if len(parts) >= 3 and parts[0].startswith('bx_'):
            ephemeral.add(parts[0])
alive = set()
for s in boat('list')['sandboxes']:
    seen[s['id']] = (s['type'], s.get('name') or '')
    alive.add(s['id'])
# Ephemeral VMs are read from Boat only while they run; deleted ones come from their recorded usage (below).
seen = {vm: v for vm, v in seen.items() if vm not in ephemeral or vm in alive}
(OUT / 'vms.tsv').write_text(''.join(f'{vm}\t{t}\t{n}\n' for vm, (t, n) in sorted(seen.items()) if vm not in ephemeral))
for line in (R / 'leases.log').read_text().splitlines():
    f = line.split()
    if len(f) >= 3 and f[2].startswith('bx_') and start.timestamp() <= int(f[0]) < end.timestamp():
        seen.setdefault(f[2], ('', ''))

def usage(vm):
    try:
        return vm, boat('usage', vm, '--since', start.isoformat(), '--until', end.isoformat())
    except subprocess.CalledProcessError:
        return vm, None


rows = []
recorded = R / 'stateless/usage.tsv'
for line in recorded.read_text().splitlines() if recorded.exists() else ():
    d, vm, name, secs, dollars = line.split('\t')
    if d == day.isoformat() and vm not in alive and float(dollars) > 0:
        rows.append({'vm': vm, 'type': 'xlarge', 'role': role(vm, name), 'hours': round(int(secs) / 3600, 2),
                     'dollars': round(float(dollars), 2), 'idleHours': None})
with ThreadPoolExecutor(max_workers=8) as ex:
    used = list(ex.map(usage, seen))
for vm, u in used:
    typ, name = seen[vm]
    if u is None or u['dollars'] == 0:
        continue
    hours = u['seconds'] / u['billingMultiplier'] / 3600
    r = role(vm, name)
    rows.append({'vm': vm, 'type': u['sandboxType'], 'role': r, 'hours': round(hours, 2), 'dollars': round(u['dollars'], 2),
                 'idleHours': round(max(0.0, hours - leased_hours(vm)), 2) if vm in pool else
                 round(min(sampled[vm], hours), 2) if vm in sampled else None})
rows.sort(key=lambda r: -r['dollars'])
groups = {}
for r in rows:
    g = groups.setdefault(r['role'].split()[0], {'hours': 0.0, 'dollars': 0.0, 'idleHours': 0.0})
    g['hours'] += r['hours']
    g['dollars'] += r['dollars']
    g['idleHours'] += r['idleHours'] or 0
span = (end - start).total_seconds() / 3600
wallet = next((d['machineDollars'] for d in boat('wallet')['status']['spending']['days'] if d['day'] == str(day)), None)
counted = sum(r['dollars'] for r in rows)
if span >= 24 and wallet is not None and wallet > counted:
    groups['unread'] = {'hours': 0.0, 'dollars': wallet - counted, 'idleHours': 0.0}
total = max(counted, wallet or 0) if span >= 24 else counted
so_far = f', ${total / span * 24:.2f}/day at this rate' if span < 24 else ''
md = [f'# Boat spend, {day}', '']
before = OUT / f'{day - datetime.timedelta(days=1)}.json'
if before.exists():
    y = json.loads(before.read_text())
    split = ', '.join(f"{g} ${v['dollars']:.2f}" for g, v in sorted(y['groups'].items(), key=lambda x: -x[1]['dollars']))
    md += [f"Day before ({y['day']}): ${y['total']:.2f} ({split}).", '']
md += [f'UTC, {span:.1f} h. Total ${total:.2f}{so_far}.', '',
      '| group | VMs | VM-hours | idle hours | $ |', '| --- | ---: | ---: | ---: | ---: |']
md += [f"| {g} | {sum(r['role'].split()[0] == g for r in rows)} | {v['hours']:.1f} | "
       f"{v['idleHours']:.1f} | {v['dollars']:.2f} |" for g, v in sorted(groups.items(), key=lambda x: -x[1]['dollars'])]
md += ['', '| VM | type | role | hours | idle hours | $ |', '| --- | --- | --- | ---: | ---: | ---: |']
for r in rows:
    idle = '' if r['idleHours'] is None else f"{r['idleHours']:.1f}"
    md.append(f"| {r['vm']} | {r['type']} | {r['role']} | {r['hours']:.1f} | {idle} | {r['dollars']:.2f} |")
text = '\n'.join(md) + '\n'
data = {'day': str(day), 'hours': round(span, 2), 'total': round(total, 2), 'wallet': wallet, 'time': int(time.time()),
        'groups': {g: {k: round(x, 2) for k, x in v.items()} for g, v in groups.items()}, 'vms': rows}
(OUT / f'{day}.md').write_text(text)
(OUT / f'{day}.json').write_text(json.dumps(data, indent=1) + '\n')
if day == now.date():
    (SITE / 'spend.md').write_text(text)
    (SITE / 'spend.json').write_text(json.dumps(data) + '\n')
    # The day's spend over time (Unix seconds, dollars), which watch-main.sh's projection reads.
    with open(OUT / f'{day}.samples', 'a') as samples:
        samples.write(f"{data['time']} {data['total']}\n")
print(text, end='')
