"""Compare the 8-core span (span.py) and peak memory (the build cgroup's peak anonymous memory) of guard closures and full
projects, as validation and its bisector do. Per-module instructions and peak memory are diagnostics."""
from dataclasses import dataclass
import json
import subprocess, sys
from pathlib import Path

import span

# Relative and absolute bounds of a closure's or project's metric, in percent and the metric's native unit.
LIMITS = {
    'span': (1, 1_000_000),
    'memory': (3, 16 * 1024 * 1024),
}
PROJECT_SPAN = 'project-span'
PROJECT_MEMORY = 'project-memory'
PROJECT_METRIC = {PROJECT_SPAN: 'span', PROJECT_MEMORY: 'memory'}
PERFORMANCE_ITEMS = {*LIMITS, *PROJECT_METRIC}
# Per-module metrics, for diagnostics.
MODULE_METRICS = ('instructions', 'memory')


@dataclass(frozen=True)
class Change:
    metric: str
    project: str
    module: str | None
    before: int
    after: int

    @property
    def item(self):
        return f'{self.metric} {self.scope}'

    @property
    def scope(self):
        return f'{self.project} {self.module}' if self.module else self.project

    @property
    def increase(self):
        return self.after - self.before

    def report(self):
        unit = {'instructions': 'instructions', 'span': f'instructions of {span.CORES}-core span',
                PROJECT_SPAN: f'instructions of {span.CORES}-core span'}.get(self.metric, 'bytes peak anonymous memory')
        return f'{self.scope}: {self.increase:+,} {unit} ({self.before:,} → {self.after:,}, {100 * self.increase / self.before:+.2f}%)'


def own(row):
    return row['status'] == 'built' and row.get('compatible', False) and not row['onStandIns']


def files(out):
    return {path.parent.name: {row['module']: row for line in path.read_text().splitlines()
                               for row in (json.loads(line),)}
            for path in (out / 'files').glob('*/status.jsonl')}


def counters_sound(row):
    """Allow for PMU overflow jumps just below 2**47 in historical module rows."""
    return row.get('countersSound', True) and all(0 <= n < 1 << 46 for n in row.get('instructions', {}).values())


def measurement(row, metric):
    if metric == 'instructions' and not counters_sound(row):
        return None
    record, key = ('instructions', 'total') if metric == 'instructions' else ('memory', 'peakPrivate')
    value = row.get(record, {}).get(key)
    return value if type(value) is int and value > 0 else None


def compare(before, after, projects):
    """Yield measured changes, including small or negative ones."""
    for project in sorted(projects & before.keys() & after.keys()):
        a, b = before[project], after[project]
        for module in sorted(a.keys() & b.keys()):
            if not (own(a[module]) and own(b[module])):
                continue
            for metric in MODULE_METRICS:
                old, new = measurement(a[module], metric), measurement(b[module], metric)
                if old is not None and new is not None:
                    yield Change(metric, project, module, old, new)


def build_span(directory):
    """A build's 8-core span in lanes, from its trace.jsonl: a one-lane build's trace has the same units as a lanes
    build's, in one order whatever runs together. None when the build's hardware counters were time-shared
    (memory.json), which undercounts."""
    path, memory = directory / 'trace.jsonl', directory / 'memory.json'
    if not path.is_file() or memory.is_file() and json.loads(memory.read_text()).get('countersTimeShared'):
        return None
    status = directory / 'status.jsonl'
    if status.is_file() and any(not counters_sound(json.loads(line)) for line in status.read_text().splitlines()):
        return None
    return span.span(span.in_lanes(span.read(path)))


def peak(directory):
    """A build's RAM (memory.json's peakCgroup, validate-part.sh's file_build): its cgroup's peak anonymous memory
    (cgroup-anon-peak.py)."""
    path = directory / 'memory.json'
    value = json.loads(path.read_text()).get('peakCgroup') if path.is_file() else None
    return value if type(value) is int and value > 0 else None


def peak_module(directory):
    """The module the build was at when its peak anonymous memory was reached (memory-samples.jsonl's row at that time)."""
    memory, samples = directory / 'memory.json', directory / 'memory-samples.jsonl'
    when = json.loads(memory.read_text()).get('peakCgroupMillis') if memory.is_file() else None
    if when is None or not samples.is_file():
        return None
    module = None
    for line in samples.read_text().splitlines():
        sample = json.loads(line)
        if sample['elapsedMillis'] > when:
            break
        module = sample['module']
    return module


def project_changes(before_dir, after_dir, projects):
    before, after = files(before_dir), files(after_dir)
    for project in sorted(projects & before.keys() & after.keys()):
        a, b = before[project], after[project]
        if not a or a.keys() != b.keys() or not all(own(a[m]) and own(b[m]) for m in a):
            continue
        old, new = build_span(before_dir / 'files' / project), build_span(after_dir / 'files' / project)
        if old is not None and new is not None:
            yield Change('span', project, None, old, new)
        old, new = peak(before_dir / 'files' / project), peak(after_dir / 'files' / project)
        if old is not None and new is not None:
            yield Change('memory', project, None, old, new)


def full_changes(before_dir, after_dir, projects):
    """Compare complete builds of the same cohort, including projects with incompatible modules: their span and peak
    memory."""
    before, after = files(before_dir), files(after_dir)
    for project in sorted(projects & before.keys() & after.keys()):
        a, b = before[project], after[project]
        if not a or a.keys() != b.keys() or lanes(before_dir, project) != lanes(after_dir, project):
            continue
        old, new = build_span(before_dir / 'files' / project), build_span(after_dir / 'files' / project)
        if old is not None and new is not None:
            yield Change(PROJECT_SPAN, project, None, old, new)
        old, new = peak(before_dir / 'files' / project), peak(after_dir / 'files' / project)
        if old is not None and new is not None:
            yield Change(PROJECT_MEMORY, project, None, old, new)


def regression(change):
    percent, floor = LIMITS[PROJECT_METRIC.get(change.metric, change.metric)]
    return change.increase > floor and 100 * change.increase > change.before * percent


def lanes(directory, project):
    """How many lanes built a project in a measurement directory: 0 for a one-lane build. Builds in different numbers
    of lanes do not compare: each module's work and the peak memory depend on them."""
    return sum(p.is_dir() for p in (directory / 'files' / project / 'lanes').glob('[0-9]*'))


def cpu_settings(out):
    path = out / 'cpus.txt'
    return dict(line.split(' ', 1) for line in path.read_text().splitlines() if ' ' in line) if path.exists() else {}


def comparable_projects(before, after):
    a, b = cpu_settings(before), cpu_settings(after)
    if any(not a.get(field) or a[field] != b.get(field) for field in ('performance-suite', 'native')):
        return set()
    return {part.removeprefix('perf-') for part, cpu in a.items()
            if part.startswith('perf-') and cpu and not cpu.startswith(',') and b.get(part) == cpu}


def full_projects(before, after):
    """Complete full-project parts and whether they used the same CPU model and VM size, of two runs that measured the
    same way (the same performance suite: validate-part.sh and its memory sampler)."""
    a, b = cpu_settings(before), cpu_settings(after)
    if any(not a.get(field) or a[field] != b.get(field) for field in ('target', 'native', 'performance-suite')):
        return {}
    completed = []
    for run in (before, after):
        path = run / 'complete.txt'
        completed.append(set(path.read_text().split()) if path.is_file() else set())
    return {part.removeprefix('files-'): a[part] == b[part]
            for part in sorted(completed[0] & completed[1])
            if part.startswith('files-') and a.get(part) and b.get(part)
            and not (a[part].startswith(',') or b[part].startswith(','))}


# A full project build's peak memory varies from run to run with the build's timing, which modules' processes overlap at
# the peak: three builds of one commit spanned 6% on CompPoly and Aeneas and 1.5% on CompStark, and a single run can land
# far higher (CompPoly +29% at 95d8ff9c4b, not reproduced). Validation compares it with the median of the project's last
# MEMORY_HISTORY runs measured on the same CPU model and VM size (another chip's runs are not its baseline; fewer than
# MEMORY_MIN of them are no baseline: a peak varies by several percent between runs of one commit), and builds a
# project again whose peak is above that median by more than the memory limit, keeping the lower peak (validate.sh,
# memory_repeat).
MEMORY_HISTORY = 5
MEMORY_MIN = 3


def memory_baseline(out, project):
    """The median of PROJECT's full-build peak memory over the last MEMORY_HISTORY runs beside OUT before it (by name)
    that measured it the same way, on the same CPU model and VM size and in as many lanes (full_projects), or None when
    fewer than MEMORY_MIN such runs have the peak."""
    peaks = []
    runs = sorted((d for d in out.parent.iterdir() if d.is_dir() and d.name < out.name and (d / 'revision').is_file()),
                  reverse=True)
    for run in runs:
        if len(peaks) == MEMORY_HISTORY:
            break
        if full_projects(run, out).get(project) and lanes(run, project) == lanes(out, project):
            value = peak(run / 'files' / project)
            if value is not None:
                peaks.append(value)
    if len(peaks) < MEMORY_MIN:
        return None
    peaks.sort()
    middle = len(peaks) // 2
    return peaks[middle] if len(peaks) % 2 else (peaks[middle - 1] + peaks[middle]) // 2


def memory_repeat(out, project):
    """Whether PROJECT's full build in OUT reached a peak above its runs' median (memory_baseline) by more than the memory
    limit: validation builds it again and keeps the lower peak."""
    median, value = memory_baseline(out, project), peak(out / 'files' / project)
    percent, floor = LIMITS['memory']
    return median is not None and value is not None and value - median > floor and 100 * (value - median) > percent * median
