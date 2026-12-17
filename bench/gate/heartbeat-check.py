#!/usr/bin/env python3
"""bench/gate/heartbeat-check.py check BASE HEAD | seed: the ratchet on where and how much leap charges heartbeats.

Leap's heartbeat count is fixed by measuring leap's own work (WORKER-RULES: Heartbeats), never by tuning a charge for a
case. bench/gate/heartbeats.tsv records every place the elaborator's crates (Rust under leap/, tests aside) charge,
count, set or read heartbeats, and charge instructions to a thread's totals:

  charge        an engine step's charge (`self.charge(N)`, `charge_recomputed(e)`)
  add           `add_heartbeats(N)`, the runtime's counter raised by N
  beats         `beats += N` in the runtime (a heartbeat per object of a counted kind)
  native        the inline allocation's heartbeat in emitted native code (a fingerprint of its emitter's lines)
  set           `set_heartbeats(N)`
  read          `heartbeats()`
  const         a `*HEARTBEATS*` constant and its value
  instructions  `charged_tools(...)` and the kernel worker's `charge()`, which charge instructions to a thread's totals
  unit          a native work unit, one item on a path (`units::unit(Path::X)`)
  blocks        a bulk primitive's units, its input's bytes on a path (`units::blocks(Path::X, n)`)
  restore       units set back to a saved count (`units::restore(saved)`: import work, which no command counts)
  raw           an increment of the units' own counters (`.set(` in leap/src/units.rs, the only code that can write them)

as FILE, FUNCTION, KIND, ARGUMENT (the call's argument text, whitespace collapsed) and COUNT (sites alike in that
function), tab-separated, after `#` lines: the header and one `# reason:` line per change of the table, each naming
lab/ideas/heartbeats.md (the metric the change moves the count toward). Line numbers are not recorded, so moving code
changes nothing.

check: exits 1 when commit HEAD's sites differ from its table (naming the sites added, removed or changed), or when its
table's sites differ from BASE's and the table has no `# reason:` line naming lab/ideas/heartbeats.md that BASE's lacks (BASE
and HEAD commits of the working directory's repository). Land runs it; changes to the table go
through the orchestrator.
seed: writes the table's site lines from the working tree, keeping its `#` lines.
"""
import hashlib
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

TABLE = 'bench/gate/heartbeats.tsv'
REASON = re.compile(r'^# reason:.*(?:lab/)?ideas/heartbeats\.md')
# Comments, raw and plain string literals and character literals (as unsafe-budget.py strips them).
LITERALS = re.compile('|'.join([r'//[^\n]*', r'/\*.*?\*/', r'(?<!\w)b?r(#*)".*?"\1', r'"(?:\\.|[^"\\])*"',
                                 r"'(?:\\.|[^'\\])'"]), re.S)
CALLS = [
    ('charge', re.compile(r'\.\s*(charge_recomputed|charge)\s*\(')),
    ('add', re.compile(r'\badd_heartbeats\s*\(')),
    ('set', re.compile(r'\bset_heartbeats\s*\(')),
    ('read', re.compile(r'\bheartbeats\s*\(')),
    ('instructions', re.compile(r'\bcharged_tools\s*\(')),
    ('unit', re.compile(r'\bunits::unit\s*\(')),
    ('blocks', re.compile(r'\bunits::blocks\s*\(')),
    ('restore', re.compile(r'\bunits::restore\s*\(')),
]
UNITS = 'leap/src/units.rs'
RAW = re.compile(r'\.set\s*\(')
BEATS = re.compile(r'\bbeats\s*\+=\s*([^;})\n]+)')
CONST = re.compile(r'\bconst\s+(\w*HEARTBEATS\w*)\s*:[^=]+=\s*([^;]+);')
TOKENS = re.compile(r'\bfn\s+(\w+)|#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]\s*(?:pub(?:\([^)]*\))?\s+)?mod\s+\w+\s*\{|[{};()\[\]]')
MENTIONS = re.compile(r'heartbeat|HEARTBEAT|beats|BEATS|charge|units::|UNITS')
KERNEL_WORKER = 'leap/src/kernel/worker.rs'
EMITTER = 'leap/lean-native/src/emit.rs'


def code(text):
    """TEXT without comments and the contents of its literals, each replaced by text of the same length (so that
    offsets into TEXT and into the result agree)."""
    def blank(m):
        s = m.group(0)
        return re.sub(r'[^\n]', ' ', s) if s.startswith('/') else s[0] + ' ' * (len(s) - 2) + s[-1]
    return LITERALS.sub(blank, text)


def argument(c, start):
    """The text of the parenthesised argument list opening at C[start] ('('), whitespace collapsed."""
    depth, i = 0, start
    while i < len(c):
        depth += {'(': 1, ')': -1}.get(c[i], 0)
        if depth == 0:
            return ' '.join(c[start + 1:i].split())
        i += 1
    return ' '.join(c[start + 1:].split())


def functions(c):
    """For each offset of C, the name of the innermost function enclosing it ('' outside any), and the spans of test
    modules: a list of (start, end, name) for function bodies and (start, end, None) for test modules."""
    spans, stack, pending, nest = [], [], None, 0
    for m in TOKENS.finditer(c):
        t = m.group(0)
        if t in '([':
            nest += 1
        elif t in ')]':
            nest -= 1
        elif m.group(1):
            pending = m.group(1)
        elif t.endswith('{') and t != '{':
            stack.append((m.end() - 1, None, True))
            pending = None
        elif t == '{':
            stack.append((m.start(), pending, False))
            pending = None
        elif t == ';' and nest == 0:
            pending = None
        elif t == '}' and stack:
            start, name, test = stack.pop()
            if test or name:
                spans.append((start, m.end(), None if test else name))
    return spans


def sites(f, text):
    """The heartbeat sites of file F (path, TEXT), as (FUNCTION, KIND, ARGUMENT) tuples, one per site."""
    c = code(text)
    spans = functions(c)
    tests = [(a, b) for a, b, n in spans if n is None]
    bodies = [(a, b, n) for a, b, n in spans if n is not None]

    def where(i):
        if any(a <= i < b for a, b in tests):
            return None
        inside = [(b - a, n) for a, b, n in bodies if a <= i < b]
        return min(inside)[1] if inside else ''

    out = []
    for kind, pattern in CALLS:
        for m in pattern.finditer(c):
            if re.search(r'\bfn\s*$', c[max(0, m.start() - 8):m.start()]):
                continue
            name = m.group(1) if kind == 'charge' else None
            fn = where(m.start())
            if fn is None:
                continue
            k = 'instructions' if kind == 'charge' and f == KERNEL_WORKER else kind
            # An instruction charge's argument is the code it measures, not an amount.
            arg = '' if k == 'instructions' else argument(c, m.end() - 1)
            if kind == 'charge' and name == 'charge_recomputed':
                arg = f'charge_recomputed({arg})'
            out.append((fn, k, arg))
    if f == UNITS:
        for m in RAW.finditer(c):
            fn = where(m.start())
            if fn is not None:
                out.append((fn, 'raw', argument(c, m.end() - 1)))
    for m in BEATS.finditer(c):
        fn = where(m.start())
        if fn is not None:
            out.append((fn, 'beats', ' '.join(m.group(1).split())))
    for m in CONST.finditer(c):
        fn = where(m.start())
        if fn is not None:
            out.append((fn, 'const', f'{m.group(1)} = {" ".join(m.group(2).split())}'))
    if f == EMITTER:
        # The emitted inline allocation's heartbeat lives in format strings: its lines, from the first naming BEATS to
        # the last naming beats in each function, fingerprinted.
        lines = text.splitlines(keepends=True)
        offsets = [0]
        for line in lines:
            offsets.append(offsets[-1] + len(line))
        for a, b, n in bodies:
            idx = [k for k in range(len(lines)) if a <= offsets[k] < b and re.search(r'\bbeats\b|\bBEATS\b', lines[k])]
            first = next((k for k in idx if 'BEATS' in lines[k] and 'const BEATS' not in lines[k]), None)
            if first is None:
                continue
            region = ''.join(lines[first:max(idx) + 1])
            out.append((n, 'native', hashlib.sha256(' '.join(region.split()).encode()).hexdigest()[:16]))
    return out


def tally(sources):
    """Each site's count, of SOURCES (path, text) pairs."""
    out = Counter()
    for f, text in sources:
        if not MENTIONS.search(text):
            continue
        for fn, kind, arg in sites(f, text):
            out[(f, fn, kind, arg)] += 1
    return out


def rust_files(rev=None):
    if rev:
        names = subprocess.run(['git', 'ls-tree', '-r', '-z', '--name-only', rev, '--', 'leap'], capture_output=True,
                               text=True, check=True).stdout.split('\0')
    else:
        names = subprocess.run(['git', 'ls-files', '-z', 'leap'], capture_output=True, text=True, check=True).stdout.split('\0')
    return sorted(f for f in names if f.endswith('.rs') and '/tests/' not in f and '/benches/' not in f)


def working_tree():
    return tally((f, Path(f).read_text(errors='replace')) for f in rust_files() if Path(f).is_file())


def at(rev):
    """Commit REV's sites, read from the repository."""
    files = rust_files(rev)
    batch = subprocess.run(['git', 'cat-file', '--batch'], input=''.join(f'{rev}:{f}\n' for f in files).encode(),
                           capture_output=True, check=True).stdout
    sources, pos = [], 0
    for f in files:
        header_end = batch.index(b'\n', pos)
        size = int(batch[pos:header_end].split()[2])
        sources.append((f, batch[header_end + 1:header_end + 1 + size].decode(errors='replace')))
        pos = header_end + 1 + size + 1
    return tally(sources)


def read_table(text):
    """The table's (site counts, `#` lines)."""
    sites, comments = Counter(), []
    for line in text.splitlines():
        if line.startswith('#') or not line.strip():
            comments.append(line)
            continue
        f, fn, kind, arg, n = line.split('\t')
        sites[(f, fn, kind, arg)] = int(n)
    return sites, comments


def render(sites, comments):
    rows = ['\t'.join([*k, str(n)]) for k, n in sorted(sites.items())]
    return '\n'.join(comments + rows) + '\n'


def describe(k, n):
    f, fn, kind, arg = k
    return f'{f} {fn or "(top level)"}: {kind} {arg}' + (f' ×{n}' if n != 1 else '')


def main():
    if sys.argv[1] == 'seed':
        old = Path(TABLE).read_text() if Path(TABLE).is_file() else ''
        Path(TABLE).write_text(render(working_tree(), read_table(old)[1]))
        return
    assert sys.argv[1] == 'check', __doc__
    base, head = sys.argv[2], sys.argv[3]
    table, comments = read_table(subprocess.run(['git', 'show', f'{head}:{TABLE}'], capture_output=True, text=True,
                                                check=True).stdout)
    now = at(head)
    problems = []
    for k in sorted(set(now) | set(table)):
        if now.get(k, 0) != table.get(k, 0):
            what = 'added' if not table.get(k) else 'removed' if not now.get(k) else f'{table[k]} in the table'
            problems.append(f'  {describe(k, now.get(k) or table[k])} ({what})')
    if problems:
        print(f'these heartbeat sites differ from {TABLE}:')
        print('\n'.join(problems))
        print(f'Heartbeat differences are fixed by measuring leap\'s own work (WORKER-RULES: Heartbeats), never by tuning '
              f'a charge for a case. A change the orchestrator approved updates {TABLE} in the same landing '
              f'(heartbeat-check.py seed) with a `# reason:` line naming lab/ideas/heartbeats.md.')
        sys.exit(1)
    shown = subprocess.run(['git', 'show', f'{base}:{TABLE}'], capture_output=True, text=True)
    base_sites, base_comments = read_table(shown.stdout) if shown.returncode == 0 else (Counter(), [])
    if table != base_sites:
        new = [c for c in comments if REASON.match(c) and c not in base_comments]
        if not new:
            print(f'{TABLE} changes its sites against {base[:12]} without a new `# reason:` line naming '
                  'lab/ideas/heartbeats.md: add one (changes to the table go through the orchestrator)')
            sys.exit(1)


main()
