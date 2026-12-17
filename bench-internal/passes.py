"""The pass set of validation output OUT (validate.sh's layout, or a part of it).

passes(out) returns the passing items, one string each: `built PROJECT MODULE` (a module built on own imports), `compatible PROJECT MODULE` (one of those, compatible with stock's), `rc-check PROJECT`
(the rc-check part's build of the project ended without a report; `rc-check-interp PROJECT` the same interpreted, `heap-check PROJECT` with lean-rt's heap-check)
`interp files` (the interp part's native and
interpreted file builds' outputs are the same), `fixture TEST` (a test of the fixtures part that
passed), `leap-build smoke` (leap built and ran the tiny workspace of bench/leap-build), `leap-build FILE.lean` (a standalone regression accepted by stock and Leap), `selfhost toolchain` (the toolchain leap builds itself built), `selfhost test DIR/NAME` (a Lean-test sample test
that passes over it) and `selfhost core MODULE` (a Lean core guard module compatible on own imports over it), and the
headline numbers of the parts present. `passes.py OUT` prints the items."""
import json, sys
from pathlib import Path


def check_builds(d):
    """The projects a check part's directory D has a build log of: its PROJECT.log files, not the part's build.log nor a
    native library's PROJECT.native.log (file_build's)."""
    return sorted(p.stem for p in d.glob('*.log') if p.stem != 'build' and not p.stem.endswith('.native'))


def lines(p):
    return [json.loads(l) for l in p.read_text().splitlines()] if p.exists() else []


def lean_regressions(out):
    """Exit codes from fresh Leap CLI checks of standalone files accepted by stock."""
    results = out / 'leap-build/regressions.tsv'
    complete = out / 'complete.txt'
    if not results.is_file() or (complete.exists() and 'leap-build' not in complete.read_text().split()):
        return {}
    return {name: int(code) for name, code in (line.split('\t') for line in results.read_text().splitlines())}


def passes(out):
    out = Path(out)
    items, heads = set(), []
    for d in sorted(p for p in (out / 'files').glob('*') if p.is_dir()):
        # A module whose native code swallowed a runtime exception (`runtimeSwallowed`) does not count as built.
        rows = [r for r in lines(d / 'status.jsonl') if r['status'] == 'built' and not r['onStandIns'] and not r.get('runtimeSwallowed')]
        for r in rows:
            items.add(f'built {d.name} {r["module"]}')
            if r['compatible']:
                items.add(f'compatible {d.name} {r["module"]}')
        heads.append(f'{d.name}: {len(rows)} built on own imports, {sum(r["compatible"] for r in rows)} compatible')
    for kind in ('rc-check', 'rc-check-interp', 'heap-check'):
        rc = check_builds(out / kind)
        if rc:
            clean = [p for p in rc if not (out / kind / f'{p}.report').exists()
                     and any(l.startswith('file build: ') for l in (out / kind / f'{p}.log').read_text().splitlines())]
            items |= {f'{kind} {p}' for p in clean}
            heads.append(f'{kind}: {len(clean)}/{len(rc)} clean' + ''.join(f', {p} reported' for p in rc if p not in clean))
    if (out / 'interp').is_dir():
        same = not (out / 'interp/files.report').exists()
        items |= {'interp files'} if same else set()
        heads.append(f'interp: native and interpreted outputs {"the same" if same else "differ"}')
    fixtures = out / 'fixtures'
    if fixtures.is_dir():
        rows = lines(fixtures / 'results.jsonl')
        passed = [r['test'] for r in rows if r['pass']]
        items |= {f'fixture {t}' for t in passed}
        heads.append(f'fixtures: {len(passed)}/{len(rows)} pass'
                     + (', the suite did not build' if (fixtures / 'build.report').exists() else ''))
    smoke = out / 'leap-build'
    if smoke.is_dir():
        ok = not (smoke / 'smoke.report').exists()
        items |= {'leap-build smoke'} if ok else set()
        heads.append(f'leap-build: the smoke {"passes" if ok else "fails"}')
        if (smoke / 'early-cutoff.log').exists() or (smoke / 'early-cutoff.report').exists():
            ec_ok = not (smoke / 'early-cutoff.report').exists()
            items |= {'leap-build early-cutoff'} if ec_ok else set()
            heads.append(f'leap-build early-cutoff: {"passes" if ec_ok else "fails"}')
    regressions = lean_regressions(out)
    if regressions:
        passed = {f'leap-build {name}' for name, code in regressions.items() if code == 0}
        items.update(passed)
        failed = [name for name, code in regressions.items() if code != 0]
        heads.append(f'Lean regressions: {len(passed)}/{len(regressions)} pass' +
                     (f', failed: {", ".join(failed)}' if failed else ''))
    selfhost = out / 'selfhost'
    if selfhost.is_dir():
        if (selfhost / 'report').exists():
            heads.append(f'selfhost: {(selfhost / "report").read_text().strip()}')
        else:
            items.add('selfhost toolchain')
            tests = lines(selfhost / 'tests/ours-0.jsonl')
            passed = [r for r in tests if r.get('pass')]
            items |= {f'selfhost test {r["dir"]}/{r["name"]}' for r in passed}
            core = lines(selfhost / 'core/build/status.jsonl')
            ok = [r for r in core if r['status'] == 'built' and r.get('compatible') is True and not r.get('onStandIns')]
            items |= {f'selfhost core {r["module"]}' for r in ok}
            heads.append(f'selfhost: Lean tests {len(passed)}/{len(tests)} pass, core {len(ok)}/{len(core)} compatible on own imports')
    return items, heads


if __name__ == '__main__':
    print(''.join(f'{p}\n' for p in sorted(passes(sys.argv[1])[0])), end='')
