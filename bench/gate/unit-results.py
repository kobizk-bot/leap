#!/usr/bin/env python3
"""unit-results.py UNIT STATUS LOG: unit-tests.sh's result lines of one unit's `cargo test` output LOG (STATUS its exit
status): a line for the unit (cargo's exit status, its test binaries, its targets that did not compile) and a line per
test binary (its tests' outcomes, and whether it reached libtest's summary). cargo's output: `Running [unittests] SRC
(PATH)` starts a binary and `Doc-tests CRATE` the crate's doctests, each a binary of its own here; libtest prints `test
NAME ... ok|FAILED|ignored` per test and `test result: ...` when the binary ends normally; cargo says `process didn't
exit successfully` otherwise."""
import json, re, sys

unit, status, log = sys.argv[1], int(sys.argv[2]), sys.argv[3]
binaries, current, errors = [], None, 0
for line in open(log, errors='replace'):
    line = line.rstrip('\n')
    # A target that did not compile (cargo's `error: could not compile`, once per target); `error: test failed` is a test's.
    if line.startswith('error: could not compile'):
        errors += 1
    if m := re.match(r'\s*(?:Running (?:unittests )?|Doc-tests )(\S+)', line):
        current = {'crate': unit, 'binary': f'{unit}/{m.group(1)}', 'passed': 0, 'failedTests': [], 'completed': False, 'detail': ''}
        binaries.append(current)
    elif current is None:
        continue
    elif m := re.fullmatch(r'test (\S+)(?: - should panic)? \.\.\. (ok|FAILED)', line):
        if m.group(2) == 'ok':
            current['passed'] += 1
        else:
            current['failedTests'].append(m.group(1))
    elif line.startswith('test result: '):
        current['completed'] = True
    elif "process didn't exit successfully" in line and not current['completed']:
        current['detail'] = line.strip()
print(json.dumps({'crate': unit, 'exit': status, 'binaries': len(binaries), 'compileErrors': errors}))
for b in binaries:
    print(json.dumps(b))
