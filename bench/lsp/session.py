#!/usr/bin/env python3
"""Compare edited Leap documents with clean elaborations of the same text.

Run as session.py OUT on a copy of the fixture, using the release binary under
the name lake. The initial open exercises the editor's default dependency
build mode and the open of the dependency exercises once. OUT contains the
server log and the gate's lsp.json verdict.
"""

import json
from pathlib import Path
import random
import re
import shutil
import sys
import tempfile
import time

from diff import LspClient, check_progress_invariants, utf16_len

HERE = Path(__file__).resolve().parent
BIN = HERE.parent.parent / 'leap/target/release/leap-elab'


def versions(text: str) -> list[str]:
    """Move and replace declarations above a proof, edit the proof, and undo."""
    edited = text.replace('def originalPrefix', 'def editedPrefix', 1)
    edited = edited.replace('def fixtureBase : Nat := 1', 'def fixtureBase : Nat := 2', 1)
    variants = [
        text.replace('def fixtureNext', 'def newPrefix := fixtureBase\n\ndef fixtureNext', 1),
        text.replace('  simp [', '  change 0 < n + fixtureBase\n  simp [', 1),
        text.replace('example (unused', 'example (other', 1),
    ]
    random.Random(42).shuffle(variants)
    moved_header = '-- Editor fixture λ\n\n' + text
    return [text, edited, text, *variants, text, moved_header, text]


def observe(client: LspClient, uri: str, version: int, text: str) -> dict:
    client.wait_for_diagnostics(uri, version)
    check_progress_invariants(client.progress_events, uri, version, 'fixture')
    wait = client.request('$/lean/waitForILeans', {'uri': uri, 'version': version})
    if 'error' in wait:
        raise RuntimeError(f'v{version} references failed: {wait}')

    def query(method: str, token: str, **params):
        before = text[:text.index(token)]
        pos = {'line': before.count('\n'), 'character': utf16_len(before.split('\n')[-1])}
        response = client.request(method, {'textDocument': {'uri': uri}, 'position': pos, **params})
        if not response.get('result'):
            raise RuntimeError(f'v{version} empty {method} at {pos}: {response}')
        return response['result']

    return {
        'diagnostics': client.diagnostics.get(uri),
        'goals': query('$/lean/plainGoal', 'simp ['),
        'hover': query('textDocument/hover', 'fixtureBase]'),
        'import': query('textDocument/definition', 'Fixture.Dep'),
        'definition': query('textDocument/definition', 'fixtureBase]'),
        'references': query('textDocument/references', 'fixtureBase]', context={'includeDeclaration': True}),
    }


def exercise(client: LspClient, work: Path) -> tuple[list[str], int]:
    fixture = work / 'Fixture.lean'
    dep = work / 'Fixture/Dep.lean'
    uri = fixture.as_uri()
    texts = versions(fixture.read_text())
    client.initialize()
    client.notify('textDocument/didOpen', {
        'textDocument': {'uri': uri, 'languageId': 'lean4', 'version': 1, 'text': texts[0]},
    })
    observed = {}
    for version, text in enumerate(texts, 1):
        if version > 1:
            client.did_change(uri, version, [{'text': text}])
        result = observe(client, uri, version, text)
        errors = [d for d in result['diagnostics'] if d.get('severity') == 1]
        example = next(i for i, line in enumerate(text.splitlines()) if line.startswith('example '))
        expected = [example] if version == 2 else []
        if [d['range']['start']['line'] for d in errors] != expected:
            raise RuntimeError(f'v{version} expected errors on lines {expected}, got {errors}')
        if text in observed and result != observed[text]:
            raise RuntimeError(f'v{version} revert changed the document: {result} vs {observed[text]}')
        observed[text] = result

    # A new worker for the same URI has no command history. Keep the numbers
    # distinct so an old diagnostic or a cached reference cannot pass the test.
    for version, (text, edited) in enumerate(observed.items(), len(texts) + 1):
        client.did_close(uri)
        client.did_open(uri, text, version, 'once')
        fresh = observe(client, uri, version, text)
        for key in fresh:
            if edited[key] != fresh[key]:
                raise RuntimeError(f'v{version} {key} differ after editing: {edited[key]} vs clean {fresh[key]}')

    client.did_open(dep.as_uri(), dep.read_text(), dependency_build_mode='once')
    client.wait_for_diagnostics(dep.as_uri(), 1)
    errors = [d for d in client.diagnostics.get(dep.as_uri()) if d.get('severity') == 1]
    if errors:
        raise RuntimeError(f'dependency has errors: {errors}')
    client.did_close(dep.as_uri())
    client.did_close(uri)
    if client.shutdown_and_exit():
        raise RuntimeError('server exited with an error')
    return texts, len(observed)


def session(work: Path, stderr: Path) -> str | None:
    client = LspClient(['bash', '-c', 'exec -a lake "$1" serve', 'lake', str(BIN)], work,
                       env={'LEAP_LSP_STATS': '1'}, timeout=240)
    client.start()
    try:
        texts, fresh_count = exercise(client, work)
    except (RuntimeError, AssertionError, BrokenPipeError, TimeoutError) as e:
        return str(e)
    finally:
        client.close()
        stderr.write_text('\n'.join(client.stderr_lines) + '\n')

    pattern = r'leap-lsp-stats: uri=\S+/Fixture\.lean version=(\d+) reused=(\d+) elaborated=(\d+)'
    stats = [(int(v), int(r), int(n)) for v, r, n in re.findall(pattern, stderr.read_text())]
    if sorted(v for v, _, _ in stats) != list(range(1, len(texts) + fresh_count + 1)):
        return f'expected one elaboration for every document version, got {stats}'
    for version, reused, elaborated in stats:
        # The post-import snapshot is index zero. A header edit drops all declarations.
        should_reuse = (1 < version <= len(texts)
                        and texts[version - 2].split('deriving', 1)[0] == texts[version - 1].split('deriving', 1)[0])
        if not elaborated or bool(reused) != should_reuse:
            return f'unexpected command reuse for version {version} in {stats}'
    return None


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    stderr = out / 'lsp.stderr'
    start = time.time()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp) / 'fixture'
        shutil.copytree(HERE / 'fixture', work)
        failure = session(work, stderr)
    log = stderr.read_text(errors='replace')
    if failure is None and 'panicked' in log:
        failure = 'the server panicked: ' + log[log.index('panicked'):][:500]
    detail = failure or f'opened, edited and closed in {time.time() - start:.1f} s'
    (out / 'lsp.json').write_text(json.dumps({'pass': failure is None, 'detail': detail}) + '\n')
    print(detail)
    sys.exit(0 if failure is None else 1)


if __name__ == '__main__':
    main()
