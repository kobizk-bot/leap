#!/usr/bin/env python3
"""session.py OUT: a language-server session on this checkout's leap, the CI's check that the server survives an edit.

In a copy of the fixture project (bench/lsp/fixture: Fixture.lean, which imports the project's Fixture/Dep.lean), it runs
leap's server as vscode-lean4 runs `lake serve` (leap/target/release/leap-elab under the name `lake`, in the environment
it is given: LEAP_TOOLCHAIN or the installed toolchain set), opens Fixture.lean and waits until it is processed, then
edits its first definition, which rolls the session back to before it and elaborates the rest again, and waits until
the new version is processed, reverts the edit, then opens Fixture/Dep.lean, a module of the open file's closure, and waits until it is
processed, then closes the files and shuts the server down. Fixture.lean is opened without a `dependencyBuildMode`, which
the server takes as stock's does (always: it builds Fixture.Dep, which Fixture.lean imports, before elaborating it), and
Fixture/Dep.lean with `once`, as vscode-lean4 asks when it builds dependencies. It writes OUT/lsp.json, `{"pass": bool, "detail": "..."}`, and exits 1
when the session fails: the server exits or panics, a version is not processed within the limit, the first version has
an error, the edited one lacks the error its changed definition causes (the example after it no longer holds), or the
module of its closure has an error."""
import json, os, queue, shutil, subprocess, sys, tempfile, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
BIN = HERE.parent.parent / 'leap/target/release/leap-elab'
LIMIT = 240


def session(work: Path, stderr: Path) -> str | None:
    """The session's failure, or None."""
    text = (work / 'Fixture.lean').read_text()
    uri = (work / 'Fixture.lean').as_uri()
    dep_text = (work / 'Fixture/Dep.lean').read_text()
    dep_uri = (work / 'Fixture/Dep.lean').as_uri()
    with open(stderr, 'wb') as err:
        p = subprocess.Popen(['bash', '-c', f'exec -a lake {BIN} serve'], cwd=work, stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=err)
    q: queue.Queue = queue.Queue()

    def read():
        while True:
            n = None
            while True:
                line = p.stdout.readline()
                if not line:
                    q.put(None)
                    return
                line = line.strip()
                if not line:
                    break
                if line.lower().startswith(b'content-length:'):
                    n = int(line.split(b':')[1])
            q.put(json.loads(p.stdout.read(n)))
    threading.Thread(target=read, daemon=True).start()

    def send(msg):
        body = json.dumps(msg).encode()
        p.stdin.write(b'Content-Length: %d\r\n\r\n' % len(body) + body)
        p.stdin.flush()

    diagnostics: dict[tuple[str, int], list] = {}

    def wait(pred, what):
        end = time.time() + LIMIT
        while True:
            try:
                m = q.get(timeout=1)
            except queue.Empty:
                # A worker that panics leaves the watchdog running: its stderr says so at once.
                log = stderr.read_text(errors='replace')
                if 'panicked' in log:
                    raise RuntimeError('the server panicked: ' + log[log.index('panicked'):][:500])
                if time.time() > end:
                    raise RuntimeError(f'no {what} within {LIMIT} s')
                continue
            if m is None:
                raise RuntimeError(f'the server exited (status {p.wait()}) before {what}')
            if m.get('method') == 'textDocument/publishDiagnostics':
                # An incremental report adds to the version's diagnostics; another replaces them.
                key = (m['params']['uri'], m['params'].get('version'))
                if m['params'].get('isIncremental'):
                    diagnostics.setdefault(key, []).extend(m['params']['diagnostics'])
                else:
                    diagnostics[key] = m['params']['diagnostics']
            if pred(m):
                return m

    def processed(version, file=uri):
        return lambda m: (m.get('method') == '$/lean/fileProgress' and m['params']['textDocument']['uri'] == file
                          and m['params']['textDocument'].get('version') == version and not m['params']['processing'])

    def errors(version, file=uri):
        return [d for d in diagnostics.get((file, version), []) if d.get('severity') == 1]

    try:
        send({'jsonrpc': '2.0', 'id': 0, 'method': 'initialize', 'params': {
            'processId': os.getpid(), 'rootUri': work.as_uri(), 'initializationOptions': {'hasWidgets': True},
            'capabilities': {'lean': {'incrementalDiagnosticSupport': True, 'silentDiagnosticSupport': True}}}})
        wait(lambda m: m.get('id') == 0, 'initialize response')
        send({'jsonrpc': '2.0', 'method': 'initialized', 'params': {}})
        send({'jsonrpc': '2.0', 'method': 'textDocument/didOpen',
              'params': {'textDocument': {'uri': uri, 'languageId': 'lean4', 'version': 1, 'text': text}}})
        wait(processed(1), 'processing of the opened file')
        if errors(1):
            return f'the opened file has errors: {errors(1)}'
        edited = text.replace('def originalPrefix', 'def editedPrefix', 1)
        edited = edited.replace('def fixtureBase : Nat := 1', 'def fixtureBase : Nat := 2', 1)
        send({'jsonrpc': '2.0', 'method': 'textDocument/didChange',
              'params': {'textDocument': {'uri': uri, 'version': 2}, 'contentChanges': [{'text': edited}]}})
        wait(processed(2), 'processing of the edit')
        example_line = next(i for i, line in enumerate(edited.splitlines()) if line.startswith('example '))
        if [d['range']['start']['line'] for d in errors(2)] != [example_line]:
            return f'expected just the example to fail after the edit: {diagnostics.get((uri, 2))}'
        send({'jsonrpc': '2.0', 'method': 'textDocument/didChange',
              'params': {'textDocument': {'uri': uri, 'version': 3}, 'contentChanges': [{'text': text}]}})
        wait(processed(3), 'processing of the reverted edit')
        if errors(3):
            return f'the restored file has errors: {errors(3)}'
        send({'jsonrpc': '2.0', 'method': 'textDocument/didOpen',
              'params': {'textDocument': {'uri': dep_uri, 'languageId': 'lean4', 'version': 1, 'text': dep_text},
                         'dependencyBuildMode': 'once'}})
        wait(processed(1, dep_uri), 'processing of the module of its closure')
        if errors(1, dep_uri):
            return f'the module of its closure has errors: {errors(1, dep_uri)}'
        send({'jsonrpc': '2.0', 'method': 'textDocument/didClose', 'params': {'textDocument': {'uri': dep_uri}}})
        send({'jsonrpc': '2.0', 'method': 'textDocument/didClose', 'params': {'textDocument': {'uri': uri}}})
        send({'jsonrpc': '2.0', 'id': 1, 'method': 'shutdown', 'params': None})
        wait(lambda m: m.get('id') == 1, 'shutdown response')
        send({'jsonrpc': '2.0', 'method': 'exit', 'params': None})
        p.wait(timeout=30)
        return None
    except (RuntimeError, BrokenPipeError, subprocess.TimeoutExpired) as e:
        return str(e)
    finally:
        if p.poll() is None:
            p.kill()
            p.wait()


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
