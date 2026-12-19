"""lsp.py FILE...: open the FILEs, of one workspace, in one language server (`lake serve` through leap, LEAP the binary)
and print the messages of the diagnostics it publishes for each, one per line as `FILE: MESSAGE`, once each file is
processed or its worker ended. It fails when a file is not processed within ten minutes."""
import json, os, subprocess, sys, time

leap = os.environ['LEAP']
paths = [os.path.abspath(p) for p in sys.argv[1:]]
uris = {'file://' + p: os.path.basename(p) for p in paths}
# argv[0] `lake`: leap serves as Lake's `lake serve`, as an editor starts it.
server = subprocess.Popen(['lake', 'serve'], executable=leap, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          cwd=os.path.dirname(paths[0]), start_new_session=True)


def send(msg):
    body = json.dumps(msg).encode()
    server.stdin.write(b'Content-Length: %d\r\n\r\n' % len(body) + body)
    server.stdin.flush()


def receive():
    length = None
    while True:
        line = server.stdout.readline()
        if not line:
            return None
        line = line.strip()
        if not line:
            break
        if line.lower().startswith(b'content-length:'):
            length = int(line.split(b':')[1])
    return json.loads(server.stdout.read(length))


send({'jsonrpc': '2.0', 'id': 0, 'method': 'initialize', 'params': {'processId': os.getpid(), 'rootUri': 'file://' + os.path.dirname(paths[0]), 'capabilities': {}}})
send({'jsonrpc': '2.0', 'method': 'initialized', 'params': {}})
for p in paths:
    send({'jsonrpc': '2.0', 'method': 'textDocument/didOpen', 'params': {'textDocument': {'uri': 'file://' + p, 'languageId': 'lean4', 'version': 1, 'text': open(p).read()}}})
deadline, diagnostics, done = time.time() + 600, {u: [] for u in uris}, set()
while time.time() < deadline and len(done) < len(uris):
    msg = receive()
    if msg is None:
        break
    params = msg.get('params') or {}
    if msg.get('method') == 'textDocument/publishDiagnostics' and params.get('uri') in uris:
        diagnostics[params['uri']] = [d['message'] for d in params['diagnostics']]
    if msg.get('method') == '$/lean/fileProgress' and params['textDocument']['uri'] in uris:
        processing = params['processing']
        # Done: nothing left to process, or a fatal error (kind 2) over the file, whose diagnostics come before it.
        if not processing or any(p.get('kind') == 2 for p in processing):
            done.add(params['textDocument']['uri'])
for uri, messages in diagnostics.items():
    for d in messages:
        print(uris[uri] + ': ' + d.replace('\n', ' '))
send({'jsonrpc': '2.0', 'id': 1, 'method': 'shutdown', 'params': None})
send({'jsonrpc': '2.0', 'method': 'exit', 'params': None})
try:
    server.wait(timeout=30)
except subprocess.TimeoutExpired:
    os.killpg(server.pid, 9)
if len(done) < len(uris):
    sys.exit('lsp.py: not processed: ' + ', '.join(sorted(uris[u] for u in uris if u not in done)))
