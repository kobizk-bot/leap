"""serve.py DIR PORT READY LOG [CORRUPT]: an HTTP server of DIR at PORT (any free one for 0) that answers range requests
(`Range: bytes=A-B`), as the leap cache's server does; the port it listens at in READY once it does, and a line per
request in LOG. With CORRUPT, a byte
in the middle of each answer of a `*.deferred` file is flipped: a server whose deferred suffixes are not the ones their
records name."""
import http.server, os, sys

root, port, ready, log = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
corrupt = len(sys.argv) > 5


class Handler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        with open(log, 'a') as f:
            f.write(self.path + '\n')
        path = os.path.join(root, self.path.lstrip('/'))
        if not os.path.isfile(path):
            self.send_error(404)
            return
        data = open(path, 'rb').read()
        status, body = 200, data
        spec = self.headers.get('Range')
        if spec and spec.startswith('bytes='):
            a, b = spec[len('bytes='):].split('-')
            a, b = int(a), int(b) if b else len(data) - 1
            status, body = 206, data[a:b + 1]
        if corrupt and path.endswith('.deferred') and body:
            body = bytearray(body)
            body[len(body) // 2] ^= 0xff
            body = bytes(body)
        self.send_response(status)
        self.send_header('Content-Length', str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass


server = http.server.ThreadingHTTPServer(('127.0.0.1', port), Handler)
with open(ready + '.tmp', 'w') as f:
    f.write(str(server.server_address[1]))
os.rename(ready + '.tmp', ready)
server.serve_forever()
