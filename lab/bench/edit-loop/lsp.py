"""Edit-loop benchmark through the Lean language server.

Usage: python3 -I lsp.py PROJECT OUT.json

Opens a file in `lake serve`, waits until it is fully elaborated, then applies
an edit and its revert in turn, timing each from `didChange` until the server
reports no remaining processing for the new version.
"""
import json
import os
import pathlib
import signal
import subprocess
import sys
import threading
import time

PROJECT, OUT = sys.argv[1], sys.argv[2]
NEW_THEOREM = "\ntheorem leap_bench_new : (1 : Nat) + 1 = 2 := rfl\n"
REPEATS = 3


def proof_edit(text, line):
    lines = text.split("\n")
    assert lines[line - 1].endswith(":= by"), lines[line - 1]
    nxt = lines[line]
    lines.insert(line, " " * (len(nxt) - len(nxt.lstrip())) + "have _leap : True := trivial")
    return "\n".join(lines)


CASES = [
    ("leaf-proof", "CompPoly/Multilinear/Equiv.lean", lambda t: proof_edit(t, 48)),
    ("hub-proof", "CompPoly/Univariate/Raw/Proofs.lean", lambda t: proof_edit(t, 38)),
    ("hub-append", "CompPoly/Univariate/Raw/Proofs.lean", lambda t: t + NEW_THEOREM),
]


class Server:
    def __init__(self):
        self.p = subprocess.Popen(["lake", "serve"], cwd=PROJECT, stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                  start_new_session=True)
        self.cond = threading.Condition()
        self.done = {}  # uri -> latest version with empty processing
        self.next_id = 0
        threading.Thread(target=self.reader, daemon=True).start()

    def send(self, msg):
        body = json.dumps(dict(jsonrpc="2.0", **msg)).encode()
        self.p.stdin.write(b"Content-Length: %d\r\n\r\n" % len(body) + body)
        self.p.stdin.flush()

    def request(self, method, params):
        self.next_id += 1
        self.send({"id": self.next_id, "method": method, "params": params})

    def reader(self):
        f = self.p.stdout
        while True:
            header = {}
            while (line := f.readline().decode()) not in ("\r\n", ""):
                k, v = line.split(":", 1)
                header[k.lower()] = v.strip()
            if not header:
                return
            msg = json.loads(f.read(int(header["content-length"])))
            if "id" in msg and "method" in msg:  # server request
                self.send({"id": msg["id"], "result": None})
            elif msg.get("method") == "$/lean/fileProgress":
                doc = msg["params"]["textDocument"]
                if not msg["params"]["processing"]:
                    with self.cond:
                        self.done[doc["uri"]] = doc.get("version") or 0
                        self.cond.notify_all()

    def wait(self, uri, version, timeout=1800):
        with self.cond:
            ok = self.cond.wait_for(lambda: self.done.get(uri, -1) >= version, timeout)
        assert ok, f"timeout waiting for {uri} v{version}"


def run_case(name, path, edit):
    srv = Server()
    uri = pathlib.Path(PROJECT, path).as_uri()
    srv.request("initialize", {"processId": os.getpid(), "rootUri": pathlib.Path(PROJECT).as_uri(),
                               "capabilities": {}})
    srv.send({"method": "initialized", "params": {}})
    text = (pathlib.Path(PROJECT) / path).read_text()
    edited = edit(text)
    t0 = time.monotonic()
    srv.send({"method": "textDocument/didOpen", "params": {"textDocument": {
        "uri": uri, "languageId": "lean4", "version": 1, "text": text}}})
    srv.wait(uri, 1)
    result = {"case": name, "file": path, "load": round(os.getloadavg()[0], 1),
              "open": round(time.monotonic() - t0, 2), "edit": [], "revert": []}
    version = 1
    for _ in range(REPEATS):
        for key, body in (("edit", edited), ("revert", text)):
            version += 1
            t0 = time.monotonic()
            srv.send({"method": "textDocument/didChange", "params": {
                "textDocument": {"uri": uri, "version": version},
                "contentChanges": [{"text": body}]}})
            srv.wait(uri, version)
            result[key].append(round(time.monotonic() - t0, 2))
    os.killpg(srv.p.pid, signal.SIGKILL)
    srv.p.wait()
    return result


results = []
for case in CASES:
    r = run_case(*case)
    print(json.dumps(r), flush=True)
    results.append(r)
    with open(OUT, "w") as f:
        json.dump({"project": PROJECT, "runs": results}, f, indent=1)
