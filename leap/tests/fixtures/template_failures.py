"""Request a file worker while the template is loading and check the first JSON-RPC response."""
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import time

exe, template, name = sys.argv[1:]
home = Path.home()
programs = home / ".cache/leap/lsp-server"


def probe(target, *expected):
    tmp = home / target
    tmp.mkdir()
    evict = tmp / f"{name}.cache-evict"
    env = dict(os.environ, TMPDIR=str(tmp), LEAP_BUILD_CACHE=str(tmp / "snapshots"),
               LEAP_CACHE_EVICT=str(evict), LEAP_CACHE_FAILURE=str(tmp / f"{name}.cache-failure"),
               LD_PRELOAD=str(home / "faults.so"), FULL_PATH=target, IMAGE_ATTEMPTS=str(tmp / "attempts"))
    if target == "warm":
        del env["FULL_PATH"]
    with subprocess.Popen([exe, "lsp-template"], stdin=subprocess.PIPE, env=env) as child:
        try:
            child.stdin.write(template.encode())
            child.stdin.close()
            deadline = time.monotonic() + 180
            with socket.socket(socket.AF_UNIX) as stream:
                stream.settimeout(180)
                while True:
                    assert child.poll() is None and time.monotonic() < deadline, target
                    if target == "warm":
                        if list(programs.glob("*/set/modules.txt")):
                            return
                    else:
                        try:
                            stream.connect("\0" + name)
                            break
                        except ConnectionRefusedError:
                            pass
                    time.sleep(0.02)
                stream.sendall(b"F")
                with stream.makefile("rb") as reader:
                    header = reader.readline()
                    assert header.startswith(b"Content-Length: ") and reader.readline() == b"\r\n", (target, header)
                    reply = json.loads(reader.read(int(header.split()[1])))
                assert reply["method"] == "$/leap/templateFailed", (target, reply)
                assert all(part in reply["params"]["message"] for part in expected), (target, reply)
                assert not list(tmp.glob("leap-lsp-base-*")), target
                assert not list(programs.glob("*.tmp.*")), target
                assert not list((tmp / "snapshots").glob("*.tmp")), target
                if target == "cache-incomplete":
                    assert evict.is_file() and child.wait(timeout=5) == 1
        finally:
            child.kill()


probe("cache-incomplete", "the leap cache: LeapServer is offline")
probe("program-set", "modules.txt", "No space left on device")
# Only the template should need to write a kernel image, not its nested build.
probe("warm")
probe("lose-worker", "prepare dependency kernel image", "kernel worker")
