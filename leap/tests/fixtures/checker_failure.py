"""One host error for the open document, then a successful edit in the same server."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

binary, project, shim, marker = sys.argv[1:]
source = Path(project) / "Example.lean"
source.write_text("import Init\n")
uri = source.as_uri()
# The CLI probe left the marker in place. Arm the fault only after template startup.
client = LspClient([binary, "serve"], Path(project), env={"LD_PRELOAD": shim, "CHECKER_FAILURE_MARKER": marker})
client.start()
try:
    client.initialize()
    client.did_open(uri, source.read_text())
    client.wait_for_diagnostics(uri, 1)
    Path(marker).unlink()
    text = "import Init\n\ndef a := 2\n"
    for version, contents in [(2, text), (3, text + "def b := a\n")]:
        client.did_change(uri, version, [{"text": contents}])
        client.wait_for_diagnostics(uri, version)
        errors = [d["message"] for d in client.diagnostics.get(uri) if d.get("severity") == 1]
        if version == 2:
            assert Path(marker).exists()
            assert len(errors) == 1 and errors[0].startswith("unexpected internal error: kernel: cannot create checker thread:"), errors
        else:
            assert not errors, errors
    client.did_close(uri)
    assert client.shutdown_and_exit() == 0
finally:
    client.close()
    print("\n".join(client.stderr_lines), file=sys.stderr)
