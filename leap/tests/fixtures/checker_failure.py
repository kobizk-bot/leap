"""One host error for the open document, then a successful edit in the same server."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "bench/lsp"))
from diff import LspClient

binary, project, shim, marker = sys.argv[1:]
source = Path(project) / "Example.lean"
source.write_text("import Init\n")
uri = source.as_uri()


def check_edit(prefix):
    # The CLI probe left the marker in place. Arm the fault only after template startup.
    client = LspClient([binary, "serve"], Path(project), env={"LD_PRELOAD": shim, "CHECKER_FAILURE_MARKER": marker})
    client.start()
    try:
        client.initialize()
        client.did_open(uri, source.read_text())
        client.wait_for_diagnostics(uri, 1)
        Path(marker).unlink()
        text = source.read_text() + prefix + "def a := 2\n"
        hover = {"textDocument": {"uri": uri}, "position": {"line": text.count("\n") - 1, "character": 4}}
        start = len(client.diag_events)
        client.did_change(uri, 2, [{"text": text}])
        client.wait_for_diagnostics(uri, 2)
        assert Path(marker).exists()
        events = [e for e in client.diag_events[start:] if e["uri"] == uri and e["diagnostics"]]
        assert len(events) == 1 and not events[0].get("isIncremental"), events
        diagnostics = events[0]["diagnostics"]
        assert len(diagnostics) == 1 and diagnostics[0]["severity"] == 1, diagnostics
        assert diagnostics[0]["message"].startswith("unexpected internal error: kernel: cannot create checker thread:"), diagnostics
        assert client.request("textDocument/hover", hover)["result"] is None

        client.did_change(uri, 3, [{"text": text + "def b := a\n"}])
        client.wait_for_diagnostics(uri, 3)
        errors = [d for d in client.diagnostics.get(uri) if d.get("severity") == 1]
        assert not errors, errors
        assert client.request("textDocument/hover", hover)["result"] is not None
        client.did_close(uri)
        assert client.shutdown_and_exit() == 0
    finally:
        client.close()
        print("\n".join(client.stderr_lines), file=sys.stderr)


check_edit("")
check_edit("set_option Elab.async false\n")
