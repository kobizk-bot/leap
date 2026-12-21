#!/usr/bin/env python3
"""Stage the stock declarations, records, parser entries and messages for a cold build. A module's messages are its
workspace's stock build's (verif-elab/WORKSPACE-env/messages.jsonl) when the workspace's reference has a row of it: a
module's messages can depend on the directory it is built in (Mathlib's bibliography checks read docs/references.bib
there), and the cold build builds every module in the workspace's; otherwise the shared Mathlib reference's."""
import json
from pathlib import Path
import sys


class Reference:
    def __init__(self, modules, meta, parser, messages, expected_format):
        self.modules = modules
        self.meta = meta
        module_format, meta_format = expected_format.split("/")
        for folder, fingerprint in ((modules, module_format), (meta, meta_format)):
            if (folder / "export-format").read_text().strip() != fingerprint:
                raise SystemExit(f"{folder}: expected stock export format {fingerprint}")

        names = (modules / "modules.txt").read_text()
        if (meta / "modules.txt").read_text() != names:
            raise SystemExit(f"{meta}: module order differs from {modules}")
        names = names.splitlines()
        self.index = {name: i for i, name in enumerate(names)}
        self.visibility = (modules / "visibility.jsonl").read_text().splitlines()
        if len(self.index) != len(names) or len(self.visibility) != len(names):
            raise SystemExit(f"{modules}: invalid module or visibility rows")

        self.parser_header = []
        self.parser = {}
        with parser.open() as rows:
            for line in rows:
                entry = json.loads(line)
                if "module" in entry:
                    self.parser[".".join(map(str, entry["module"]))] = line
                else:
                    self.parser_header.append(line)
        with messages.open() as rows:
            self.messages = {json.loads(line)["module"]: line for line in rows}


def main(build, shared, mathlib_parser, expected_format, out):
    """`mathlib_parser` is the shared Mathlib pin's stock parser export, or `none` for a workspace whose own reference
    is all of it: one without Mathlib, or on a Mathlib of its own."""
    inputs = dict(line.split(" ", 1) for line in (build / "inputs.txt").read_text().splitlines())
    mathlib = None
    if mathlib_parser != "none":
        mathlib_modules = shared / "term-elab/mathlib-modules"
        mathlib = Reference(mathlib_modules, shared / "term-elab/meta", Path(mathlib_parser),
                            mathlib_modules / "messages.jsonl", expected_format)
    project = None
    workspace = inputs["Workspace"]
    if workspace != "mathlib":
        env = shared / "verif-elab" / f"{workspace}-env"
        parser = shared / "parse/stock" / workspace / "export.jsonl"
        project = Reference(env / "modules", env / "meta", parser, env / "messages.jsonl", expected_format)

    modules = out / "modules"
    meta = out / "meta"
    modules.mkdir(parents=True)
    meta.mkdir()
    names = []
    with ((modules / "visibility.jsonl").open("w") as visibility,
          (out / "parser.jsonl").open("w") as parser,
          (out / "messages.jsonl").open("w") as messages,
          (build / "status.jsonl").open() as rows):
        parser.writelines((mathlib or project).parser_header)
        for line in rows:
            row = json.loads(line)
            if row["status"] != "built":
                continue
            name = row["module"]
            ref = mathlib
            if mathlib is None or (project is not None and name in project.index
                                   and name != "Mathlib" and not name.startswith("Mathlib.")):
                ref = project
            if name not in ref.index or name not in ref.parser:
                raise SystemExit(f"{name}: missing stock declarations or parser entries in {ref.modules}")
            source = ref.index[name]
            index = len(names)
            names.append(name)
            (modules / f"{index}.bin").symlink_to(ref.modules / f"{source}.bin")
            (meta / f"{index}.jsonl").symlink_to(ref.meta / f"{source}.jsonl")
            print(ref.visibility[source], file=visibility)
            parser.write(ref.parser[name])
            message_rows = project.messages if project is not None and name in project.messages else ref.messages
            if name in message_rows:
                messages.write(message_rows[name])

    module_list = "".join(f"{name}\n" for name in names)
    (modules / "modules.txt").write_text(module_list)
    (meta / "modules.txt").write_text(module_list)


if __name__ == "__main__":
    build, shared, parser, expected_format, out = sys.argv[1:]
    main(Path(build), Path(shared), parser, expected_format, Path(out))
