#!/usr/bin/env python3
"""Check that the files stating both kernel soundness theorems hold only the reviewed declarations.

The statement files are `Layered/Theorem.lean`, `Layered/MultiProcessTheorem.lean`, and the
`LeapRefinement.Statement` modules their statements import, closed under their imports inside
`LeapRefinement.Statement`. Each must be listed in `FILES` with the exact set of modules it
imports; imports outside the statement files are the boundary in `BOUNDARY`. Every top-level
command must be a namespace or section command, an `open`, or a declaration listed with its kind
in `statement-files.tsv`, and every listed declaration must be present; no command is indented.
Declarations carry no attributes, and `axiom`, `opaque` and the other commands outside this
grammar are rejected. Each file's git blob id must be the one the manifest records at sign-off,
so any change to a statement file needs a reviewed manifest change. The only theorems are
`kernel_sound` and `kernel_consistent` in `Layered/Theorem.lean` and `Layered/MultiProcessTheorem.lean`,
each public, with the reviewed statement and a proof that names the assembled proof. No statement
file mentions `sorry` or `native_decide`.
"""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import subprocess

REFINEMENT = "kernel/verification/refinement"
MANIFEST = "kernel/verification/audit/statement-files.tsv"
THEOREM = "layered/Layered/Theorem.lean"
MULTI_PROCESS_THEOREM = "layered/Layered/MultiProcessTheorem.lean"
PROOF = "Layered.Stateful.KernelSound"
MULTI_PROCESS_PROOF = "Layered.Stateful.DagSim"

# Each statement file's imports.
FILES = {
    THEOREM: {
        PROOF,
        "LeapRefinement.Statement.BuildPremises",
        "LeapRefinement.Statement.Runs",
        "LeapRefinement.Statement.Soundness",
    },
    MULTI_PROCESS_THEOREM: {
        MULTI_PROCESS_PROOF,
        "LeapRefinement.Statement.BuildPremises",
        "LeapRefinement.Statement.MultiProcessSoundness",
    },
    "src/LeapRefinement/Statement/KernelAPI.lean": {"Kernel", "LeapRefinement.Decode"},
    "src/LeapRefinement/Statement/BuildPremises.lean": {
        "Kernel",
        "LeapRefinement.Statement.KernelAPI",
    },
    "src/LeapRefinement/Statement/Reads.lean": {"Model.Reads"},
    "src/LeapRefinement/Statement/Realizes.lean": {"LeapRefinement.Statement.Reads"},
    "src/LeapRefinement/Statement/Reading.lean": {
        "LeapRefinement.Statement.KernelAPI",
        "LeapRefinement.Statement.Realizes",
    },
    "src/LeapRefinement/Statement/AnswerHolds.lean": {"LeapRefinement.Statement.Reading"},
    "src/LeapRefinement/Statement/Soundness.lean": {
        "LeapRefinement.Statement.Reading",
        "LeapRefinement.Statement.AnswerHolds",
        "Metalean.SetSemantics.Consistency.Environment",
        "Model.Host",
    },
    "src/LeapRefinement/Statement/Runs.lean": {
        "LeapRefinement.Statement.KernelAPI",
        "LeapRefinement.Statement.BuildPremises",
        "LeapRefinement.Host.WellBehaved",
        "LeapRefinement.Statement.Host",
    },
    "src/LeapRefinement/Statement/Host.lean": {"LeapRefinement.Host.Occurrence"},
    "src/LeapRefinement/Statement/MultiProcessAPI.lean": {
        "Kernel",
        "Model.Module.Dag",
        "LeapRefinement.Statement.KernelAPI",
        "LeapRefinement.Statement.BuildPremises",
        "LeapRefinement.Host.Concurrent",
    },
    "src/LeapRefinement/Statement/MultiProcessHost.lean": {
        "LeapRefinement.Statement.MultiProcessAPI",
        "LeapRefinement.Host.ProcessStart",
        "LeapRefinement.Host.SessionProgram",
        "LeapRefinement.Host.Concurrent",
    },
    "src/LeapRefinement/Statement/MultiProcessSoundness.lean": {
        "LeapRefinement.Statement.MultiProcessAPI",
        "LeapRefinement.Statement.MultiProcessHost",
        "LeapRefinement.Statement.Reads",
        "LeapRefinement.Statement.Realizes",
        "LeapRefinement.Statement.Reading",
        "LeapRefinement.Statement.AnswerHolds",
        "LeapRefinement.Statement.Soundness",
        "LeapRefinement.Statement.Runs",
        "Model.Module.Dag",
    },
}

# Modules outside the statement files that they import, and what each one is.
BOUNDARY = {
    PROOF: "the proof of Leap.Statement.kernel_sound",
    MULTI_PROCESS_PROOF: "the proof of Leap.Statement.MultiProcess.kernel_sound",
    "Kernel": "the extracted kernel",
    "LeapRefinement.Decode": "decoders of the extracted kernel's values",
    "Model.Reads": "the Metalean model of names, levels and terms",
    "Model.Host": "the Metalean model of declarations",
    "Metalean.SetSemantics.Consistency.Environment": "Metalean's set-theoretic model of an environment",
    "Model.Module.Dag": "the multi-process model of digests, provenances and event positions",
    "LeapRefinement.Host.WellBehaved": "well-behaved host runs under Runs",
    "LeapRefinement.Host.Occurrence": "the ABI and the process log's labels",
    "LeapRefinement.Host.ProcessStart": "process start and pinned entry code",
    "LeapRefinement.Host.SessionProgram": "session entry code and ABI writebacks",
    "LeapRefinement.Host.Concurrent": "concurrent receiver aliasing and session host primitives",
}

KERNEL_SOUND = """theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    AdmitsAcceptingAndRejectingRuns (Runs b) ∧ ∀ (tr : Transcript), Runs b tr → SoundTranscript tr :=
  Layered.Stateful.kernel_sound_assembled b host"""

MULTI_PROCESS_KERNEL_SOUND = """theorem kernel_sound (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    KernelSoundConclusion b :=
  Layered.Stateful.kernel_sound_multi_process_assembled b host"""

KERNEL_CONSISTENT = """theorem kernel_consistent (b : BuildIdentity) :
    ∀ (tr : Transcript), Runs b tr → ConsistentTranscript tr :=
  Layered.Stateful.kernel_consistent_assembled b"""

MULTI_PROCESS_KERNEL_CONSISTENT = """theorem kernel_consistent (b : BuildIdentity) (host : StdLibAndImagePremises b) :
    ∀ (F : List Transcript) (W : ArtifactProvenance F),
      (∀ (k : Nat) tr, F[k]? = some tr → Runs b (UsedSnapshotWrite W k) tr) → ConsistentFamily F W :=
  Layered.Stateful.kernel_consistent_multi_process_assembled b host"""

# Each theorem file's theorems, by name.
THEOREMS = {
    THEOREM: {"kernel_sound": KERNEL_SOUND, "kernel_consistent": KERNEL_CONSISTENT},
    MULTI_PROCESS_THEOREM: {
        "kernel_sound": MULTI_PROCESS_KERNEL_SOUND,
        "kernel_consistent": MULTI_PROCESS_KERNEL_CONSISTENT,
    },
}

FORBIDDEN = ("sorry", "native_decide")
INDENTED = re.compile(r"(?m)^[ \t]+(?:(?:private|protected|noncomputable|partial|local|scoped) )*"
                      r"(theorem|lemma|axiom|def|abbrev|instance|example|opaque|structure|inductive|class|notation|"
                      r"infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|attribute|set_option|namespace|"
                      r"open|export|universe|variable|mutual|initialize)\b")
STRUCTURAL = re.compile(r"(module|(public |meta )*import|namespace|end|open|section|public section|"
                        r"@\[expose\] public section|noncomputable section|universe|variable)\b")
DECL = re.compile(r"((?:(?:private|protected|noncomputable|partial) )*)"
                  r"(def|abbrev|structure|inductive|class|instance|theorem|lemma|example)\b\s*(.*)", re.S)


def module_path(name):
    for root in ("src", "layered"):
        path = f"{root}/{name.replace('.', '/')}.lean"
        if path in FILES:
            return path
    return None


def strip_comments(text):
    """Blank out nested block comments, docstrings, line comments and string literals, keeping line structure."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
            out.append("  ")
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            out.append("  ")
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = len(text) if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < len(text) and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('"' + " " * (j - i - 1) + '"')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


def commands(code):
    """Split code into top-level commands: each starts at a line in column 0 that does not continue a term."""
    starts = [m.start() for m in re.finditer(r"(?m)^[A-Za-z@#]", code)]
    return [code[a:b].strip() for a, b in zip(starts, starts[1:] + [len(code)])]


def declarations(path, code):
    found = []
    for cmd in commands(code):
        body = cmd
        if STRUCTURAL.match(body):
            continue
        m = DECL.match(body)
        if not m:
            raise ValueError(f"{path}: command outside the statement grammar: {body.splitlines()[0]}")
        mods, kind, rest = m.groups()
        name = rest.split()[0] if rest and rest[0] not in ":({[" else "(anonymous)"
        found.append((path, (mods + kind).strip(), name, cmd))
    return found


def blob_id(data):
    """The git blob id of a file whose bytes are `data`."""
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def check(read):
    """`read(path)` returns the bytes of a file under the refinement root."""
    manifest_rows = list(csv.reader(read("../audit/statement-files.tsv").decode().splitlines(), delimiter="\t"))
    if manifest_rows[0] != ["file", "kind", "name"]:
        raise ValueError("expected file, kind and name in the statement-file manifest")
    reviewed = {tuple(row) for row in manifest_rows[1:]}
    present, theorems, blobs = set(), {}, {}
    todo, seen = list(THEOREMS), set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        data = read(path)
        text = data.decode()
        code = strip_comments(text)
        imports = set(re.findall(r"(?m)^(?:public )?(?:meta )?import\s+(\S+)", code))
        if imports != FILES[path]:
            raise ValueError(f"{path}: imports {sorted(imports)}, reviewed {sorted(FILES[path])}")
        for name in imports:
            target = module_path(name)
            if target is not None:
                todo.append(target)
            elif name.startswith("LeapRefinement.Statement"):
                raise ValueError(f"{path}: imports unaudited statement module {name}")
            elif name not in BOUNDARY:
                raise ValueError(f"{path}: imports {name}, which is outside the reviewed boundary")
        for word in FORBIDDEN:
            if re.search(r"\b" + word + r"\b", code):
                raise ValueError(f"{path}: contains {word}")
        if m := INDENTED.search(code):
            raise ValueError(f"{path}: indented command {m[1]}")
        for file, kind, name, cmd in declarations(path, code):
            if (file, kind, name) not in reviewed:
                raise ValueError(f"{file}: unreviewed declaration {kind} {name}")
            if kind.split()[-1] in ("theorem", "lemma", "example"):
                if file not in THEOREMS or kind != "theorem" or name not in THEOREMS[file]:
                    raise ValueError(f"{file}: theorem {name} in a statement file")
                theorems[(file, name)] = cmd
            present.add((file, kind, name))
        blobs[path] = blob_id(data)
    if seen != set(FILES):
        raise ValueError(f"statement files not reached from theorem roots: {sorted(set(FILES) - seen)}")
    if missing := {row for row in reviewed if row[1] != "blob"} - present:
        raise ValueError(f"missing reviewed declarations: {sorted(missing)}")
    for path, expected in THEOREMS.items():
        for name, expected_cmd in expected.items():
            got = theorems.get((path, name))
            if got is None or " ".join(got.split()) != " ".join(expected_cmd.split()):
                raise ValueError(f"{path}: {name} differs from the reviewed statement and forwarding proof")
    blob_rows = [(row[0], row[2]) for row in manifest_rows[1:] if row[1] == "blob"]
    reviewed_blobs = dict(blob_rows)
    if len(blob_rows) != len(reviewed_blobs) or set(reviewed_blobs) != set(FILES):
        raise ValueError("the manifest must hold exactly one blob row for each statement file")
    for path, blob in sorted(blobs.items()):
        if reviewed_blobs.get(path) != blob:
            raise ValueError(f"{path}: blob {blob} differs from the reviewed blob {reviewed_blobs.get(path)}")
    return len(present)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision", help="candidate commit or tree")
    revision = parser.parse_args().revision

    def read(path):
        full = str(Path(REFINEMENT) / path).replace(f"{REFINEMENT}/../", "kernel/verification/")
        return subprocess.check_output(["git", "cat-file", "blob", f"{revision}:{full}"])

    print(f"{check(read)} reviewed declarations in {len(FILES)} statement files")
