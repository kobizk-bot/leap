#!/usr/bin/env python3
"""The statement-file check accepts the committed statement files and rejects each planted change."""
from pathlib import Path
import runpy

audit = Path(__file__).resolve().parents[1]
checker = runpy.run_path(str(audit / "check-statement-files.py"))
refinement = audit.parent / "refinement"
check = checker["check"]

THEOREM = "layered/Layered/Theorem.lean"
MULTI_PROCESS_THEOREM = "layered/Layered/MultiProcessTheorem.lean"
SOUNDNESS = "src/LeapRefinement/Statement/Soundness.lean"
MULTI_PROCESS_SOUNDNESS = "src/LeapRefinement/Statement/MultiProcessSoundness.lean"
READS = "src/LeapRefinement/Statement/Reads.lean"
READING = "src/LeapRefinement/Statement/Reading.lean"
KERNEL_API = "src/LeapRefinement/Statement/KernelAPI.lean"
HOST = "src/LeapRefinement/Statement/Host.lean"


def reader(edits):
    def read(path):
        data = (refinement / path).read_bytes()
        return edits[path](data.decode()).encode() if path in edits else data
    return read


def end_of(text, ns="Leap.Statement"):
    """Insert before the file's final `end` of its namespace."""
    head, sep, tail = text.rpartition(f"end {ns}")
    assert sep
    return lambda extra: head + extra + "\n" + sep + tail


def replaced(old, new):
    def edit(text):
        assert old in text, old
        return text.replace(old, new, 1)
    return edit


def reject(name, edits, reason):
    try:
        check(reader(edits))
    except ValueError as error:
        if reason not in str(error):
            raise SystemExit(f"{name}: rejected for another reason: {error}")
        print(f"{name}: {error}")
    else:
        raise SystemExit(f"{name}: accepted")


print(f"committed: {check(reader({}))} reviewed declarations")
reject("private def", {SOUNDNESS: lambda t: end_of(t)("private def unrelated : Nat := 0\n")},
       "unreviewed declaration private def unrelated")
reject("kernel_sound deleted", {THEOREM: lambda t: t[:t.index("theorem kernel_sound")] + "end Leap.Statement\n"},
       "missing reviewed declarations")
reject("other proof", {THEOREM: replaced("Layered.Stateful.kernel_sound_assembled b host",
                                         "Layered.Stateful.kernel_sound_assembled b host |>.imp id id")},
       "differs from the reviewed statement")
reject("weaker statement", {THEOREM: replaced("AdmitsAcceptingAndRejectingRuns (Runs b) ∧ ", "")},
       "differs from the reviewed statement")
reject("mp other proof", {MULTI_PROCESS_THEOREM: replaced(
    "Layered.Stateful.kernel_sound_multi_process_assembled b host",
    "Layered.Stateful.kernel_sound_multi_process_assembled b host |>.imp id id")},
    "differs from the reviewed statement")
reject("mp helper theorem", {MULTI_PROCESS_SOUNDNESS: lambda t: end_of(t, "Leap.Statement.MultiProcess")(
    "theorem helper : True := trivial\n")},
    "unreviewed declaration theorem helper")
reject("consistent other proof", {THEOREM: replaced("Layered.Stateful.kernel_consistent_assembled b\n",
                                                    "Layered.Stateful.kernel_consistent_assembled b |> id\n")},
       "kernel_consistent differs from the reviewed statement")
reject("mp consistent weaker statement", {MULTI_PROCESS_THEOREM: replaced(
    "→ ConsistentFamily F W :=", "→ True ∨ ConsistentFamily F W :=")},
    "kernel_consistent differs from the reviewed statement")
reject("private kernel_sound", {THEOREM: replaced("theorem kernel_sound", "private theorem kernel_sound")},
       "unreviewed declaration private theorem kernel_sound")
reject("helper theorem", {READS: lambda t: end_of(t)("theorem helper : True := trivial\n")},
       "unreviewed declaration theorem helper")
reject("kind change", {SOUNDNESS: replaced("def SoundTranscript", "abbrev SoundTranscript")},
       "unreviewed declaration abbrev SoundTranscript")
reject("extra import", {READING: replaced("public import LeapRefinement.Statement.Realizes",
                                          "public import LeapRefinement.Statement.Realizes\n"
                                          "public import LeapRefinement.Statement.TranscriptFacts")},
       "imports")
reject("native_decide", {KERNEL_API: lambda t: end_of(t)("def answer : Bool := by native_decide\n")},
       "native_decide")
reject("notation", {SOUNDNESS: lambda t: end_of(t)("notation \"⊨\" => SoundTranscript\n")},
       "command outside the statement grammar")
reject("commented kernel_sound", {THEOREM: lambda t: t.replace("theorem kernel_sound", "/- theorem kernel_sound", 1)
                                  .replace("kernel_sound_assembled b host", "kernel_sound_assembled b host -/", 1)},
       "missing reviewed declarations")
reject("attribute", {SOUNDNESS: replaced("def SoundTranscript", "@[implemented_by id] def SoundTranscript")},
       "command outside the statement grammar")
reject("changed body", {SOUNDNESS: replaced("def SoundTranscript (tr : Transcript) : Prop :=\n",
                                          "def SoundTranscript (tr : Transcript) : Prop :=\n  True ∨\n")},
       "differs from the reviewed blob")
reject("changed namespace", {SOUNDNESS: lambda t: end_of(t)(
    "end Leap.Statement\nnamespace Other\ndef Consistent : Prop := True\nend Other\nopen Other\n"
    "namespace Leap.Statement\n")},
       "differs from the reviewed blob")
reject("indented declaration", {SOUNDNESS: replaced("def SoundTranscript (tr : Transcript) : Prop :=\n",
                                                    "def SoundTranscript (tr : Transcript) : Prop :=\n"
                                                    "  theorem hidden : True := trivial\n")},
       "indented command theorem")
MANIFEST = "../audit/statement-files.tsv"
reject("two blob rows", {MANIFEST: lambda t: t + THEOREM + "\tblob\t" + "0" * 40 + "\n"},
       "exactly one blob row for each statement file")
reject("identical blob row twice", {MANIFEST: lambda t: t + next(
    line for line in t.splitlines() if line.startswith(THEOREM + "\tblob\t")) + "\n"},
       "exactly one blob row for each statement file")
reject("line endings", {THEOREM: lambda t: t.replace("\n", "\r\n")}, "differs from the reviewed blob")
reject("caller premise weakened", {HOST: replaced("CallerBorrowing D log ∧ CallReturnPairing log", "CallReturnPairing log")},
       "differs from the reviewed blob")
print("all planted changes rejected")
