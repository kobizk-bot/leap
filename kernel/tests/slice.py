#!/usr/bin/env python3
"""Make a slice export that checks one theorem's proof: every other theorem of the export becomes an
axiom of the same type, except the theorem's `_proof_1_1` auxiliary lemma, which holds the proof of a
theorem proved by `decide` or `omega`.

Usage: slice.py THEOREM < EXPORT > SLICE

Example slices can be made from closure exports of leapexport (leap's bench/term-elab/export,
`leapexport MODULE -- THEOREM` under the project's LEAN_PATH): CompPoly fd569e6's
`KoalaBear.sextic_trace_chain` (module CompPoly.Fields.KoalaBear.Ext6.SexticIrreducible) and
`Montgomery.Native64x4.subLimbs_borrow_eq_one_iff` (CompPoly.Fields.Montgomery.Native64x4Inv).
CompStark f8c85cc0's `CompStark.Iop.wideBatch5Statement_secureRo` (CompStark.Calculator.Security)
gives a 118 MB slice, too large for the repository.
"""
import json
import sys


def records(lines):
    """The export's records, with the full name of each declaration record."""
    names = {0: ""}
    for line in lines:
        if line.startswith('{"in"'):
            row = json.loads(line)
            rec = row.get("str") or row.get("num")
            part = rec["str"] if "str" in rec else str(rec["i"])
            names[row["in"]] = names[rec["pre"]] + "." + part if rec["pre"] else part
            yield line, None
        elif line.startswith('{"thm"'):
            yield line, names[json.loads(line)["thm"]["name"]]
        else:
            yield line, None


def main():
    target = sys.argv[1]
    for line, name in records(sys.stdin):
        if name and name != target and not name.endswith(f".{target}._proof_1_1"):
            thm = json.loads(line)["thm"]
            axiom = {"isUnsafe": False, "levelParams": thm["levelParams"], "name": thm["name"], "type": thm["type"]}
            line = json.dumps({"axiom": axiom}, separators=(",", ":")) + "\n"
        sys.stdout.write(line)


if __name__ == "__main__":
    main()
