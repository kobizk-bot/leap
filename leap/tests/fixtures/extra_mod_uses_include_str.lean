module

public meta import Lean.Elab.Command

open Lean Elab Command in
run_cmd elabCommand (← `(def $(mkIdent `sourceAnchor) : Nat := 0))

public meta def includedSource : String := include_str "." / "." / "CompPoly.lean"
