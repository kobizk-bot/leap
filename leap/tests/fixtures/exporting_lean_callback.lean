module
public meta import Lean.Elab.Command
public section

open Lean Elab Command Term Meta

def hidden : Nat := 5

/-! A command written in Lean elaborates a term with exporting on, outside any declaration's header, and native term
elaboration serves the call: there a definition whose body is not exposed does not unfold, as in stock, and the term is
`2`. -/

elab "def_exporting " id:ident " := " t:term : command => liftTermElabM do
  let v ← withExporting do
    let v ← elabTerm t (some (mkConst ``Nat))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  addDecl <| .defnDecl (mkDefinitionValEx id.getId [] (mkConst ``Nat) v .abbrev .safe [id.getId])

def_exporting leanCommandProbe := by first | (have : hidden = 5 := rfl; exact 1) | exact 2
