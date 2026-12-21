module

public meta import Lean.Elab.Tactic.BuiltinTactic
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Elab.Command

open Lean Elab Term Meta Command

-- The proof's original syntax must not itself register the dependency on the main branch.
macro "hiddenOmega" : tactic => `(tactic| omega)

public theorem proofOmega (n : Nat) (h : n < 1) : n = 0 := by hiddenOmega

elab "discardOmega" : command => liftTermElabM do
  let _ ← withoutModifyingEnv' do
    let e ← Term.elabTerm (← `((by omega : (1 : Nat) < 2))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    discard <| instantiateMVars e

discardOmega

private def choose : Nat := by
  first
  | have : (1 : Nat) < 2 := by hiddenOmega
    fail
  | exact 0

example (n : Nat) (h : n < 1) : n = 0 := by hiddenOmega

private def forceOmega (n : Nat) (h : n < 1) : { k : Nat // k = 0 } := ⟨n, by omega⟩
