module
public meta import Lean.Elab.Term
public import Lean.EnvExtension
public section

open Lean Elab Term

public meta initialize termScopeExt : SimplePersistentEnvExtension Bool Bool ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun _ active => active
    addImportedFn := fun _ => false
  }

syntax (name := withTermScope) "withTermScope!" term : term
syntax (name := readTermScope) "readTermScope!" : term

@[term_elab withTermScope] meta def elabWithTermScope : TermElab := fun stx expectedType? => do
  match stx with
  | `(withTermScope! $body) =>
    modifyEnv fun env => termScopeExt.addEntry env true
    let value ← elabTerm body expectedType?
    modifyEnv fun env => termScopeExt.addEntry env false
    return value
  | _ => throwUnsupportedSyntax

@[term_elab readTermScope] meta def elabReadTermScope : TermElab := fun _ _ => do
  unless termScopeExt.getState (← getEnv) do
    throwError "term elaboration lost the caller's extension state"
  return mkNatLit 1
