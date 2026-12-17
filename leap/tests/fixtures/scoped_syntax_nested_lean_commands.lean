import Lean.Elab.Command

/-! A scoped syntax a Lean elaborator declares through another Lean elaborator's `elabCommand`, under a namespace
`modifyScope` sets (Mathlib's `scoped[NS] notation3`): its parser entry is in force once, as stock's is, in the
namespace and wherever it is opened. -/

open Lean Elab Command

def withWeakNamespace {α} (ns : Name) (m : CommandElabM α) : CommandElabM α := do
  let old ← getCurrNamespace
  modify fun s => { s with env := s.env.registerNamespace ns }
  modifyScope ({ · with currNamespace := ns })
  try m finally modifyScope ({ · with currNamespace := old })

elab "with_weak_namespace " ns:ident cmd:command : command => withWeakNamespace ns.getId (elabCommand cmd)

elab "declare_double_notation" : command => do elabCommand (← `(scoped syntax "⨁⨁" term:max : term))

def double (n : Nat) : Nat := n + n

with_weak_namespace Doubled declare_double_notation

namespace Doubled
macro_rules | `(⨁⨁ $n) => `(double $n)
#check ⨁⨁ 2
end Doubled

open Doubled in
#check ⨁⨁ 3
