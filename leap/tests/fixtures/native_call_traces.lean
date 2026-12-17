import Lean
open Lean Meta

/-! A native operation Lean code calls traces in Lean code's trace options, its trace nodes before Lean code's
next own: `mkAppM`'s unification traces between the two `Meta.debug` messages. -/

def fixtureF (x : Type) := x

#eval show MetaM Unit from do
  withOptions (fun o => (o.setBool `trace.Meta.isDefEq true).setBool `trace.Meta.debug true) do
    let m ← mkFreshExprMVar (mkSort Level.one)
    trace[Meta.debug] "before"
    let _ ← mkAppM ``fixtureF #[m]
    trace[Meta.debug] "after"
