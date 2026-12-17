module

public import Mathlib.Tactic.Positivity.Core

open Lean Meta Qq Mathlib.Meta.Positivity

/-! A `match` in a `do` block over two results whose universe metavariables `elimMVarDeps` abstracted over the
`do` block's binders and over Qq's `~q` match code on Lean's side: the second pattern's universe meets the
discriminant's, applied to the first pattern where the discriminant has the first discriminant, which
`isDefEqMVarSelf` solves by constant approximation because the metavariable's `numScopeArgs` counts every
abstraction (`Mathlib.Analysis.SpecialFunctions.Pow.NNReal`'s `evalENNRealRpow`). -/

meta def evalPowProbe : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℕ), ~q($a ^ ($b : ℕ)) =>
    assertInstancesCommute
    let ra ← core q(inferInstance) (some q(inferInstance)) a
    let rb ← catchNone <| core q(inferInstance) (some q(inferInstance)) b
    match ra, rb with
    | .positive pa, .positive pb => pure (.positive q(Nat.pow_pos (n := $b) $pa))
    | .positive pa, .nonnegative _ => pure (.positive q(Nat.pow_pos (n := $b) $pa))
    | _, _ => pure .none
  | _, _, _ => throwError "not a power"
