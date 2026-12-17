module
public meta import Lean.AddDecl
public section

open Lean Meta

/-! A synchronous `addDecl` of a decidability instance whose arguments are swapped: its value has type
`Decidable (y < x)` where `Decidable (x < y)` is declared. The kernel refuses each swapped definition, as stock
does, and accepts each one with the arguments in order. -/

set_option Elab.async false

meta def refused (name : Name) (ty : Expr) (value : Array Expr → Expr) : MetaM Bool := do
  let value ← forallTelescope ty fun xs _ => mkLambdaFVars xs (value xs)
  try
    addDecl (.defnDecl { name, levelParams := [], type := ty, value, hints := .abbrev, safety := .safe })
    return false
  catch _ => return true

meta def lt (α inst x y : Expr) : Expr := mkApp4 (mkConst ``LT.lt [levelZero]) α inst x y

/-- `∀ a b : Nat, Decidable (a < b)`. -/
meta def natTy : Expr :=
  let nat := mkConst ``Nat
  mkForall `a .default nat <| mkForall `b .default nat <|
    mkApp (mkConst ``Decidable) (lt nat (mkConst ``instLTNat) (mkBVar 1) (mkBVar 0))

/-- `∀ (β : Type) (i : LT β) (d : ∀ a b : β, Decidable (r a b)) (x y : β), Decidable (x < y)`, with `r a b` the
relation `fun u v => u < v` applied (Mathlib's `DecidableLT`) or `a < b` itself. -/
meta def genericTy (lambda : Bool) : Expr :=
  let rel := if lambda then
      mkApp2 (mkLambda `u .default (mkBVar 3) (mkLambda `v .default (mkBVar 4) (lt (mkBVar 5) (mkBVar 4) (mkBVar 1) (mkBVar 0))))
        (mkBVar 1) (mkBVar 0)
    else lt (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0)
  mkForall `β .default (mkSort levelOne) <|
  mkForall `i .default (mkApp (mkConst ``LT [levelZero]) (mkBVar 0)) <|
  mkForall `d .default (mkForall `a .default (mkBVar 1) <| mkForall `b .default (mkBVar 2) <| mkApp (mkConst ``Decidable) rel) <|
  mkForall `x .default (mkBVar 2) <| mkForall `y .default (mkBVar 3) <|
    mkApp (mkConst ``Decidable) (lt (mkBVar 4) (mkBVar 3) (mkBVar 1) (mkBVar 0))

run_meta do
  let cases : List (Name × Expr × (Array Expr → Expr) × (Array Expr → Expr)) := [
    (`natDecLt, natTy, fun xs => mkApp2 (mkConst ``Nat.decLt) xs[1]! xs[0]!, fun xs => mkApp2 (mkConst ``Nat.decLt) xs[0]! xs[1]!),
    (`genericDecLt, genericTy false, fun xs => mkApp2 xs[2]! xs[4]! xs[3]!, fun xs => mkApp2 xs[2]! xs[3]! xs[4]!),
    (`relationDecLt, genericTy true, fun xs => mkApp2 xs[2]! xs[4]! xs[3]!, fun xs => mkApp2 xs[2]! xs[3]! xs[4]!)]
  for (name, ty, swapped, same) in cases do
    unless ← refused (name ++ `swapped) ty swapped do throwError "{name}: the swapped instance was accepted"
    if ← refused (name ++ `same) ty same then throwError "{name}: the instance in order was refused"
