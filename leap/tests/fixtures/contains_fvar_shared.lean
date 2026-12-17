module
public import Mathlib.Topology.Constructions
@[expose] public section

/-! `Expr.containsFVar` on a term sharing its subterms, called directly and as `fun_prop`'s compiled code calls it. -/

open Lean Meta in
/-- info: (true, false, true) -/
#guard_msgs in
#eval show MetaM (Bool × Bool × Bool) from do
  withLocalDeclD `x (mkConst ``Nat) fun x => withLocalDeclD `y (mkConst ``Nat) fun y => do
    let mut e := mkApp2 (mkConst ``Nat.add) x x
    for _ in [0:12] do
      e := mkApp2 (mkConst ``Nat.add) e e
    let f := mkLambda `z .default (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) (.bvar 0) e)
    return (e.containsFVar x.fvarId!, e.containsFVar y.fvarId!, f.containsFVar x.fvarId!)

example {X : Type} [TopologicalSpace X] (f : X → X) (hf : Continuous f) :
    Continuous fun x => (f x, f (f x)) := by
  fun_prop
