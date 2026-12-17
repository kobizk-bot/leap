import Lean
open Lean

class Witness (n : Nat) : Prop where
  valid : n = n

def HiddenWitness (n : Nat) := Witness n
abbrev VisibleWitness (n : Nat) := Witness n
abbrev Domain := ∀ n : Nat, Witness n
axiom nested : Domain → HiddenWitness 0
axiom hidden : ∀ n : Nat, HiddenWitness n
axiom visible : ∀ n : Nat, VisibleWitness n

run_cmd Elab.Command.liftTermElabM do
  for (decl, expected, drawn) in [(``hidden, none, 1), (``visible, some ``Witness, 1), (``nested, none, 2)] do
    let ty := (← getConstInfo decl).type
    let before ← getNGen
    let cls ← Meta.isClass? ty
    let after ← getNGen
    unless cls == expected && after.idx == before.idx + drawn do
      throwError "bad telescope for {decl}: {cls}, {after.idx - before.idx} fresh names"

run_cmd Elab.Command.liftTermElabM do
  let nat := mkConst ``Nat
  Meta.withLetDecl `x nat (mkRawNatLit 17) fun x =>
    Meta.withLetDecl `y nat x fun y =>
      Meta.withLocalDeclD `unrelated nat fun unused => do
        let r ← Meta.withReducible <| Meta.whnf y
        unless r.rawNatLit? == some 17 do throwError "dependent let failed: {r}"
        unless (← Meta.inferType unused).isConstOf ``Nat do throwError "lost unrelated declaration"
