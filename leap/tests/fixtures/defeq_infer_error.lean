module

public meta import Lean.Meta.AppBuilder
public section

open Lean Meta

@[instance_reducible] def defeqCastProbe {β : Type} [LT β] (inst : DecidableLT β) : DecidableLT β := fun a b => inst a b

/-- `isDefEq` fails with the error `inferType` raises in its proof irrelevance check, here a function type hidden
behind `DecidableLT`, which the predicate does not unfold. -/
meta def defeqInferErrorProbe : MetaM String := do
  let ty ← mkAppOptM ``DecidableLT #[mkConst ``Nat, none]
  withLocalDeclD `inst ty fun inst => do
    let a := mkNatLit 1
    let b := mkNatLit 2
    let lhs := mkApp2 inst a b
    let rhs := mkApp2 (← mkAppOptM ``defeqCastProbe #[none, none, inst]) a b
    withCanUnfoldPred (fun _ i => return i.name != ``DecidableLT) <| withTransparency .all do
      try return s!"{← isDefEq lhs rhs}" catch e => return s!"error: {← e.toMessageData.toString}"

/--
info: error: function expected
  inst 1
-/
#guard_msgs in
run_meta do logInfo m!"{← defeqInferErrorProbe}"
