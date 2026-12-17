module

public meta import Lean.AddDecl
public section

open Lean Meta Elab

/-! `Nat.decLt` with its arguments swapped, at `∀ a b : Nat, Decidable (a < b)` and at
`DecidableRel fun a b => a < b`: a synchronous `addDecl` (`Elab.async := false`) throws the kernel's refusal at the
call, as stock does; in order, it is accepted. -/

meta def kprobe (n : Name) (ty val : Expr) : MetaM String := do
  let decl := Declaration.defnDecl (mkDefinitionValEx n [] ty val .opaque .safe [n])
  withOptions (Elab.async.set · false) do
    try
      addDecl decl
      return "accepted"
    catch _ =>
      return "rejected"

meta def kprobes : MetaM (List String) := do
  let nat := mkConst ``Nat
  let lt (a b : Expr) := mkApp4 (mkConst ``LT.lt [Level.zero]) nat (mkConst ``instLTNat) a b
  let dec (p : Expr) := mkApp (mkConst ``Decidable) p
  -- `fun a b => Nat.decLt b a`, a `Decidable (b < a)` for each `a b`
  let val ← withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b =>
    mkLambdaFVars #[a, b] (mkApp2 (mkConst ``Nat.decLt) b a)
  let good ← withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b =>
    mkLambdaFVars #[a, b] (mkApp2 (mkConst ``Nat.decLt) a b)
  -- `∀ a b : Nat, Decidable (a < b)`
  let piTy ← withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => mkForallFVars #[a, b] (dec (lt a b))
  -- `DecidableRel fun a b : Nat => a < b`
  let rel ← withLocalDeclD `a nat fun a => withLocalDeclD `b nat fun b => mkLambdaFVars #[a, b] (lt a b)
  let relTy := mkApp3 (mkConst ``DecidableRel [Level.one, Level.one]) nat nat rel
  return [← kprobe `kpPiBad piTy val, ← kprobe `kpRelBad relTy val, ← kprobe `kpPiGood piTy good,
    ← kprobe `kpRelGood relTy good]

/-- info: ["rejected", "rejected", "accepted", "accepted"] -/
#guard_msgs in
run_meta do logInfo m!"{repr (← kprobes)}"
