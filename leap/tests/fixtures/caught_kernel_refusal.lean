module
public meta import Lean.Meta.Check
public meta import Lean.AddDecl
public section

open Lean Meta Elab Command

/-! Lean code adds declarations the kernel refuses under `Elab.async := false` and catches the refusal: `addDecl`
throws at once, the environment keeps the refused name (Lean's preliminary constant), and the module builds. -/

meta def kernelProbe (decl : Declaration) : MetaM String :=
  withOptions (Elab.async.set · false) do
    try
      addDecl decl
      return "accepted"
    catch _ =>
      unless (← getEnv).contains decl.getNames[0]! do throwError "{decl.getNames} left the environment"
      return "rejected"

/-- `fun p q (h : Decidable p) => h` at `∀ p q, Decidable p → Decidable q`. -/
meta def decidableSwap : Declaration :=
  let prop := mkSort Level.zero
  let ty := mkForall `p .default prop <| mkForall `q .default prop <|
    mkForall `h .default (mkApp (mkConst ``Decidable) (.bvar 1)) (mkApp (mkConst ``Decidable) (.bvar 1))
  let val := mkLambda `p .default prop <| mkLambda `q .default prop <|
    mkLambda `h .default (mkApp (mkConst ``Decidable) (.bvar 1)) (.bvar 0)
  .defnDecl (mkDefinitionValEx `kernelProbeBad [] ty val .opaque .safe [`kernelProbeBad])

/-- `fun {α} [LT α] [d : ∀ x y, Decidable (x < y)] (a b : α) => @ite α (b < a) (d a b) a b`: an `if` whose instance
decides the flipped proposition, as a translation to the order dual without casts makes it. -/
meta def flippedIte (name : Name) (theorem? : Bool) (flipped := true) : MetaM Declaration := do
  let u := mkLevelParam `u
  withLocalDeclD `α (mkSort (mkLevelSucc u)) fun α => do
  withLocalDecl `inst .instImplicit (mkApp (mkConst ``LT [u]) α) fun inst => do
  let lt (x y : Expr) := mkApp4 (mkConst ``LT.lt [u]) α inst x y
  let dty ← withLocalDeclD `x α fun x => withLocalDeclD `y α fun y => mkForallFVars #[x, y] (mkApp (mkConst ``Decidable) (lt x y))
  withLocalDecl `d .instImplicit dty fun d => do
  withLocalDeclD `a α fun a => do
  withLocalDeclD `b α fun b => do
  let e := mkApp5 (mkConst ``ite [mkLevelSucc u]) α (lt b a) (if flipped then mkApp2 d a b else mkApp2 d b a) a b
  let xs := #[α, inst, d, a, b]
  if theorem? then
    let ty ← mkForallFVars xs (mkApp3 (mkConst ``Eq [mkLevelSucc u]) α e e)
    let value ← mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [mkLevelSucc u]) α e)
    return .thmDecl { name, levelParams := [`u], type := ty, value }
  else
    let ty ← mkForallFVars xs α
    let value ← mkLambdaFVars xs e
    return .defnDecl { name, levelParams := [`u], type := ty, value, hints := .opaque, safety := .safe }

/-- info: ["rejected", "rejected", "rejected"] -/
#guard_msgs in
run_meta do
  let swap ← kernelProbe decidableSwap
  let dfn ← kernelProbe (← flippedIte `flippedIteDef false)
  let thm ← kernelProbe (← flippedIte `flippedIteThm true)
  logInfo m!"{repr [swap, dfn, thm]}"

/-- A theorem whose type the kernel refuses, then the corrected theorem of the same name in the environment from
before, as `to_dual` retries a translation with casts: the corrected one is the module's. -/
meta def flippedRetry (name : Name) : MetaM Unit := withOptions (Elab.async.set · false) do
  let env ← getEnv
  unless (← kernelProbe (← flippedIte name true)) == "rejected" do throwError "{name} was accepted"
  setEnv env
  addDecl (← flippedIte name true (flipped := false))

run_meta flippedRetry `flippedRetried
