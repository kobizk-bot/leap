import Layered.Stateful.EvalPollSimMutualBase
import Lean

/-!
# `L014_0` Mutual False-Poll Simulation Specification & Metaprogram (`EvalPollSimL014`)

Defines the concrete `L014Spec` for `Body.mutual_spec` over `L014_0` (handling
the `conv_lambdas` and `conv_pis` closure writebacks via their `back2`-preserving relation) and
provides `derive_l014_step` to prove each member's `MBodySpec` obligation automatically.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host.Twin.Body.Kernel.nbe
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Ext
open Layered.Stateful.EvalPollSim.Pure Layered.Stateful.EvalPollSim.WF
open Layered.Stateful.EvalPollSim.Mutual

namespace Layered.Stateful.EvalPollSim.L014

abbrev In := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
abbrev Out := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
noncomputable abbrev members := Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members

/-! ### 1. Programmatic `L014Source`, `L014InTok`, `L014InTEUC`, `L014OutPost` on the member index -/

open Lean Meta Elab Command Tactic

/-- The key of a Twin owner, relative to the evaluator namespace. -/
meta def l014MemberKey (owner : Name) : Name :=
  owner.replacePrefix `Leap.Host.Twin.Body.Kernel.nbe .anonymous

private meta def l014MemberOwners : MetaM (Array Name) := do
  let some value := (← getConstInfo ``Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members).value?
    | throwError "missing evaluator members"
  let members ← Layered.Stateful.KeyDispatch.keyMemberNames value
  return members.map Name.getPrefix

/-- The evaluator members' index type, `Fin` of the number of members. -/
meta def l014MemberIndex : MetaM Expr := do
  return mkApp (mkConst ``Fin) (mkNatLit (← l014MemberOwners).size)

/-- Resolve an evaluator key written relative to the Twin `Kernel.nbe` namespace. -/
meta def l014MemberOwner (key : Ident) : MetaM Name := do
  let owner := `Leap.Host.Twin.Body.Kernel.nbe ++ key.getId
  let info ← getConstInfo (owner ++ `index)
  unless info.type == (← l014MemberIndex) do
    throwErrorAt key "expected an evaluator member"
  return owner

/-- Unpack right-nested tuple `x` into `k` components matching a `k`-argument function. -/
meta def unpackTuple (x : Expr) (k : Nat) : MetaM (Array Expr) := do
  if k == 0 then return #[]
  let rec go (remaining : Nat) (type value : Expr) (fields : Array Expr) : MetaM (Array Expr) := do
    match remaining with
    | 0 => return fields.push value
    | remaining + 1 =>
      let type ← if type.isAppOfArity ``Prod 2 then pure type else whnf type
      unless type.isAppOfArity ``Prod 2 do throwError "expected a nested product, got {type}"
      let args := type.getAppArgs
      let levels := type.getAppFn.constLevels!
      let first := mkApp3 (mkConst ``Prod.fst levels) args[0]! args[1]! value
      let rest := mkApp3 (mkConst ``Prod.snd levels) args[0]! args[1]! value
      go remaining args[1]! rest (fields.push first)
  go (k - 1) (← inferType x) x #[]

private def finOneCase.{u} {motive : Fin 1 → Sort u} (entry : motive 0) (i : Fin 1) : motive i :=
  Fin.cases entry (fun impossible => Fin.elim0 impossible) i

/-- Build a balanced dependent dispatch table for the L014 member family. -/
meta def buildMemberTable (motive : Expr) (mkEntry : Name → MetaM Expr) : MetaM Expr := do
  let owners ← l014MemberOwners
  let fin (n : Nat) := mkApp (mkConst ``Fin) (mkNatLit n)
  let u ← withLocalDeclD `i (fin owners.size) fun i => getLevel ((mkApp motive i).headBeta)
  let rec go (size start : Nat) (motive : Expr) : MetaM Expr := do
    match size with
    | 0 =>
      let target := (mkApp motive (.bvar 0)).headBeta
      let empty := mkApp2 (mkConst ``Fin.elim0 (u :: [])) target (.bvar 0)
      return mkLambda `i .default (fin 0) empty
    | 1 =>
      let entry ← mkEntry owners[start]!
      let singleton := mkApp3 (mkConst ``finOneCase (u :: [])) motive entry (.bvar 0)
      return mkLambda `i .default (fin 1) singleton
    | count + 2 =>
      let leftSize := (count + 2) / 2
      let rightSize := count + 2 - leftSize
      let leftArg := mkApp3 (mkConst ``Fin.castAdd) (mkNatLit leftSize) (mkNatLit rightSize) (.bvar 0)
      let rightArg := mkApp3 (mkConst ``Fin.natAdd) (mkNatLit rightSize) (mkNatLit leftSize) (.bvar 0)
      let leftMotive := mkLambda `i .default (fin leftSize) ((mkApp motive leftArg).headBeta)
      let rightMotive := mkLambda `i .default (fin rightSize) ((mkApp motive rightArg).headBeta)
      let left ← go leftSize start leftMotive
      let right ← go rightSize (start + leftSize) rightMotive
      let atIndex := mkAppN (mkConst ``Fin.addCases (u :: []))
        #[mkNatLit leftSize, mkNatLit rightSize, motive, left, right, .bvar 0]
      return mkLambda `i .default (fin (count + 2)) atIndex
  termination_by size
  decreasing_by all_goals omega
  go owners.size 0 motive

/-- Select a concrete entry in an L014 dispatch table without unfolding its payload. -/
meta def reduceMemberTable (e : Expr) : MetaM Expr := do
  let some unfolded ← unfoldDefinition? e | return e
  let unfolded := unfolded.cleanupAnnotations.headBeta
  let indexPos := if unfolded.isAppOf ``Fin.addCases then 5 else 4
  unless unfolded.isAppOf ``Fin.addCases || unfolded.isAppOf ``Fin.cases do return unfolded
  let args := unfolded.getAppArgs
  if args.size ≤ indexPos then return unfolded
  let extra := args[indexPos + 1:].toArray
  let index ← whnf (mkProj ``Fin 0 args[indexPos]!)
  let some n := index.rawNatLit? <|> index.nat? | return unfolded
  let rec entryAt (fuel n : Nat) (table : Expr) : Option Expr := do
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let table := table.consumeMData
      let body := if table.isLambda then table.bindingBody! else table
      let fields := body.getAppArgs
      if body.isAppOf ``Fin.addCases then
        let leftSize ← fields[0]!.rawNatLit? <|> fields[0]!.nat?
        if n < leftSize then entryAt fuel n fields[3]!
        else entryAt fuel (n - leftSize) fields[4]!
      else if body.isAppOf ``finOneCase then
        return fields[1]!
      else if body.isAppOf ``Fin.cases then
        if n == 0 then return fields[2]!
        else entryAt fuel (n - 1) fields[3]!
      else none
  let some entry := entryAt (← l014MemberOwners).size n unfolded | return unfolded
  return (mkAppN entry extra).headBeta

run_cmd liftTermElabM do
  let memberIndex ← l014MemberIndex
  let inC := mkConst ``In
  let outC := mkConst ``Out

  -- 1. `L014Source : (i : _) → In i → Result (Out i)`
  let srcMotive ← withLocalDeclD `i memberIndex fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkApp inC i) (← mkAppM ``Result #[mkApp outC i]))
  let srcVal ← buildMemberTable srcMotive fun owner => do
    let srcName := owner.replacePrefix `Leap.Host.Twin.Body .anonymous
    let srcConst := mkConst srcName
    let arity ← forallTelescope (← inferType srcConst) fun xs _ => pure xs.size
    let inTy ← whnf (mkApp inC (mkConst (owner ++ `index)))
    withLocalDeclD `x inTy fun x => do
      let args ← unpackTuple x arity
      let body := mkAppN srcConst args
      mkLambdaFVars #[x] body
  let srcTy ← withLocalDeclD `i memberIndex fun i => do
    mkForallFVars #[i] (← mkArrow (mkApp inC i) (← mkAppM ``Result #[mkApp outC i]))
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.L014.L014Source
    levelParams := []
    type := srcTy
    value := srcVal
    hints := .regular 0
    safety := .safe
  })

run_cmd liftTermElabM do
  let memberIndex ← l014MemberIndex
  let inC := mkConst ``In
  let outC := mkConst ``Out
  -- 2. `L014SourceTok : (i : _) → limits.CancelToken → In i → Result (Out i)`
  -- Applies `HasWithToken.setTok` directly per token-bearing argument (avoiding nested tuple `setTok` blowup on 50-tuples).
  let srcTokMotive ← withLocalDeclD `i memberIndex fun i => do
    mkLambdaFVars #[i] (← mkArrow (mkConst ``limits.CancelToken) (← mkArrow (mkApp inC i) (← mkAppM ``Result #[mkApp outC i])))
  let srcTokVal ← buildMemberTable srcTokMotive fun owner => do
    let srcName := owner.replacePrefix `Leap.Host.Twin.Body .anonymous
    let srcConst := mkConst srcName
    let arity ← forallTelescope (← inferType srcConst) fun xs _ => pure xs.size
    let inTy ← whnf (mkApp inC (mkConst (owner ++ `index)))
    withLocalDeclD `tok₀ (mkConst ``limits.CancelToken) fun tok₀ =>
    withLocalDeclD `x inTy fun x => do
      let rawArgs ← unpackTuple x arity
      let tokArgs ← rawArgs.mapM fun xi => do
        if mentionsTokenTy (← inferType xi) then
          mkAppM ``HasWithToken.setTok #[tok₀, xi]
        else
          pure xi
      mkLambdaFVars #[tok₀, x] (mkAppN srcConst tokArgs)
  let srcTokTy ← withLocalDeclD `i memberIndex fun i => do
    mkForallFVars #[i] (← mkArrow (mkConst ``limits.CancelToken) (← mkArrow (mkApp inC i) (← mkAppM ``Result #[mkApp outC i])))
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.L014.L014SourceTok
    levelParams := []
    type := srcTokTy
    value := srcTokVal
    hints := .regular 0
    safety := .safe
  })

run_cmd liftTermElabM do
  let memberIndex ← l014MemberIndex
  let inC := mkConst ``In
  -- 3. `L014InTEUC : term.Terms → env.Environment → synthetic.Context → (i : _) → In i → Prop`
  let teucTy ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `i memberIndex fun i => do
      mkForallFVars #[t₀, env₀, ctx₀, i] (← mkArrow (mkApp inC i) (mkSort Level.zero))
  let teucVal ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ => do
      let m ← withLocalDeclD `i memberIndex fun i => do
        mkLambdaFVars #[i] (← mkArrow (mkApp inC i) (mkSort Level.zero))
      let tbl ← buildMemberTable m fun owner => do
        let inTy ← whnf (mkApp inC (mkConst (owner ++ `index)))
        withLocalDeclD `x inTy fun x => do
          let res ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, x]
          mkLambdaFVars #[x] res
      mkLambdaFVars #[t₀, env₀, ctx₀] tbl
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.L014.L014InTEUC
    levelParams := []
    type := teucTy
    value := teucVal
    hints := .regular 0
    safety := .safe
  })

run_cmd liftTermElabM do
  let memberIndex ← l014MemberIndex
  let inC := mkConst ``In
  let outC := mkConst ``Out
  -- 4. `L014OutPost : term.Terms → env.Environment → synthetic.Context → limits.CancelToken → (i : _) → In i → Out i → Prop`
  let l014SrcTokC := mkConst `Layered.Stateful.EvalPollSim.L014.L014SourceTok
  let postTy ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `tok₀ (mkConst ``limits.CancelToken) fun tok₀ =>
    withLocalDeclD `i memberIndex fun i => do
      mkForallFVars #[t₀, env₀, ctx₀, tok₀, i] (← mkArrow (mkApp inC i) (← mkArrow (mkApp outC i) (mkSort Level.zero)))
  let postVal ←
    withLocalDeclD `t₀ (mkConst ``term.Terms) fun t₀ =>
    withLocalDeclD `env₀ (mkConst ``env.Environment) fun env₀ =>
    withLocalDeclD `ctx₀ (mkConst ``synthetic.Context) fun ctx₀ =>
    withLocalDeclD `tok₀ (mkConst ``limits.CancelToken) fun tok₀ => do
      let m ← withLocalDeclD `i memberIndex fun i => do
        mkLambdaFVars #[i] (← mkArrow (mkApp inC i) (← mkArrow (mkApp outC i) (mkSort Level.zero)))
      let tbl ← buildMemberTable m fun owner => do
        let kFin := mkConst (owner ++ `index)
        let inTy ← whnf (mkApp inC kFin)
        let outTy ← whnf (mkApp outC kFin)
        withLocalDeclD `x inTy fun x =>
        withLocalDeclD `w outTy fun w => do
          let lhs := mkApp3 l014SrcTokC kFin tok₀ x
          if owner == ``Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut ||
              owner == ``Engine.conv_pis.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then
            -- Special `back2`-preserving existential postcondition for `conv_{lambdas,pis}.call_mut`
            let clTy := if owner == ``Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then mkConst ``nbe.Engine.conv_lambdas.closure
                        else mkConst ``nbe.Engine.conv_pis.closure
            let fnTy ← mkArrow clTy clTy
            let w1 ← mkAppM ``Prod.fst #[w]
            let w2 ← mkAppM ``Prod.snd #[w]
            let w21 ← mkAppM ``Prod.fst #[w2]
            let w22 ← mkAppM ``Prod.snd #[w2]
            let w222 ← mkAppM ``Prod.snd #[w22]
            let w2222 ← mkAppM ``Prod.snd #[w222]
            let w21Tok ← mkAppM ``HasWithToken.setTok #[tok₀, w21]
            let eqPart ← withLocalDeclD `b fnTy fun b =>
              withLocalDeclD `b1 fnTy fun b1 => do
                let p4 ← mkAppM ``Prod.mk #[b1, w2222]
                let p3 ← mkAppM ``Prod.mk #[b, p4]
                let p2 ← mkAppM ``Prod.mk #[w21Tok, p3]
                let p1 ← mkAppM ``Prod.mk #[w1, p2]
                let eq ← mkEq lhs (← mkAppM ``Result.ok #[p1])
                let ex1 ← mkAppM ``Exists #[← mkLambdaFVars #[b1] eq]
                mkAppM ``Exists #[← mkLambdaFVars #[b] ex1]
            let wfPart ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, mkApp w2222 w21]
            let backTokEq ← mkEq (mkApp w2222 w21Tok) (← mkAppM ``HasWithToken.setTok #[tok₀, mkApp w2222 w21])
            let wfAndBack ← mkAppM ``And #[wfPart, backTokEq]
            let res ← mkAppM ``And #[eqPart, wfAndBack]
            mkLambdaFVars #[x, w] res
          else if owner == ``Engine.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut then
            -- The `conv_structure_eta` closure's single writeback copies only engine-free fields of its
            -- input, so the token run returns it unchanged.
            let w1 ← mkAppM ``Prod.fst #[w]
            let w2 ← mkAppM ``Prod.snd #[w]
            let w21 ← mkAppM ``Prod.fst #[w2]
            let w22 ← mkAppM ``Prod.snd #[w2]
            let w21Tok ← mkAppM ``HasWithToken.setTok #[tok₀, w21]
            let eqPart ← mkEq lhs (← mkAppM ``Result.ok #[← mkAppM ``Prod.mk #[w1, ← mkAppM ``Prod.mk #[w21Tok, w22]]])
            let wfPart ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, mkApp w22 w21]
            let backTokEq ← mkEq (mkApp w22 w21Tok) (← mkAppM ``HasWithToken.setTok #[tok₀, mkApp w22 w21])
            let res ← mkAppM ``And #[eqPart, ← mkAppM ``And #[wfPart, backTokEq]]
            mkLambdaFVars #[x, w] res
          else
            let wTok ← mkAppM ``HasWithToken.setTok #[tok₀, w]
            let eqPart ← mkEq lhs (← mkAppM ``Result.ok #[wTok])
            let wfPart ← mkAppM ``TEUCFrame.holds #[t₀, env₀, ctx₀, w]
            let res ← mkAppM ``And #[eqPart, wfPart]
            mkLambdaFVars #[x, w] res
      mkLambdaFVars #[t₀, env₀, ctx₀, tok₀] tbl
  addDecl (.defnDecl {
    «name» := `Layered.Stateful.EvalPollSim.L014.L014OutPost
    levelParams := []
    type := postTy
    value := postVal
    hints := .regular 0
    safety := .safe
  })

/-- Assemble the member-indexed step declarations as a `Body.mutual_spec` premise. -/
elab "l014_step_family " family:ident " [" fields:ident,* "]" : tactic => withMainContext do
  let fixed ← fields.getElems.mapM fun field => mkFVar <$> getFVarId field
  let target ← instantiateMVars (← getMainTarget)
  let table ← Layered.Stateful.KeyDispatch.evaluatorFamily target fun owner => do
    let step ← mkConstWithFreshMVarLevels (family.getId ++ l014MemberKey owner)
    return mkAppN step fixed
  closeMainGoal `l014_step_family table

/-- The combined `Body.mutual_spec` specification for all members of `L014_0`. -/
def L014Spec (own : Option InputId) (t₀ : term.Terms) (env₀ : env.Environment)
    (ctx₀ : synthetic.Context) (tok₀ : limits.CancelToken)
    (i : _) (x : In i) (q : Cursor pureSignature) (w : Out i) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
  (AllReplies (LegalReply pureClosures own) q →
    (∀ used, q = used ++ rest → AllFalsePolls used) →
    L014InTEUC t₀ env₀ ctx₀ i x →
    L014OutPost t₀ env₀ ctx₀ tok₀ i x w)

/-! ### 2. `MBody` lockstep simulation combinators -/

section MBodyComb

variable {I : Type} {InF OutF : I → Type}
  {cc : ∀ i, InF i → Core pureSignature (OutF i)}
  {own : Option InputId} {t₀ : term.Terms} {env₀ : env.Environment} {ctx₀ : synthetic.Context}
  {tok₀ : limits.CancelToken}

theorem mbody_sim_bind {α β : Type} [HasWithToken α] [HasWithToken β] [TEUCFrame α] [TEUCFrame β]
    {b : MBody pureSignature I InF OutF α} {k : α → MBody pureSignature I InF OutF β}
    {m' : Result α} {k' : α → Result β}
    {q rest : Cursor pureSignature} {w : β}
    (hpre : ∀ i x q w mid, cc i x q = Result.ok (w, mid) → ∃ u, q = u ++ mid)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (b.bind k).evalWith cc (b.bind k).entry q = Result.ok (w, rest))
    (hb : ∀ a mid, b.evalWith cc b.entry q = Result.ok (a, mid) →
      (∀ u, q = u ++ mid → AllFalsePolls u) →
      m' = Result.ok (HasWithToken.setTok tok₀ a) ∧ TEUCFrame.holds t₀ env₀ ctx₀ a)
    (hk : ∀ a mid, b.evalWith cc b.entry q = Result.ok (a, mid) →
      AllReplies (LegalReply pureClosures own) mid →
      (∀ u, mid = u ++ rest → AllFalsePolls u) →
      TEUCFrame.holds t₀ env₀ ctx₀ a →
      (k a).evalWith cc (k a).entry mid = Result.ok (w, rest) →
      k' (HasWithToken.setTok tok₀ a) = Result.ok (HasWithToken.setTok tok₀ w) ∧
        TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.bind m' k' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨a, mid, hrun1, hrun2⟩ := MBody.evalWith_bind_ok run
  obtain ⟨u₁, hu₁⟩ := member_prefix hpre _ _ hrun1
  obtain ⟨u₂, hu₂⟩ := member_prefix hpre _ _ hrun2
  have hall : AllFalsePolls (u₁ ++ u₂) := hfalse (u₁ ++ u₂) (by rw [List.append_assoc, ← hu₂, ← hu₁])
  have hfb : ∀ u, q = u ++ mid → AllFalsePolls u := fun u hu => by
    have : u = u₁ := List.append_cancel_right (hu.symm.trans hu₁)
    subst this; exact allFalsePolls_append_left hall
  have hfk : ∀ u, mid = u ++ rest → AllFalsePolls u := fun u hu => by
    have : u = u₂ := List.append_cancel_right (hu.symm.trans hu₂)
    subst this; exact allFalsePolls_append_right hall
  have hleg_mid : AllReplies (LegalReply pureClosures own) mid :=
    allReplies_suffix (hu₁ ▸ hleg)
  obtain ⟨hm', hteuc_a⟩ := hb a mid hrun1 hfb
  obtain ⟨hk', hteuc_w⟩ := hk a mid hrun1 hleg_mid hfk hteuc_a hrun2
  exact ⟨by rw [hm', bind_ok]; exact hk', hteuc_w⟩

/-- A call returning a closure and its writeback, whose run with the token returns the same
writeback: the continuation receives the writeback's frame and its commutation with the token. -/
theorem mbody_sim_bind_writeback {R C β : Type} [HasWithToken C] [HasWithToken β] [TEUCFrame C]
    [TEUCFrame β]
    {b : MBody pureSignature I InF OutF (R × C × (C → C))}
    {k : R × C × (C → C) → MBody pureSignature I InF OutF β}
    {m' : Result (R × C × (C → C))} {k' : R × C × (C → C) → Result β}
    {q rest : Cursor pureSignature} {w : β}
    (hpre : ∀ i x q w mid, cc i x q = Result.ok (w, mid) → ∃ u, q = u ++ mid)
    (hleg : AllReplies (LegalReply pureClosures own) q)
    (hfalse : ∀ used, q = used ++ rest → AllFalsePolls used)
    (run : (b.bind k).evalWith cc (b.bind k).entry q = Result.ok (w, rest))
    (hb : ∀ a mid, b.evalWith cc b.entry q = Result.ok (a, mid) →
      (∀ u, q = u ++ mid → AllFalsePolls u) →
      m' = Result.ok (a.1, HasWithToken.setTok tok₀ a.2.1, a.2.2) ∧
        TEUCFrame.holds t₀ env₀ ctx₀ (a.2.2 a.2.1) ∧
        a.2.2 (HasWithToken.setTok tok₀ a.2.1) = HasWithToken.setTok tok₀ (a.2.2 a.2.1))
    (hk : ∀ a mid, b.evalWith cc b.entry q = Result.ok (a, mid) →
      AllReplies (LegalReply pureClosures own) mid →
      (∀ u, mid = u ++ rest → AllFalsePolls u) →
      TEUCFrame.holds t₀ env₀ ctx₀ (a.2.2 a.2.1) →
      a.2.2 (HasWithToken.setTok tok₀ a.2.1) = HasWithToken.setTok tok₀ (a.2.2 a.2.1) →
      (k a).evalWith cc (k a).entry mid = Result.ok (w, rest) →
      k' (a.1, HasWithToken.setTok tok₀ a.2.1, a.2.2) = Result.ok (HasWithToken.setTok tok₀ w) ∧
        TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.bind m' k' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨a, mid, hrun1, hrun2⟩ := MBody.evalWith_bind_ok run
  obtain ⟨u₁, hu₁⟩ := member_prefix hpre _ _ hrun1
  obtain ⟨u₂, hu₂⟩ := member_prefix hpre _ _ hrun2
  have hall : AllFalsePolls (u₁ ++ u₂) := hfalse (u₁ ++ u₂) (by rw [List.append_assoc, ← hu₂, ← hu₁])
  have hfb : ∀ u, q = u ++ mid → AllFalsePolls u := fun u hu => by
    have : u = u₁ := List.append_cancel_right (hu.symm.trans hu₁)
    subst this; exact allFalsePolls_append_left hall
  have hfk : ∀ u, mid = u ++ rest → AllFalsePolls u := fun u hu => by
    have : u = u₂ := List.append_cancel_right (hu.symm.trans hu₂)
    subst this; exact allFalsePolls_append_right hall
  have hleg_mid : AllReplies (LegalReply pureClosures own) mid :=
    allReplies_suffix (hu₁ ▸ hleg)
  obtain ⟨hm', hteuc_back, hback⟩ := hb a mid hrun1 hfb
  obtain ⟨hk', hteuc_w⟩ := hk a mid hrun1 hleg_mid hfk hteuc_back hback hrun2
  exact ⟨by rw [hm', bind_ok]; exact hk', hteuc_w⟩

theorem mbody_sim_bind_lift_same {α β : Type} [HasWithToken β] [TEUCFrame β]
    {m : Result α} {k : α → MBody pureSignature I InF OutF β}
    {k' : α → Result β} {q rest : Cursor pureSignature} {w : β}
    (run : ((MBody.lift m).bind k).evalWith cc ((MBody.lift m).bind k).entry q = Result.ok (w, rest))
    (hk : ∀ a, m = Result.ok a →
      (k a).evalWith cc (k a).entry q = Result.ok (w, rest) →
      k' a = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.bind m k' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨a, ha, hrun2⟩ := bind_lift_ok run
  obtain ⟨hk', hteuc_w⟩ := hk a ha hrun2
  exact ⟨by rw [ha, bind_ok]; exact hk', hteuc_w⟩

theorem mbody_sim_bind_lift {α β : Type} [HasWithToken α] [HasWithToken β] [TEUCFrame α] [TEUCFrame β]
    {m m' : Result α} {k : α → MBody pureSignature I InF OutF β}
    {k' : α → Result β} {q rest : Cursor pureSignature} {w : β}
    (run : ((MBody.lift m).bind k).evalWith cc ((MBody.lift m).bind k).entry q = Result.ok (w, rest))
    (hm : ∀ a, m = Result.ok a →
      m' = Result.ok (HasWithToken.setTok tok₀ a) ∧ TEUCFrame.holds t₀ env₀ ctx₀ a)
    (hk : ∀ a, m = Result.ok a → TEUCFrame.holds t₀ env₀ ctx₀ a →
      (k a).evalWith cc (k a).entry q = Result.ok (w, rest) →
      k' (HasWithToken.setTok tok₀ a) = Result.ok (HasWithToken.setTok tok₀ w) ∧
        TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.bind m' k' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨a, ha, hrun2⟩ := bind_lift_ok run
  obtain ⟨hm', hteuc_a⟩ := hm a ha
  obtain ⟨hk', hteuc_w⟩ := hk a ha hteuc_a hrun2
  exact ⟨by rw [hm', bind_ok]; exact hk', hteuc_w⟩

theorem mbody_sim_lift {α : Type} [HasWithToken α] [TEUCFrame α]
    {m m' : Result α} {q rest : Cursor pureSignature} {w : α}
    (run : (MBody.lift m : MBody pureSignature I InF OutF α).evalWith cc
      (MBody.lift m : MBody pureSignature I InF OutF α).entry q = Result.ok (w, rest))
    (h1 : m = Result.ok w → m' = Result.ok (HasWithToken.setTok tok₀ w))
    (h2 : m = Result.ok w → TEUCFrame.holds t₀ env₀ ctx₀ w) :
    m' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w := by
  obtain ⟨hm, _⟩ := MBody.evalWith_lift_ok run
  exact ⟨h1 hm, h2 hm⟩

theorem mbody_sim_ite {α : Type} [HasWithToken α] [TEUCFrame α]
    {c : Prop} [Decidable c]
    {tb eb : MBody pureSignature I InF OutF α} {t' e' : Result α}
    {q rest : Cursor pureSignature} {w : α}
    (run : (if c then tb else eb).evalWith cc (if c then tb else eb).entry q = Result.ok (w, rest))
    (ht : c → tb.evalWith cc tb.entry q = Result.ok (w, rest) →
      t' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w)
    (he : ¬ c → eb.evalWith cc eb.entry q = Result.ok (w, rest) →
      e' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    (if c then t' else e') = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  by_cases hc : c
  · have hpos : ∀ m : MBody pureSignature I InF OutF α, m = tb →
        m.evalWith cc m.entry q = tb.evalWith cc tb.entry q := by
      intro m hm; subst hm; rfl
    simp only [hc, ↓reduceIte]; exact ht hc ((hpos _ (by simp [hc])).symm.trans run)
  · have hneg : ∀ m : MBody pureSignature I InF OutF α, m = eb →
        m.evalWith cc m.entry q = eb.evalWith cc eb.entry q := by
      intro m hm; subst hm; rfl
    simp only [hc, ↓reduceIte]; exact he hc ((hneg _ (by simp [hc])).symm.trans run)

theorem mbody_sim_dite {α : Type} [HasWithToken α] [TEUCFrame α]
    {c : Prop} [Decidable c]
    {tb : c → MBody pureSignature I InF OutF α} {eb : ¬ c → MBody pureSignature I InF OutF α}
    {t' : c → Result α} {e' : ¬ c → Result α}
    {q rest : Cursor pureSignature} {w : α}
    (run : (if hc : c then tb hc else eb hc).evalWith cc
      (if hc : c then tb hc else eb hc).entry q = Result.ok (w, rest))
    (ht : ∀ hc : c, (tb hc).evalWith cc (tb hc).entry q = Result.ok (w, rest) →
      t' hc = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w)
    (he : ∀ hc : ¬ c, (eb hc).evalWith cc (eb hc).entry q = Result.ok (w, rest) →
      e' hc = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    (if hc : c then t' hc else e' hc) = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  by_cases hc : c
  · replace run := (evalWith_dite_pos hc).symm.trans run
    simp only [hc, ↓reduceDIte]; exact ht hc run
  · replace run := (evalWith_dite_neg hc).symm.trans run
    simp only [hc, ↓reduceDIte]; exact he hc run

theorem mbody_sim_dite_ite {α : Type} [HasWithToken α] [TEUCFrame α]
    {c : Prop} [Decidable c]
    {tb : c → MBody pureSignature I InF OutF α} {eb : ¬ c → MBody pureSignature I InF OutF α}
    {t' e' : Result α}
    {q rest : Cursor pureSignature} {w : α}
    (run : (if hc : c then tb hc else eb hc).evalWith cc
      (if hc : c then tb hc else eb hc).entry q = Result.ok (w, rest))
    (ht : ∀ hc : c, (tb hc).evalWith cc (tb hc).entry q = Result.ok (w, rest) →
      t' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w)
    (he : ∀ hc : ¬ c, (eb hc).evalWith cc (eb hc).entry q = Result.ok (w, rest) →
      e' = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    (if c then t' else e') = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  by_cases hc : c
  · replace run := (evalWith_dite_pos hc).symm.trans run
    simp only [hc, ↓reduceIte]; exact ht hc run
  · replace run := (evalWith_dite_neg hc).symm.trans run
    simp only [hc, ↓reduceIte]; exact he hc run

theorem mbody_sim_uncurry_rhs {α β γ : Type} [HasWithToken γ] [TEUCFrame γ]
    {f' : α → β → Result γ} {p' : α × β} {w : γ}
    (hk : f' p'.1 p'.2 = Result.ok (HasWithToken.setTok tok₀ w) ∧ TEUCFrame.holds t₀ env₀ ctx₀ w) :
    Aeneas.Std.uncurry f' p' = Result.ok (HasWithToken.setTok tok₀ w) ∧
      TEUCFrame.holds t₀ env₀ ctx₀ w := by
  rw [uncurry_pair_eq]; exact hk

end MBodyComb

/-! ### 3. Sanity checks on `L014Source`, `L014InTok`, `L014InTEUC`, `L014OutPost` -/

theorem l014_outPost_conv_lambdas_call_mut (t₀ : term.Terms) (env₀ : env.Environment) (ctx₀ : synthetic.Context)
    (tok₀ : limits.CancelToken) (x : In Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) (w : Out Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index) :
    L014OutPost t₀ env₀ ctx₀ tok₀ Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut.index x w =
      ((∃ b b1, nbe.Engine.conv_lambdas.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut
          (HasWithToken.setTok tok₀ x.1) x.2 =
          Result.ok (w.1, HasWithToken.setTok tok₀ w.2.1, b, b1, w.2.2.2.2)) ∧
        TEUCFrame.holds t₀ env₀ ctx₀ (w.2.2.2.2 w.2.1) ∧
        w.2.2.2.2 (HasWithToken.setTok tok₀ w.2.1) = HasWithToken.setTok tok₀ (w.2.2.2.2 w.2.1)) := rfl

end Layered.Stateful.EvalPollSim.L014
