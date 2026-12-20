import LeapRefinement.Fixpoint
import Layered.Stateful.EngineNamesFacts
import Layered.Stateful.EnginePhysCore

/-! Carrier predicates and helper frames for the evaluator's name-preservation induction. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Stateful Layered.Terms Layered.Check

class KeepsNames (α : Type) where
  keeps : NamesFrameContext → α → Prop

instance (priority := low) namesUntracked {α : Type} : KeepsNames α := ⟨fun _ _ => True⟩
instance : KeepsNames nbe.Engine := ⟨EngineNamesIn⟩
instance : KeepsNames nbe.View := ⟨ViewNamesIn⟩
instance : KeepsNames term.Terms := ⟨fun c t => t = c.t⟩
instance : KeepsNames nbe.Store := ⟨fun c s => StoreNamesIn c.count s⟩
instance : KeepsNames nbe.Val := ⟨fun c => ValNamesIn c.count⟩
instance : KeepsNames nbe.Slot := ⟨fun c s => ValNamesIn c.count s.val⟩
instance : KeepsNames nbe.Head := ⟨fun c => HeadNamesIn c.count⟩
instance : KeepsNames env.Decl := ⟨fun c => DeclNamesIn c.count⟩
instance : KeepsNames env.Environment := ⟨fun c e => e = c.key.env⟩
instance : KeepsNames term.Universes := ⟨fun c u => LevelNamesIn c.count u.levels⟩
instance : KeepsNames (verified_arena.Arena level_ast.Univ) := ⟨fun c u => LevelNamesIn c.count u⟩
instance : KeepsNames level_ast.Univ := ⟨fun c => UnivNamesIn c.count⟩
instance : KeepsNames scope_backend.PackedNode :=
  ⟨fun c p => ∃ j, arenaCell c.t.scope.packed j = some p⟩
instance : KeepsNames (Slice scope_backend.PackedNode) :=
  ⟨fun c sl => sl.val <+: arenaVals c.t.scope.packed⟩
instance : KeepsNames (Slice (Array U32 2#usize)) :=
  ⟨fun c sl => sl.val <+: arenaVals c.t.scope.extra⟩
instance : KeepsNames nbe.Failure := ⟨fun c f => FailureNamesOK f c.names⟩
instance : KeepsNames nbe.diagnostic.DiagnosticExpr := ⟨fun c d => DiagExprProjIn d c.names⟩
instance : KeepsNames nbe.diagnostic.DiagnosticKind := ⟨fun c d => DiagKindNamesOK d c.names⟩
instance : KeepsNames nbe.diagnostic.PendingDiagnostic := ⟨fun c d => DiagKindNamesOK d.kind c.names⟩
instance : KeepsNames nbe.reduction.ReductionCheckpoint := ⟨fun c cp => SlotNamesIn c.count cp.vals⟩
instance : KeepsNames nbe.Engine.conv_lambdas.closure := ⟨fun c x => KeepsNames.keeps c x.2.2.1⟩
instance : KeepsNames nbe.Engine.conv_pis.closure := ⟨fun c x => KeepsNames.keeps c x.2.2.1⟩
/-- The structure-eta closure keeps its engine and the structure's name. -/
def StructureEtaClosureNamesIn (c : NamesFrameContext) (x : nbe.Engine.conv_structure_eta.closure) : Prop :=
  KeepsNames.keeps c x.2.2.2.2.2.1 ∧ x.2.2.2.2.2.2.2.1.val < c.count
instance : KeepsNames nbe.Engine.conv_structure_eta.closure := ⟨StructureEtaClosureNamesIn⟩
instance : KeepsNames (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure) :=
  ⟨fun c f => ∀ x, KeepsNames.keeps c x → KeepsNames.keeps c (f x)⟩
instance : KeepsNames (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure) :=
  ⟨fun c f => ∀ x, KeepsNames.keeps c x → KeepsNames.keeps c (f x)⟩
instance : KeepsNames (nbe.Engine.conv_structure_eta.closure → nbe.Engine.conv_structure_eta.closure) :=
  ⟨fun c f => ∀ x, KeepsNames.keeps c x → KeepsNames.keeps c (f x)⟩
instance {α β : Type} [KeepsNames α] [KeepsNames β] : KeepsNames (α × β) :=
  ⟨fun c p => KeepsNames.keeps c p.1 ∧ KeepsNames.keeps c p.2⟩
instance {α β : Type} [KeepsNames α] [KeepsNames β] : KeepsNames (α ⊕ β) :=
  ⟨fun c => Sum.elim (KeepsNames.keeps c) (KeepsNames.keeps c)⟩
instance {α β : Type} [KeepsNames α] [KeepsNames β] : KeepsNames (core.result.Result α β) :=
  ⟨fun c r => match r with
    | .Ok a => KeepsNames.keeps c a
    | .Err b => KeepsNames.keeps c b⟩
instance {α : Type} [KeepsNames α] : KeepsNames (Option α) :=
  ⟨fun c o => ∀ a, o = some a → KeepsNames.keeps c a⟩

theorem keeps_names_pair {α β : Type} [KeepsNames α] [KeepsNames β] (c : NamesFrameContext) (a : α) (b : β) :
    KeepsNames.keeps c (a, b) ↔ KeepsNames.keeps c a ∧ KeepsNames.keeps c b := Iff.rfl

theorem keeps_names_inl {α β : Type} [KeepsNames α] [KeepsNames β] (c : NamesFrameContext) (a : α) :
    KeepsNames.keeps c (Sum.inl a : α ⊕ β) ↔ KeepsNames.keeps c a := Iff.rfl

theorem keeps_names_inr {α β : Type} [KeepsNames α] [KeepsNames β] (c : NamesFrameContext) (b : β) :
    KeepsNames.keeps c (Sum.inr b : α ⊕ β) ↔ KeepsNames.keeps c b := Iff.rfl

def NameResultIn {α : Type} (p : α → Prop) : core.result.Result α nbe.Fail → Prop
  | .Ok a => p a
  | .Err _ => True

theorem Kernel.nbe.Engine.fail.names_kept (c : NamesFrameContext) {T1 : Type}
    (inst : core.convert.Into T1 nbe.Failure) (self : nbe.Engine) (failure : T1)
    (out : nbe.Fail × nbe.Engine)
    (h : nbe.Engine.fail inst self failure = .ok out) (_ : TermsPhysOK c.t)
    (_ : NamesKeyOK c.rows c.t c.key) (hself : KeepsNames.keeps c self)
    (hconv : ∀ f, inst.into failure = .ok f → FailureNamesOK f c.names) : KeepsNames.keeps c out := by
  unfold nbe.Engine.fail at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨ht, he, hpk, hx, hs, _⟩ := hself
  exact ⟨trivial, ht, he, hpk, hx, hs, fun f' hf' => by cases Option.some.inj hf'; exact hconv _ hf⟩

theorem decl_names_of_read {c : NamesFrameContext} {e : env.Environment} {n : U32}
    {d : env.Decl} (h : env.Environment.get_opt e n = .ok (some d))
    (he : e = c.key.env) (hk : NamesKeyOK c.rows c.t c.key) :
    DeclNamesIn c.count d ∧ n.val < c.count := by
  subst e
  rw [env_get_opt_rows hk.envRows] at h
  have hr := Result.ok_injective h
  have hn := hk.envNames n d hr
  exact ⟨hn, hk.envRows.names n d hr ▸ hn.1⟩

theorem decl_names_from_engine {c : NamesFrameContext} {en en' : nbe.Engine} {n : U32} {d : env.Decl}
    (h : nbe.Engine.decl en n = .ok (.Ok d, en'))
    (he : en.env = c.key.env) (hk : NamesKeyOK c.rows c.t c.key) :
    DeclNamesIn c.count d ∧ n.val < c.count := by
  unfold nbe.Engine.decl at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨out, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | some d' =>
    cases Result.ok_injective h
    exact decl_names_of_read ho he hk

theorem vec_index_name_mem {v : alloc.vec.Vec U32} {i : Usize} {n : U32}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) v i = .ok n) :
    n ∈ v.val := by
  obtain ⟨hi, hcell⟩ := Leap.Refinement.Models.vec_index_val h
  exact List.mem_of_getElem? (by rw [List.getElem?_eq_getElem hi, hcell])

open Lean Elab Meta Command Tactic

private def nameTracked (ty : Expr) : MetaM Bool := do
  unless (← inferType ty).isSort do return false
  unless (← whnf (← inferType ty)) == mkSort Level.one do return false
  try
    let inst ← synthInstance (mkApp (mkConst ``KeepsNames) ty)
    return !(inst.getAppFn.isConstOf ``namesUntracked)
  catch _ => return false

/-- Raw name arguments of functions that copy a name into a value, level, or failure. -/
def nameArgs : List (Name × List Nat) :=
  [(``nbe.Engine.constant, [1]),
   (``nbe.Engine.named, [1]),
   (``nbe.Engine.neutral_proj, [2]),
   (``nbe.Engine.projection_error, [2]),
   (``nbe.Engine.major_function_expected, [1]),
   (``term.Universes.param_levels, [1]),
   (`Proof.Core.project, [2]),
   (`Proof.Core.projection_type, [3]),
   (`Proof.Core.projection_type_loop0, [4]),
   (`Proof.Core.projection_type_loop0_loop0, [4]),
   (`Proof.Core.major_premise, [1]),
   (`Proof.Core.major_premise_loop, [3]),
   (`Proof.Core.structure_eta, [1]),
   (`Proof.Core.structure_eta_loop, [2]),
   (`Proof.Core.conv_structure_eta.closure.Insts.CoreOpsFunctionFnMutTupleResultBoolFail.call_mut_loop, [3]),
   (`Proof.Core.conv_structure_fields_loop, [3]),
   (`Proof.Core.conv_structure_fields, [3]),
   (`Proof.Core.iota, [1]),
   (`Proof.Core.quot, [1])]

/-- Results whose successful arm carries raw names. -/
def nameResults : List (Name × List Nat) :=
  [(``nbe.Engine.impl.known, [0]),
   (``nbe.Engine.string_parts, [0, 1, 2, 3, 4])]

def nameFrameType (getter : Name) (fn : Expr) (parameters : Array Bool) : MetaM Expr := do
  forallTelescopeReducing (← inferType fn) fun xs result => do
    unless result.isAppOfArity ``Result 1 do
      throwError "expected evaluator result for {fn}, got {result}"
    withLocalDeclD `c (mkConst ``NamesFrameContext) fun c => do
    withLocalDeclD `out result.appArg! fun out => do
      let eq ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
      let t := mkApp (mkConst ``NamesFrameContext.t) c
      let len := mkApp (mkConst ``NamesFrameContext.count) c
      let mut prems := #[
        ← mkAppM ``TermsPhysOK #[t],
        ← mkAppM ``NamesKeyOK #[mkApp (mkConst ``NamesFrameContext.rows) c, t,
          mkApp (mkConst ``NamesFrameContext.key) c]]
      for x in xs do
        if ← nameTracked (← inferType x) then
          prems := prems.push (← mkAppM ``KeepsNames.keeps #[c, x])
      for i in (nameArgs.lookup getter).getD [] do
        let some x := xs[i]? | throwError "name argument {i} out of range for {fn}"
        prems := prems.push (← physHandlePrem x len)
      if getter == ``nbe.Engine.eval_const_head then
        let p := xs[3]!
        let kind := mkApp (mkConst ``scope_backend.PackedNode.kind) p
        prems := prems.push (← mkEq kind (mkConst ``scope_backend.PackedKind.Const))
      let mut concl ← mkAppM ``KeepsNames.keeps #[c, out]
      if let some positions := nameResults.lookup getter then
        let r := mkProj ``Prod 0 out
        let ty ← whnfR (← inferType r)
        let pred ← withLocalDeclD `value (ty.getArg! 0) fun value => do
          let mut pred := mkConst ``True
          for i in positions.reverse do
            let bounded ← physHandlePrem (← physTupleProj value i) len
            pred ← if pred.isConstOf ``True then pure bounded else mkAppM ``And #[bounded, pred]
          mkLambdaFVars #[value] pred
        concl ← mkAppM ``And #[concl, ← mkAppM ``NameResultIn #[pred, r]]
      let body ← prems.foldrM (fun p acc => mkArrow p acc) concl
      let body ← mkArrow eq body
      mkForallFVars ((#[c] ++ physFrameArgs xs parameters).push out) body

elab "helper_names_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  let levels := (← getConstInfo getter).levelParams
  let pred ← nameFrameType getter (mkConst getter (levels.map mkLevelParam)) (← physFrameParameters getter)
  addDecl (.defnDecl {
    «name» := getter ++ `NamesFrame
    levelParams := levels
    type := mkSort .zero
    value := pred
    hints := .regular 0
    safety := .safe })

theorem names_from_error {c : NamesFrameContext} {e : error_ast.Error error.Diagnostic}
    {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic).into e = .ok f) :
    FailureNamesOK f c.names := by
  cases Result.ok_injective h
  exact trivial

theorem names_from_str {c : NamesFrameContext} {m : Str} {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromShared0Str).into m = .ok f) :
    FailureNamesOK f c.names := by
  simp only [nbe.Failure.Insts.CoreConvertFromShared0Str] at h
  unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  exact names_from_error h

theorem names_from_string {c : NamesFrameContext} {m : String} {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromString).into m = .ok f) :
    FailureNamesOK f c.names := by
  simp only [nbe.Failure.Insts.CoreConvertFromString] at h
  unfold nbe.Failure.Insts.CoreConvertFromString.from at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  exact names_from_error h
theorem names_from_failure {c : NamesFrameContext} {x f : nbe.Failure}
    (h : (core.convert.IntoFrom (core.convert.FromSame nbe.Failure)).into x = .ok f)
    (hx : FailureNamesOK x c.names) : FailureNamesOK f c.names := by
  cases Result.ok_injective h
  exact hx

theorem view_names_val_fact (c : NamesFrameContext) {v : nbe.View} {x : nbe.V} {out : nbe.Val}
    (h : nbe.View.val v x = .ok out) (hv : KeepsNames.keeps c v) : ValNamesIn c.count out :=
  view_names_val h hv

theorem view_names_packed_fact (c : NamesFrameContext) {v : nbe.View} {x : U32}
    {p : scope_backend.PackedNode} (h : nbe.View.impl.packed v x = .ok p)
    (hv : KeepsNames.keeps c v) (ht : TermsPhysOK c.t) : KeepsNames.keeps c p :=
  view_names_packed_cell h hv ht

theorem view_names_extra_fact (c : NamesFrameContext) {v : nbe.View} {x : U32}
    {a : Array U32 2#usize} (h : nbe.View.impl.extra v x = .ok a)
    (hv : KeepsNames.keeps c v) (ht : TermsPhysOK c.t) :
    arenaCell c.t.scope.extra x.val = some a :=
  view_names_extra_cell h hv ht

theorem array_name_get {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = .ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  change (match a.val[i.val]? with | none => Result.fail .arrayOutOfBounds | some y => .ok y) = _ at h
  split at h
  · exact (vis_not_ok h).elim
  · cases Result.ok_injective h; assumption

theorem term_level_names (c : NamesFrameContext) {t : term.Terms} {i : Usize}
    {u : level_ast.Univ}
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record t.u.levels i = .ok u)
    (ht : t = c.t) (hk : NamesKeyOK c.rows c.t c.key) : UnivNamesIn c.count u := by
  subst t
  exact hk.terms.levels _ _ (arenaCell_of_index h)

theorem env_names_decl_fact (c : NamesFrameContext) {e : env.Environment} {n : U32}
    {d : env.Decl} (h : env.Environment.get_opt e n = .ok (some d))
    (he : e = c.key.env) (hk : NamesKeyOK c.rows c.t c.key) :
    DeclNamesIn c.count d ∧ n.val < c.count :=
  decl_names_of_read h he hk

theorem engine_names_decl_fact (c : NamesFrameContext) {e e' : nbe.Engine} {n : U32}
    {d : env.Decl} (h : nbe.Engine.decl e n = .ok (.Ok d, e'))
    (he : e.env = c.key.env) (hk : NamesKeyOK c.rows c.t c.key) :
    DeclNamesIn c.count d ∧ n.val < c.count :=
  decl_names_from_engine h he hk

macro "names_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [KeepsNames.keeps, NameResultIn, EngineNamesIn, ViewNamesIn,
    StoreNamesIn, ValNamesIn, HeadNamesIn, UnivNamesIn, DeclNamesIn, FailureNamesOK, DiagKindNamesOK,
    DiagExprProjIn, StructureEtaClosureNamesIn, Sum.elim_inl, Sum.elim_inr, true_and, and_true, forall_const, implies_true,
    Option.some.injEq, forall_eq', reduceCtorEq, false_implies, Option.getD_some,
    or_false, false_or, Prod.fst, Prod.snd] $[$loc]?)

elab "names_split_pairs" : tactic => withMainContext do
  let mut targets : Array Term := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    unless ty.isAppOf ``KeepsNames.keeps do continue
    let x := ty.appArg!
    if x.isAppOf ``Prod.mk || x.isAppOf ``Sum.inl || x.isAppOf ``Sum.inr then
      targets := targets.push (← Term.exprToSyntax ld.toExpr)
  unless targets.isEmpty do
    evalTactic (← `(tactic| try simp only [keeps_names_pair, keeps_names_inl, keeps_names_inr] at $[$targets:term]*))
    evalTactic (← `(tactic| try casesm* KeepsNames.keeps _ _ ∧ _))

elab "names_unfold_rel" : tactic => withMainContext do
  evalTactic (← `(tactic| try names_simp))
  let gs ← getGoals
  if gs.isEmpty then return
  withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let vars := (collectFVars {} tgt).fvarIds
    let mut targets : Array Term := #[]
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      unless ← isProp ld.type do continue
      if (ld.type.find? fun e => e.isFVar && vars.contains e.fvarId!).isSome then
        targets := targets.push (← Term.exprToSyntax ld.toExpr)
    unless targets.isEmpty do
      evalTactic (← `(tactic| try names_simp at $[$targets:term]*))

macro "names_close_leaf" : tactic =>
  `(tactic| first
    | assumption | exact True.intro | rfl
    | exact ⟨_, by assumption⟩
    | with_reducible solve_by_elim (maxDepth := 3)
    | with_reducible solve_by_elim (maxDepth := 4) [SlotNamesIn.update, SlotNamesIn.push]
    | with_reducible solve_by_elim (maxDepth := 4) [const_name_of_packed, projection_name_of_extra, SliceIn.mem]
    | (apply const_name_of_packed <;> assumption)
    | (apply projection_name_of_extra <;> assumption)
    | exact names_from_error (by assumption)
    | exact names_from_str (by assumption)
    | exact names_from_string (by assumption)
    | (split <;> simp only [implies_true, forall_const, true_and, and_true, KeepsNames.keeps] <;> done)
    | (intro f hf; first
      | exact names_from_error hf
      | exact names_from_str hf
      | exact names_from_string hf
      | exact names_from_failure hf (by assumption)
      | (cases hf; first | assumption | exact True.intro)))

macro "names_normalize" : tactic =>
  `(tactic|
    (try phys_subst_small
     try names_split_pairs
     names_unfold_rel
     try casesm* _ ∧ _
     try phys_subst_small
     try phys_subst_fields
     try casesm* _ ∧ _
     try names_simp
     repeat' first | assumption | rfl | apply And.intro))

elab "names_direct" : tactic => directFrame #[``KeepsNames.keeps, ``EngineNamesIn, ``ViewNamesIn, ``StoreNamesIn]

macro "names_close" : tactic =>
  `(tactic| first
    | exact True.intro | assumption | names_direct | phys_bool_absurd | with_reducible rfl
    | (intro f hf; first
      | exact names_from_error hf
      | exact names_from_str hf
      | exact names_from_string hf
      | exact names_from_failure hf (by assumption))
    | (names_normalize; all_goals names_close_leaf))

def namesResidue (g : MVarId) : TacticM MessageData := do
  let saved ← saveState
  setGoals [g]
  try
    evalTactic (← `(tactic| names_normalize))
    evalTactic (← `(tactic| all_goals try names_close_leaf))
  catch _ => pure ()
  let gs ← getGoals
  let mut msg : MessageData := m!""
  if let some g0 := gs.head? then
    msg := m!"\n  case {← g0.getTag}"
  for g' in gs do
    let tgt ← g'.withContext do instantiateMVars (← g'.getType)
    msg := msg ++ m!"\n  open: {← g'.withContext (ppExpr tgt)}"
  saved.restore
  return msg

def namesRecordFact (proof : Expr) (close : MVarId → TacticM Unit) : TacticM Unit := do
  let g ← getMainGoal
  let (newGoal, obligations) ← withMainContext do
    let ty ← inferType proof
    let (mvars, _, concl) ← forallMetaTelescope ty
    let full := mkAppN proof mvars
    let factName ← mkFreshUserName `namesFact
    let g' ← g.assert factName concl full
    let (_, g'') ← g'.intro1P
    return (g'', mvars.map Expr.mvarId!)
  for ob in obligations do
    setGoals [ob]
    close ob
  setGoals [newGoal]

def namesAssertFact (proof : Expr) : TacticM Unit :=
  namesRecordFact proof fun ob => do
    let saved ← saveState
    try evalTactic (← `(tactic| names_close))
    catch _ =>
      saved.restore
      let shown ← withMainContext do ppExpr (← instantiateMVars (← ob.getType))
      let residue ← namesResidue ob
      let decl ← Term.getDeclName?
      throwError "[{decl}] name obligation not discharged: {shown}{residue}"

def namesFrameOf (loop ih : Option Expr) (fn : Expr) (args : Array Expr) (c : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  if loop == some fn then
    return ih.map fun i => (i, args)
  let some n := fn.constName? | return none
  let frameName := n ++ `names_kept
  unless (← getEnv).contains frameName do return none
  let args := physFrameArgs args (← physFrameParameters n)
  let lvls := if (← getConstInfo frameName).levelParams.length == fn.constLevels!.length then
    fn.constLevels! else []
  return some (mkConst frameName lvls, #[c] ++ args)

def namesAddCallFact (call : Expr) (c : Expr) (h : FVarId) : TacticM Unit := do
  let heads := match call.getAppFn.constName?.getD .anonymous with
    | ``nbe.View.val => [(``view_names_val_fact, true)]
    | ``nbe.View.impl.packed => [(``view_names_packed_fact, true)]
    | ``nbe.View.impl.extra => [(``view_names_extra_fact, true)]
    | ``env.Environment.get_opt => [(``env_names_decl_fact, true)]
    | ``nbe.Engine.decl => [(``engine_names_decl_fact, true)]
    | ``alloc.vec.Vec.index => [(``vec_index_name_mem, false)]
    | ``Array.index_usize => [(``array_name_get, false)]
    | ``verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index => [(``term_level_names, true)]
    | _ => []
  for (fact, contextual) in heads do
    let saved ← saveState
    try
      let proof ← withMainContext do mkAppM fact (if contextual then #[c, .fvar h] else #[.fvar h])
      namesRecordFact proof fun _ => do
        evalTactic (← `(tactic| names_close))
    catch _ => saved.restore

def namesFrameContext : TacticM (Expr × Expr × Expr) := withMainContext do
  let mut found := none
  let mut phys := none
  let mut key := none
  for ld in ← getLCtx do
    let ty ← instantiateMVars ld.type
    if ty.isConstOf ``NamesFrameContext then found := some ld.toExpr
    if ty.isAppOf ``TermsPhysOK then phys := some ld.toExpr
    if ty.isAppOf ``NamesKeyOK then key := some ld.toExpr
  let (some c, some ht, some hk) := (found, phys, key) | throwError "missing name frame context"
  return (c, ht, hk)

private theorem namesReturn {α : Type} [KeepsNames α] {x y : α}
    (t : NamesFrameContext) (h : Result.ok x = Result.ok y) (hx : KeepsNames.keeps t x) :
    KeepsNames.keeps t y := by
  cases Result.ok_injective h
  exact hx

def exposeNamesReturn (call : Ident) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let decl ← getLocalDeclFromUserName call.getId
  let some (_, lhs, rhs) := decl.type.eq? | return
  let lhs := lhs.headBeta.consumeMData
  let target ← g.getType
  if lhs.isAppOf ``Result.ok && target.isAppOf ``KeepsNames.keeps && target.appArg! == rhs.appArg! then
    let pf := mkAppN (mkConst ``namesReturn)
      #[target.getArg! 0, target.getArg! 1, lhs.appArg!, rhs.appArg!, target.getArg! 2, decl.toExpr]
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appFn! lhs.appArg!)
    g.assign (mkApp pf m)
    replaceMainGoal [m.mvarId!]
  else
    evalTactic (← `(tactic| try cases Result.ok_injective $call:ident))

def finishNames (call : Ident) (loopName ihName : Name) (recursive : Bool) : TacticM Unit := do
  if ← EvaluatorFrame.closeImpossible call then return
  let (c, ht, hk) ← namesFrameContext
  let loop ← if recursive then withMainContext do pure (some (← getLocalDeclFromUserName loopName).toExpr) else pure none
  let ih ← if recursive then withMainContext do pure (some (← getLocalDeclFromUserName ihName).toExpr) else pure none
  let hyps ← withMainContext do return (← getLCtx).getFVarIds
  for h in hyps do
    let info ← withMainContext do
      let some ld := (← getLCtx).find? h | return none
      let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | return none
      unless rhs.isAppOf ``Result.ok do return none
      return some (lhs.consumeMData, rhs)
    let some (lhs, rhs) := info | continue
    let frame ← withMainContext do namesFrameOf loop ih lhs.getAppFn lhs.getAppArgs c
    if let some (frame, args) := frame then
      namesAssertFact (mkApp4 (mkAppN frame args) rhs.appArg! (.fvar h) ht hk)
    namesAddCallFact lhs c h
  exposeNamesReturn call
  let saved ← saveState
  try evalTactic (← `(tactic| names_close))
  catch _ =>
    saved.restore
    let residue ← namesResidue (← getMainGoal)
    let decl ← Term.getDeclName?
    throwError "[{decl}] name goal not closed:{residue}"

elab "finish_names_external " call:ident : tactic => finishNames call `_ `_ false
elab "finish_names_loop " call:ident loop:ident ih:ident : tactic => finishNames call loop.getId ih.getId true


local instance : DecidableEq scope_backend.PackedKind := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

theorem names_packed_kind_eq (a b : scope_backend.PackedKind) :
    scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq a b = .ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq,
      scope_backend.PackedKind.read_discriminant]
theorem names_packed_kind_ne (a b : scope_backend.PackedKind) :
    core.cmp.PartialEq.ne.trait_default scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind
      a b = .ok (decide (a ≠ b)) := by
  cases a <;> cases b <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq, scope_backend.PackedKind.read_discriminant]

theorem names_bind {α β : Type} [KeepsNames α] [KeepsNames β] {t : NamesFrameContext} {a : Result α}
    {k : α → Result β} {out : β} (call : Aeneas.Std.bind a k = .ok out)
    (bound : ∀ v, a = .ok v → KeepsNames.keeps t v)
    (then_ : ∀ v, KeepsNames.keeps t v → k v = .ok out → KeepsNames.keeps t out) :
    KeepsNames.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  exact then_ v (bound v h) h'

elab "walk_names_external " call:ident : tactic =>
  EvaluatorFrame.walk call (do evalTactic (← `(tactic| refine names_bind $call:ident ?_ ?_)))
    (finishNames call `_ `_ false) 500

elab "walk_names_loop " call:ident loop:ident ih:ident : tactic =>
  EvaluatorFrame.walk call (do evalTactic (← `(tactic| refine names_bind $call:ident ?_ ?_)))
    (finishNames call loop.getId ih.getId true) 500

elab "derive_names_frame " fn:ident : command => do
  let declName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let frameType := mkIdent (declName ++ `NamesFrame)
  let theoremName := mkIdent (declName ++ `names_kept)
  let recursive ← liftTermElabM do
    Leap.Refinement.Fixpoint.singletonFixpoint (← getEnv) declName
  elabCommand (← `(command| helper_names_type $fn))
  if recursive then
    elabCommand (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intro c
        intro_fixed_phys $fn
        partial_induct $fn
        intro loop ih
        intros
        name_phys_call call
        try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary,
          scope_backend.PackedNode.impl.kind, scope_backend.PackedNode.extra_index,
          core.option.Option.as_mut, core.option.Option.as_ref, core.option.Option.take] at call
        walk_names_loop call loop ih))
  else
    elabCommand (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intro c
        intros
        name_phys_call call
        unfold $fn at call
        try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary,
          scope_backend.PackedNode.impl.kind, scope_backend.PackedNode.extra_index,
          core.option.Option.as_mut, core.option.Option.as_ref, core.option.Option.take] at call
        walk_names_external call))

helper_names_type Kernel.nbe.Engine.push
theorem Kernel.nbe.Engine.push.names_kept : Kernel.nbe.Engine.push.NamesFrame := by
  intro c self val out h _ _ hs hv
  unfold nbe.Engine.push at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨v, hpush, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Slot.new at hsl
  cases Result.ok_injective hsl
  obtain ⟨ht, he, hpk, hx, hu, hf⟩ := hs
  exact ⟨trivial, ht, he, hpk, hx, ⟨hu.1, SlotNamesIn.push hu.2 hv hpush⟩, hf⟩

helper_names_type Kernel.term.Universes.level
theorem Kernel.term.Universes.level.names_kept : Kernel.term.Universes.level.NamesFrame := by
  intro c self node out h _ _ hs hn
  unfold term.Universes.level at h
  obtain ⟨⟨o, a, m⟩, hintern, h⟩ := bind_eq_ok h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨trivial, intern_keeps_level_names hintern hs hn⟩

helper_names_type Kernel.term.Universes.imax
theorem Kernel.term.Universes.imax.names_kept : Kernel.term.Universes.imax.NamesFrame := by
  intro c self a b out h _ _ hs
  unfold term.Universes.imax at h
  obtain ⟨⟨o, a', m⟩, himax, h⟩ := bind_eq_ok h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨trivial, level_imax_names himax hs⟩

helper_names_type Kernel.term.Universes.subst_level
theorem Kernel.term.Universes.subst_level.names_kept : Kernel.term.Universes.subst_level.NamesFrame := by
  intro c self l ps us out h _ _ hs
  unfold term.Universes.subst_level at h
  dsimp only at h
  split at h
  · obtain ⟨⟨o, a, m⟩, hsubst, h⟩ := bind_eq_ok h
    obtain ⟨i, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨trivial, substitute_keeps_level_names c.count ps us _ _ _ _ hsubst hs⟩
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact (vis_not_ok h).elim

derive_names_frame Kernel.term.Universes.succ

helper_names_type Kernel.nbe.diagnostic.Engine.diagnostic'
theorem Kernel.nbe.diagnostic.Engine.diagnostic'.names_kept :
    Kernel.nbe.diagnostic.Engine.diagnostic'.NamesFrame := by
  intro c self kind out h ht hk hself hkind
  unfold nbe.diagnostic.Engine.diagnostic' at h
  obtain ⟨state, -, h⟩ := bind_eq_ok h
  exact Kernel.nbe.Engine.fail.names_kept c _ _ _ _ h ht hk hself
    (fun f hf => by cases Result.ok_injective hf; exact hkind)

derive_names_frame Kernel.nbe.region.Engine.insert_nat_id
derive_names_frame Kernel.nbe.region.Engine.insert_head
helper_names_type Kernel.nbe.region.Engine.set_whnf
theorem Kernel.nbe.region.Engine.set_whnf.names_kept : Kernel.nbe.region.Engine.set_whnf.NamesFrame := by
  intro c e v w out call _ _ kept
  simp only [Kernel.nbe.region.Engine.set_whnf, lift, bind_ok] at call
  split at call
  · obtain ⟨⟨s, back⟩, idx, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨ht, he, hp, hx, hs, hf⟩ := kept
    exact ⟨ht, he, hp, hx, ⟨hs.1, SlotNamesIn.update hs.2 idx rfl⟩, hf⟩
  · split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call
      split at call
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases Result.ok_injective call; exact kept
      · cases Result.ok_injective call; exact kept
    · obtain ⟨⟨s, back⟩, idx, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨ht, he, hp, hx, hs, hf⟩ := kept
      exact ⟨ht, he, hp, hx, ⟨hs.1, SlotNamesIn.update hs.2 idx rfl⟩, hf⟩

helper_names_type Kernel.nbe.region.Engine.set_red
theorem Kernel.nbe.region.Engine.set_red.names_kept : Kernel.nbe.region.Engine.set_red.NamesFrame := by
  intro c e v w out call _ _ kept
  simp only [Kernel.nbe.region.Engine.set_red, lift, bind_ok] at call
  split at call
  · obtain ⟨⟨s, back⟩, idx, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨ht, he, hp, hx, hs, hf⟩ := kept
    exact ⟨ht, he, hp, hx, ⟨hs.1, SlotNamesIn.update hs.2 idx rfl⟩, hf⟩
  · split at call
    · cases Result.ok_injective call; exact kept
    · obtain ⟨⟨s, back⟩, idx, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨ht, he, hp, hx, hs, hf⟩ := kept
      exact ⟨ht, he, hp, hx, ⟨hs.1, SlotNamesIn.update hs.2 idx rfl⟩, hf⟩

derive_names_frame Kernel.nbe.region.Engine.insert_literal
derive_names_frame Kernel.nbe.region.Engine.insert_subst_id
derive_names_frame Kernel.nbe.region.Engine.insert_var
derive_names_frame Kernel.nbe.region.Engine.insert_sort
derive_names_frame Kernel.nbe.region.Engine.insert_eval_region
derive_names_frame Kernel.nbe.region.Engine.insert_closure
derive_names_frame Kernel.nbe.region.Engine.insert_unfolded
derive_names_frame Kernel.nbe.Store.record_congruence
derive_names_frame Kernel.nbe.region.Engine.record_congruence_region
derive_names_frame Kernel.nbe.region.Engine.insert_conv_verdict
derive_names_frame Kernel.nbe.region.Engine.insert_prop
derive_names_frame Kernel.nbe.region.Engine.insert_checked
derive_names_frame Kernel.nbe.region.Engine.insert_type
derive_names_frame Kernel.nbe.region.Engine.insert_infer
derive_names_frame Kernel.nbe.region.Engine.record_expensive_whnf
helper_names_type Kernel.nbe.region.Engine.set_domain
theorem Kernel.nbe.region.Engine.set_domain.names_kept : Kernel.nbe.region.Engine.set_domain.NamesFrame := by
  intro c e v w out call _ _ kept
  simp only [Kernel.nbe.region.Engine.set_domain, lift, bind_ok] at call
  split at call
  · obtain ⟨⟨s, back⟩, idx, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    obtain ⟨ht, he, hp, hx, hs, hf⟩ := kept
    exact ⟨ht, he, hp, hx, ⟨hs.1, SlotNamesIn.update hs.2 idx rfl⟩, hf⟩
  · split at call
    · cases Result.ok_injective call; exact kept
    · obtain ⟨⟨s, back⟩, idx, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      obtain ⟨ht, he, hp, hx, hs, hf⟩ := kept
      exact ⟨ht, he, hp, hx, ⟨hs.1, SlotNamesIn.update hs.2 idx rfl⟩, hf⟩


derive_names_frame Kernel.nbe.Engine.view
derive_names_frame Kernel.nbe.Engine.fresh
derive_names_frame Kernel.nbe.Engine.fail_str
derive_names_frame Kernel.nbe.Engine.heartbeat
derive_names_frame Kernel.nbe.Engine.fail_depth_limit
derive_names_frame Kernel.nbe.Engine.charge_probe
derive_names_frame Kernel.nbe.Engine.level_eq
derive_names_frame Kernel.nbe.Engine.nat
derive_names_frame Kernel.nbe.Engine.neutral_apply_head_inner
derive_names_frame Kernel.nbe.Engine.neutral_apply_head_scratch
derive_names_frame Kernel.nbe.Engine.neutral_apply_head
derive_names_frame Kernel.nbe.Engine.neutral_apply_slice_inner
derive_names_frame Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_names_frame Kernel.nbe.Engine.neutral_apply_slice
derive_names_frame Kernel.nbe.Engine.apply_many_loop0_loop0
derive_names_frame Kernel.nbe.Engine.intern_frame_one_inner
derive_names_frame Kernel.nbe.Engine.intern_frame_one_scratch
derive_names_frame Kernel.nbe.Engine.intern_frame_one
derive_names_frame Kernel.nbe.Engine.intern_frame_inner
derive_names_frame Kernel.nbe.Engine.intern_frame_scratch
derive_names_frame Kernel.nbe.Engine.intern_frame
derive_names_frame Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_names_frame Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_names_frame Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_names_frame Kernel.nbe.Engine.sparse_frame
derive_names_frame Kernel.nbe.Engine.prune_sparse_loop0
derive_names_frame Kernel.nbe.Engine.prune_sparse
derive_names_frame Kernel.nbe.Engine.neutral_proj
helper_names_type Kernel.nbe.Engine.import_level
theorem Kernel.nbe.Engine.import_level.names_kept : Kernel.nbe.Engine.import_level.NamesFrame := by
  intro c
  partial_induct Kernel.nbe.Engine.import_level
  intro loop ih en l out call ht hk held
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨o, _, call⟩ := bind_eq_ok call
  cases o with
  | some _ =>
    cases Result.ok_injective call
    exact ⟨trivial, held⟩
  | none =>
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨u, read, call⟩ := bind_eq_ok call
    have hu := term_level_names c read held.1 hk
    refine names_bind call ?_ ?_
    · intro pair run
      cases u with
      | Zero | Param _ => cases Result.ok_injective run; exact ⟨held, hu⟩
      | Succ _ =>
        obtain ⟨⟨_, _⟩, h, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨(ih _ _ _ h ht hk held).2, trivial⟩
      | Max _ _ | IMax _ _ =>
        obtain ⟨⟨_, _⟩, h, run⟩ := bind_eq_ok run
        obtain ⟨⟨_, _⟩, h', run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨(ih _ _ _ h' ht hk (ih _ _ _ h ht hk held).2).2, trivial⟩
    · rintro ⟨en', node⟩ ⟨he, hn⟩ run
      obtain ⟨⟨_, _⟩, level, run⟩ := bind_eq_ok run
      have levels := (term.Universes.level.names_kept c _ _ _ level ht hk he.2.2.2.2.1.1 hn).2
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨ht', env, packed, extra, ⟨_, slots⟩, fail⟩ := he
      split at run
      · obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
        exact ⟨trivial, ht', env, packed, extra, ⟨levels, slots⟩, fail⟩
      · cases Result.ok_injective run
        exact ⟨trivial, ht', env, packed, extra, ⟨levels, slots⟩, fail⟩
derive_names_frame Kernel.nbe.Engine.subst_level
derive_names_frame Kernel.nbe.Engine.sort
derive_names_frame Kernel.nbe.Engine.const_levels_loop
derive_names_frame Kernel.nbe.Engine.list
derive_names_frame Kernel.nbe.Engine.const_levels
derive_names_frame Kernel.nbe.Engine.subst_list_loop
derive_names_frame Kernel.nbe.Engine.subst_list
derive_names_frame Kernel.nbe.Engine.constant
derive_names_frame Kernel.nbe.Engine.named
derive_names_frame Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_names_frame Kernel.nbe.Engine.conv_loop
derive_names_frame Kernel.nbe.Engine.levels_eq_loop
derive_names_frame Kernel.nbe.Engine.levels_eq
derive_names_frame Kernel.nbe.Engine.same_head
derive_names_frame Kernel.nbe.View.spine
derive_names_frame Kernel.nbe.Engine.neutral_apply
helper_names_type Kernel.nbe.Engine.eval_const_head
theorem Kernel.nbe.Engine.eval_const_head.names_kept : Kernel.nbe.Engine.eval_const_head.NamesFrame := by
  intro c en env head p out call ht hk hen hp kind
  have bound := const_name_of_packed ht hk hp kind
  unfold nbe.Engine.eval_const_head at call
  simp only [scope_backend.PackedNode.unary, bind_ok] at call
  walk_names_external call
derive_names_frame Kernel.nbe.Engine.native_count
derive_names_frame Kernel.nbe.Engine.oversized_nat
derive_names_frame Kernel.nbe.Engine.extend_inner_loop
helper_names_type Kernel.nbe.Engine.exact_vars_loop0
theorem Kernel.nbe.Engine.exact_vars_loop0.names_kept :
    Kernel.nbe.Engine.exact_vars_loop0.NamesFrame := by
  intro c
  intro_fixed_phys Kernel.nbe.Engine.exact_vars_loop0
  partial_induct Kernel.nbe.Engine.exact_vars_loop0
  intro loop ih
  intros
  name_phys_call call
  dsimp only at call
  obtain ⟨⟨o, ret⟩, _, call⟩ := bind_eq_ok call
  cases o with
  | none => cases Result.ok_injective call; assumption
  | some p =>
    obtain ⟨_, _⟩ := p
    obtain ⟨hit, _, call⟩ := bind_eq_ok call
    obtain ⟨branch, changeStore, call⟩ := bind_eq_ok call
    cases branch with
    | inl todo => apply ih <;> first | exact call | assumption
    | inr next =>
      cases hit
      · iterate 2 obtain ⟨_, _, changeStore⟩ := bind_eq_ok changeStore
        obtain ⟨step, _, changeStore⟩ := bind_eq_ok changeStore
        cases step with
        | inr _ => cases Result.ok_injective changeStore
        | inl pair =>
          obtain ⟨_, _⟩ := pair
          iterate 3 obtain ⟨_, _, changeStore⟩ := bind_eq_ok changeStore
          obtain ⟨⟨_, _⟩, _, changeStore⟩ := bind_eq_ok changeStore
          cases Sum.inr.inj (Result.ok_injective changeStore)
          dsimp only at call
          apply ih <;> first | exact call | assumption
      · cases Result.ok_injective changeStore
derive_names_frame Kernel.nbe.Engine.closed_loop_loop
derive_names_frame Kernel.nbe.LookupErr.into_failure
derive_names_frame Kernel.nbe.Engine.fail_lookup
derive_names_frame Kernel.nbe.Engine.lookup
derive_names_frame Kernel.nbe.Engine.extend_inner
derive_names_frame Kernel.nbe.Engine.extend_scratch
derive_names_frame Kernel.nbe.Engine.extend
derive_names_frame Kernel.nbe.Engine.eval_under_args_mut_loop
derive_names_frame Kernel.nbe.Engine.exact_vars
derive_names_frame Kernel.nbe.Engine.complete_env_loop0
derive_names_frame Kernel.nbe.Engine.unknown_decl
derive_names_frame Kernel.nbe.Engine.decl
derive_names_frame Kernel.nbe.Engine.never_zero
derive_names_frame Kernel.nbe.Engine.projection_error
derive_names_frame Kernel.nbe.Engine.closed_loop
derive_names_frame Kernel.nbe.Engine.closed
derive_names_frame Kernel.nbe.Engine.literal
derive_names_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_names_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_names_frame Kernel.nbe.Engine.same_closure
derive_names_frame Kernel.nbe.Engine.apply_stuck
derive_names_frame Kernel.nbe.Engine.check_proj_opaque
derive_names_frame Kernel.nbe.Engine.same_opaque_atom_loop
derive_names_frame Kernel.nbe.Engine.same_opaque_atom
derive_names_frame Kernel.nbe.Engine.value_type_expected
derive_names_frame Kernel.nbe.Engine.subst_root
derive_names_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_names_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_names_frame Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_names_frame Kernel.nbe.Engine.major_function_expected
