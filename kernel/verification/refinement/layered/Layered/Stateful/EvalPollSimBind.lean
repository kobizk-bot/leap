import Model.ProofParts
import Layered.Stateful.EvalPollSim
import Layered.Stateful.DeclareNodeP
import Layered.Stateful.CallFrames
import LeapRefinement.Transfer.Twin.TermLevels
import Layered.Check.InputPrefix

/-! Row-T transfer proofs for `term.Terms.{node, constant, abstract_range, abstract_free}`
and `check.Checker.{local, bind}` under `EvalTransferWF` and `TermStoreWF`/`LevelArenaWF` for
`EvalPollSim`. -/

namespace Layered.Stateful.EvalPollSim

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Leap.Host.Transfer Layered.Stateful Layered.Check
open scoped Model.ProofParts

/-- Minimal physical `term.Terms` WF for replaying `Terms.{node, constant, abstract_range, abstract_free}`. -/
structure TermsFlatWF (t : term.Terms) : Prop where
  storeWF : TermStoreWF t.scope
  levelsWF : ArenaWF t.u.levels

theorem TermsFlatWF.of_evalTransferWF {en : nbe.Engine} (h : EvalTransferWF en) :
    TermsFlatWF en.t :=
  ⟨h.storeWF, h.termLevelsWF⟩

theorem EvalTransferWF.withTerms {en : nbe.Engine} {t' : term.Terms}
    (h : EvalTransferWF en) (ht' : TermsFlatWF t') (hu : t'.u = en.t.u) :
    EvalTransferWF { en with t := t' } :=
  { h with
    storeWF := ht'.storeWF
    termLevelsWF := ht'.levelsWF
    termLevelMapFlat := hu ▸ h.termLevelMapFlat }

theorem termsPrefix_of_extend {t t' : term.Terms}
    (hw : TermStoreWF t.scope) (hw' : TermStoreWF t'.scope) (hx : TermArenasExtend t.scope t'.scope)
    (hu : t'.u = t.u) : TermsPrefix t t' :=
  ⟨Layered.Check.arenaVals_prefix_of_extends hw.packed hw'.packed hx.packed,
   Layered.Check.arenaVals_prefix_of_extends hw.extra hw'.extra hx.extra,
   Layered.Check.arenaVals_prefix_of_extends hw.level_args hw'.level_args hx.level_args,
   Layered.Check.arenaVals_prefix_of_extends hw.wide_masks hw'.wide_masks hx.wide_masks,
   Layered.Check.arenaVals_prefix_of_extends hw.nats hw'.nats hx.nats,
   Layered.Check.arenaVals_prefix_of_extends hw.strs hw'.strs hx.strs,
   by rw [hu]⟩

private theorem bind_ok_and {A B : Type} {P : Prop} {m : Result A} {k : A → Result B}
    {a : A} {b : B} (hm : m = Result.ok a) (hk : k a = Result.ok b ∧ P) :
    Aeneas.Std.bind m k = Result.ok b ∧ P :=
  ⟨by rw [hm, bind_ok]; exact hk.1, hk.2⟩

private theorem sourceBindInv {A B : Type} {P : A → Prop} {step : Result A} {next : A → Result B}
    {a : A} {b : B} {Q : Prop}
    (hStep : step = Result.ok a ∧ P a) (hNext : P a → next a = Result.ok b ∧ Q) :
    Aeneas.Std.bind step next = Result.ok b ∧ Q := by
  rw [hStep.1, bind_ok]; exact hNext hStep.2

/-- Replay `term.Terms.node` under `TermsFlatWF`, preserving `TermsFlatWF`, `u`, and `TermsPrefix`. -/
theorem term_node_flat_src {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.node t node).eval
      (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest)) :
    t.node node = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  have source := Leap.Host.Transfer.term.Terms.node_src pre.storeWF pre.levelsWF legal run
  obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec pre.storeWF source
  exact ⟨source, ⟨hspec.1, hu ▸ pre.levelsWF⟩, hu, termsPrefix_of_extend pre.storeWF hspec.1 hspec.2.1 hu⟩

/-- Replay `term.Terms.app` under `TermsFlatWF`, keeping `TermsFlatWF`, the universes and `TermsPrefix`. -/
theorem terms_app_flat_src {t : term.Terms} {f arg : U32}
    {out : U32 × term.Terms} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f arg).eval
      (Twin.Body.Kernel.term.Terms.app t f arg).entry q = .ok (out, rest)) :
    t.app f arg = .ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  have source := Leap.Host.Transfer.term.Terms.app_src pre.storeWF pre.levelsWF legal run
  obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec pre.storeWF source
  exact ⟨source, ⟨hspec.1, hu ▸ pre.levelsWF⟩, hu, termsPrefix_of_extend pre.storeWF hspec.1 hspec.2.1 hu⟩

/-- Replay `term.Terms.apps` under `TermsFlatWF`, preserving `TermsFlatWF`, unchanged `.u`, and `TermsPrefix`. -/
theorem terms_apps_flat_src
    {t : term.Terms} {f : U32} {args : Slice U32} {r : U32 × term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (ht : TermsFlatWF t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.apps t f args).eval
      (Twin.Body.Kernel.term.Terms.apps t f args).entry q = Result.ok (r, rest)) :
    t.apps f args = Result.ok r ∧
      TermsFlatWF r.2 ∧ r.2.u = t.u ∧ TermsPrefix t r.2 := by
  have source := Leap.Host.Transfer.term.Terms.apps_src ht.storeWF ht.levelsWF legal run
  obtain ⟨ht', hu, hpre⟩ := Leap.Host.Transfer.term.Terms.apps_preserve
    (Inv := TermsFlatWF) (Rel := fun a b => b.u = a.u ∧ TermsPrefix a b)
    (fun t => ⟨rfl, TermsPrefix.refl t⟩)
    (fun h1 h2 => ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩)
    (fun pre node => by
      obtain ⟨hu, hspec⟩ := Layered.Terms.terms_node_spec pre.storeWF node
      exact ⟨⟨hspec.1, hu ▸ pre.levelsWF⟩, hu, termsPrefix_of_extend pre.storeWF hspec.1 hspec.2.1 hu⟩)
    ht source
  exact ⟨source, ht', hu, hpre⟩

/-- Replay `term.Terms.constant` under `TermsFlatWF`, preserving `TermsFlatWF`, `u`, and `TermsPrefix`. -/
theorem term_constant_flat_src {t : term.Terms} {nm : U32} {us : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.constant t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant t nm us).entry q = Result.ok (out, rest)) :
    t.constant nm us = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.constant.eq_body] at run
  rw [term.Terms.constant.eq_def]
  obtain ⟨_, args, run⟩ := body_bind_lift_ok run
  rw [args, bind_ok]
  exact term_node_flat_src pre legal run

/-- Replay both verdicts of a named constant lookup, including mapped name and declaration reads. -/
theorem _root_.Leap.Host.Transfer.check.Checker.named_const_flat_src
    {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ck.en.env.names)
    (nameMap : ∀ fm, (alloc.sync.Arc.deref ck.en.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref ck.en.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (terms : TermStoreWF ck.en.t.scope) (levels : ArenaWF ck.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.named_const ck nm us).eval
      (Twin.Body.Kernel.check.Checker.named_const ck nm us).entry q = Result.ok (out, rest)) :
    ck.named_const nm us = Result.ok out ∧ TermsFlatWF out.2.en.t ∧ out.2.en.t.u = ck.en.t.u ∧
      EngineStepFrame ck.en out.2.en ∧ out.2.en.s = ck.en.s := by
  let pre : TermsFlatWF ck.en.t := ⟨terms, levels⟩
  rw [Twin.Body.Kernel.check.Checker.named_const.eq_body] at run
  rw [check.Checker.named_const.eq_def]
  obtain ⟨resolved, _, resolve, run⟩ := body_bind_ok run
  rw [synthetic.require_src (fun m get fm flat => by
    have eq : m = ck.en.env.name_map := (Result.ok_injective get).symm
    subst m
    exact nameMap fm flat) names legal resolve, bind_ok]
  cases resolved with
  | Err err =>
    cases Result.ok_injective (body_lift_ok run).1
    exact ⟨rfl, pre, rfl, ⟨rfl, rfl, TermsPrefix.refl _⟩, rfl⟩
  | Ok resolved =>
    dsimp only
    obtain ⟨_, preResolve⟩ := body_prefix _ _ resolve
    have legalResolve := allReplies_suffix (preResolve ▸ legal)
    obtain ⟨decl, _, lookup, run⟩ := body_bind_ok run
    rw [env.Environment.get_src decls names legalResolve lookup, bind_ok]
    cases decl with
    | Err err =>
      cases Result.ok_injective (body_lift_ok run).1
      exact ⟨rfl, pre, rfl, ⟨rfl, rfl, TermsPrefix.refl _⟩, rfl⟩
    | Ok decl =>
      dsimp only
      obtain ⟨_, preDecl⟩ := body_prefix _ _ lookup
      obtain ⟨⟨_, _⟩, _, constant, run⟩ := body_bind_ok run
      obtain ⟨source, post, universes, hPrefix⟩ :=
        term_constant_flat_src pre (allReplies_suffix (preDecl ▸ legalResolve)) constant
      rw [source, bind_ok]
      cases Result.ok_injective (body_lift_ok run).1
      exact ⟨rfl, post, universes, ⟨rfl, rfl, hPrefix⟩, rfl⟩

/-! ### `Storage.Insts.Leap_kernelScope_storeStore.intern` under `TermStoreWF` -/

theorem scope_intern_flat_src
    {s : scope_backend.Storage} {shape : scope_store.Shape}
    {out : Option U32 × scope_backend.Storage} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermStoreWF s) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).eval
      (Twin.Body.Kernel.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape).entry q =
        Result.ok (out, rest)) :
    scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern s shape = Result.ok out ∧
      TermStoreWF out.2 ∧ TermArenasExtend s out.2 := by
  have call := Leap.Host.Transfer.scope_backend.Storage.Insts.Leap_kernelScope_storeStore.intern_src
    pre legal run
  exact ⟨call, Leap.Host.Transfer.scope_intern_storeWF pre call⟩

/-! ### `Terms.abstract_range` and `Terms.abstract_free` under `TermsFlatWF` -/

private abbrev RangeMemoFlat :=
  std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global

private abbrev RangeArgs := term.Terms × U32 × (U32 × U32) × U32 × RangeMemoFlat
private abbrev RangeOutput := U32 × term.Terms × RangeMemoFlat
private abbrev RangeMember := MBody pureSignature Unit (fun _ => RangeArgs) (fun _ => RangeOutput) RangeOutput

private def abstractRangeSpec (o : Option InputId) (_ : Unit) (args : RangeArgs)
    (q : Cursor pureSignature) (out : RangeOutput) (rest : Cursor pureSignature) : Prop :=
  (∃ used, q = used ++ rest) ∧
    (TermsFlatWF args.1 → AllReplies (LegalReply pureClosures o) q →
      term.Terms.abstract_range.go args.1 args.2.1 args.2.2.1 args.2.2.2.1 args.2.2.2.2 = Result.ok out ∧
        TermsFlatWF out.2.1 ∧ out.2.1.u = args.1.u ∧ TermsPrefix args.1 out.2.1)

open Lean Meta Elab Term in
local elab "abstract_range_node% " mode:ident t:term:max e:term:max lo:term:max hi:term:max
    depth:term:max cache:term:max node:term:max : term => do
  let t ← elabTermEnsuringType t (mkConst ``term.Terms)
  let e ← elabTermEnsuringType e (mkConst ``U32)
  let lo ← elabTermEnsuringType lo (mkConst ``U32)
  let hi ← elabTermEnsuringType hi (mkConst ``U32)
  let depth ← elabTermEnsuringType depth (mkConst ``U32)
  let cache ← elabTermEnsuringType cache (mkConst ``RangeMemoFlat)
  let node ← elabTermEnsuringType node (mkConst ``scope_backend.NodeView)
  let bounds ← mkAppM ``Prod.mk #[lo, hi]
  let scope := mkApp (mkConst ``term.Terms.scope) t
  unless mode.getId == `twin || mode.getId == `source do
    throwErrorAt mode "expected twin or source"
  let twin := mode.getId == `twin
  let eqName := if twin then ``Twin.Body.Kernel.term.Terms.abstract_range.go.eq_body
    else ``term.Terms.abstract_range.go.eq_def
  let eqTerm := mkAppN (mkConst eqName) #[t, e, bounds, depth, cache]
  let some (_, _, body) := (← inferType eqTerm).eq? | throwError "expected the range recursion equation"
  let simplify (expr : Expr) : MetaM Expr := do
    let rules ← SimpTheorems.addDeclToUnfold {} ``Aeneas.Std.uncurry
    let ctx ← Simp.mkContext (simpTheorems := #[rules])
    return (← Meta.dsimp expr ctx).1.cleanupAnnotations.headBeta
  let body ← if twin then do
    unless body.isAppOf ``Body.mutual do throwError "expected the Twin range recursion"
    let args ← mkAppM ``Prod.mk #[depth, cache]
    let args ← mkAppM ``Prod.mk #[bounds, args]
    let args ← mkAppM ``Prod.mk #[e, args]
    let args ← mkAppM ``Prod.mk #[t, args]
    pure (mkApp2 body.getAppArgs[4]! (mkConst ``Unit.unit) args).headBeta
  else simplify body
  let advance (body value : Expr) : MetaM Expr := do
    let body := body.cleanupAnnotations.headBeta
    unless (if twin then body.isAppOf ``MBody.bind else body.isAppOf ``Aeneas.Std.bind || body.isAppOf ``Bind.bind) do
      throwError "expected a range bind, found {body.getAppFn}"
    return (mkApp body.appArg! value).cleanupAnnotations.headBeta
  let free ← advance body scope
  let freeBound ← mkFreshExprMVar (mkConst ``U32)
  let branch ← advance free freeBound
  let cacheMiss ← if branch.isAppOfArity ``ite 5 then pure branch.appArg! else do
    unless branch.isAppOfArity ``dite 5 && branch.appArg!.isLambda do
      throwError "expected the range free-bound conditional, found {branch.getAppFn}"
    let tail := branch.appArg!.bindingBody!
    if tail.hasLooseBVars then throwError "range cache lookup depends on the free-bound proof"
    pure tail
  let miss ← mkAppOptM ``Option.none #[some (mkConst ``U32)]
  let view ← simplify (← advance cacheMiss miss)
  let nodeStep ← advance view scope
  let result ← advance nodeStep node
  if result.hasExprMVar then throwError "the range node branch depends on the free-bound argument"
  return result

private noncomputable def abstractRangeNodeTwin (t : term.Terms) (e lo hi depth : U32)
    (cache : RangeMemoFlat) (node : scope_backend.NodeView) : RangeMember :=
  abstract_range_node% twin t e lo hi depth cache node

private noncomputable def abstractRangeNodeSource (t : term.Terms) (e lo hi depth : U32)
    (cache : RangeMemoFlat) (node : scope_backend.NodeView) : Result RangeOutput :=
  abstract_range_node% source t e lo hi depth cache node

set_option hygiene false in
local macro "rangeRecFlat" : tactic => `(tactic| (
  obtain ⟨⟨_, _, _⟩, _, call, run⟩ := bind_call_ok run
  have ⟨before, transfer⟩ := ih () _ _ _ _ call
  obtain ⟨_, preCall⟩ := before
  dsimp only at transfer
  have ⟨source, post, huStep, hpreStep⟩ := transfer pre legal
  refine bind_ok_and source ?_
  dsimp (config := { failIfUnchanged := false }) only [Aeneas.Std.uncurry_apply_pair]
  replace legal := allReplies_suffix (preCall ▸ legal)
  replace hpreAcc := TermsPrefix.trans hpreAcc hpreStep
  replace huAcc := huStep.trans huAcc
  clear pre
  have pre := post
  clear * - t run ih legal pre huAcc hpreAcc
))

set_option hygiene false in
local macro "rangeNodeFlat" : tactic => `(tactic| (
  obtain ⟨⟨_, _⟩, _, node, run⟩ := bind_body_ok run
  have ⟨source, post, huStep, hpreStep⟩ := term_node_flat_src pre legal node
  refine bind_ok_and source ?_
  dsimp (config := { failIfUnchanged := false }) only [Aeneas.Std.uncurry_apply_pair]
  have finish := (MBody.evalWith_lift_ok run).1
  refine ⟨finish, ?_⟩
  clear * - finish post huStep huAcc hpreAcc hpreStep
  obtain ⟨_, _, returned⟩ := bind_eq_ok finish
  cases Result.ok_injective returned
  exact ⟨post, huStep.trans huAcc, TermsPrefix.trans hpreAcc hpreStep⟩
))

private theorem abstractRange_let_proj_flat_src {t : term.Terms} {e lo hi depth : U32}
    {cache : RangeMemoFlat} {node : scope_backend.NodeView} {out : RangeOutput}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {calls : (_ : Unit) → RangeArgs → Core pureSignature RangeOutput}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (ih : ∀ i a q v m, calls i a q = Result.ok (v, m) → abstractRangeSpec o i a q v m)
    (run : (abstractRangeNodeTwin t e lo hi depth cache node).evalWith calls
      (abstractRangeNodeTwin t e lo hi depth cache node).entry q = Result.ok (out, rest))
    (hkind : (∃ a b c, node = .Let a b c) ∨ (∃ nm idx a, node = .Proj nm idx a)) :
    abstractRangeNodeSource t e lo hi depth cache node = Result.ok out ∧
      TermsFlatWF out.2.1 ∧ out.2.1.u = t.u ∧ TermsPrefix t out.2.1 := by
  have huAcc : t.u = t.u := rfl
  have hpreAcc : TermsPrefix t t := TermsPrefix.refl t
  rcases hkind with ⟨a, b, c, rfl⟩ | ⟨nm, idx, a, rfl⟩ <;>
    (unfold abstractRangeNodeTwin at run; unfold abstractRangeNodeSource; dsimp only at run ⊢)
  · rangeRecFlat
    rangeRecFlat
    obtain ⟨_, add, run⟩ := bind_lift_ok run
    obtain ⟨_, index, run⟩ := bind_lift_ok run
    refine bind_ok_and add ?_
    refine bind_ok_and index ?_
    rangeRecFlat
    rangeNodeFlat
  · rangeRecFlat
    rangeNodeFlat

private theorem abstractRange_node_flat_src {t : term.Terms} {e lo hi depth : U32}
    {cache : RangeMemoFlat} {node : scope_backend.NodeView} {out : RangeOutput}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {calls : (_ : Unit) → RangeArgs → Core pureSignature RangeOutput}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (ih : ∀ i a q v m, calls i a q = Result.ok (v, m) → abstractRangeSpec o i a q v m)
    (run : (abstractRangeNodeTwin t e lo hi depth cache node).evalWith calls
      (abstractRangeNodeTwin t e lo hi depth cache node).entry q = Result.ok (out, rest)) :
    abstractRangeNodeSource t e lo hi depth cache node = Result.ok out ∧
      TermsFlatWF out.2.1 ∧ out.2.1.u = t.u ∧ TermsPrefix t out.2.1 := by
  have huAcc : t.u = t.u := rfl
  have hpreAcc : TermsPrefix t t := TermsPrefix.refl t
  cases node with
  | Let a b c => exact abstractRange_let_proj_flat_src pre legal ih run (.inl ⟨a, b, c, rfl⟩)
  | Proj nm idx a => exact abstractRange_let_proj_flat_src pre legal ih run (.inr ⟨nm, idx, a, rfl⟩)
  | Bound _ | «Sort» _ | Const _ _ | Nat | Str =>
    unfold abstractRangeNodeTwin at run
    unfold abstractRangeNodeSource
    dsimp only at run ⊢
    have finish := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  | Free i =>
    unfold abstractRangeNodeTwin at run
    unfold abstractRangeNodeSource
    dsimp only at run ⊢
    by_cases eligible : i ≤ hi
    · rw [ite_eq_left eligible]
      replace run := (evalWith_dite_pos eligible).symm.trans run
      obtain ⟨_, offset, run⟩ := bind_lift_ok run
      obtain ⟨_, add, run⟩ := bind_lift_ok run
      obtain ⟨_, index, run⟩ := bind_lift_ok run
      refine bind_ok_and offset ?_
      refine bind_ok_and add ?_
      refine bind_ok_and index ?_
      rangeNodeFlat
    · rw [ite_eq_right eligible]
      have finish := (MBody.evalWith_lift_ok ((evalWith_dite_neg eligible).symm.trans run)).1
      cases Result.ok_injective finish
      exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  | App _ _ =>
    unfold abstractRangeNodeTwin at run
    unfold abstractRangeNodeSource
    dsimp only at run ⊢
    rangeRecFlat
    rangeRecFlat
    rangeNodeFlat
  | Lam _ _ | Pi _ _ =>
    unfold abstractRangeNodeTwin at run
    unfold abstractRangeNodeSource
    dsimp only at run ⊢
    rangeRecFlat
    obtain ⟨_, add, run⟩ := bind_lift_ok run
    obtain ⟨_, index, run⟩ := bind_lift_ok run
    refine bind_ok_and add ?_
    refine bind_ok_and index ?_
    rangeRecFlat
    rangeNodeFlat

/-- Replay `term.Terms.abstract_range.go` under direct term-store and level-arena invariants. -/
theorem _root_.Leap.Host.Transfer.term.Terms.abstract_range.go_src {t : term.Terms} {e : U32}
    {bounds : U32 × U32} {depth : U32}
    {cache : std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {out : U32 × term.Terms × std.collections.hash.map.HashMap (U32 × U32) U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).eval
      (Twin.Body.Kernel.term.Terms.abstract_range.go t e bounds depth cache).entry q = Result.ok (out, rest)) :
    term.Terms.abstract_range.go t e bounds depth cache = Result.ok out ∧
      TermsFlatWF out.2.1 ∧ out.2.1.u = t.u ∧ TermsPrefix t out.2.1 := by
  have pre : TermsFlatWF t := ⟨hstore, hlevels⟩
  rw [Twin.Body.Kernel.term.Terms.abstract_range.go.eq_body] at run
  refine (Body.mutual_spec (spec := abstractRangeSpec o) _ ?_ ()
    (t, e, bounds, depth, cache) q out rest run).2 pre legal
  clear * - o
  intro _ ⟨t, e, ⟨lo, hi⟩, depth, cache⟩ calls ih cursor out tail run
  refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
  intro pre legal
  dsimp only at run pre ⊢
  rw [term.Terms.abstract_range.go.eq_def]
  simp only [Aeneas.Std.uncurry_apply_pair]
  obtain ⟨s, derefRun, run⟩ := bind_lift_ok run
  have same : t.scope = s := Result.ok_injective derefRun
  subst s
  refine bind_ok_and derefRun ?_
  let wf := pre.storeWF
  obtain ⟨bound, _, free, run⟩ := bind_body_ok run
  refine bind_ok_and (Leap.Host.Transfer.scope_backend.Storage.free_at_flat_src wf.packed.base wf.free_bounds.base legal free) ?_
  obtain ⟨_, preFree⟩ := body_prefix _ _ free
  replace legal := allReplies_suffix (preFree ▸ legal)
  by_cases closed : bound ≤ lo
  · rw [ite_eq_left closed]
    have finish := (MBody.evalWith_lift_ok ((evalWith_dite_pos closed).symm.trans run)).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  rw [ite_eq_right closed]
  replace run := (evalWith_dite_neg closed).symm.trans run
  obtain ⟨hit, get, run⟩ := bind_lift_ok run
  refine bind_ok_and get ?_
  cases hit
  all_goals dsimp only at run ⊢
  case some _ =>
    have finish := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  case none =>
    obtain ⟨s, derefRun, run⟩ := bind_lift_ok run
    have same : t.scope = s := Result.ok_injective derefRun
    subst s
    refine bind_ok_and derefRun ?_
    obtain ⟨node, _, view, run⟩ := bind_body_ok run
    refine bind_ok_and (scope_backend.Storage.view_node_src wf.packed wf.extra legal view) ?_
    obtain ⟨_, preView⟩ := body_prefix _ _ view
    replace legal := allReplies_suffix (preView ▸ legal)
    exact abstractRange_node_flat_src pre legal ih run

/-- Replay `term.Terms.abstract_range` under direct term-store and level-arena invariants. -/
theorem _root_.Leap.Host.Transfer.term.Terms.abstract_range_src {t : term.Terms} {e lo hi : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (hstore : TermStoreWF t.scope) (hlevels : ArenaWF t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).eval
      (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).entry q = Result.ok (out, rest)) :
    t.abstract_range e lo hi = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.abstract_range.eq_body] at run
  rw [term.Terms.abstract_range.eq_def]
  obtain ⟨_, defaultRun, run⟩ := body_bind_lift_ok run
  rw [defaultRun, bind_ok]
  obtain ⟨⟨_, _, _⟩, _, go, run⟩ := body_bind_ok run
  have ⟨source, post, hu, hpre⟩ := Leap.Host.Transfer.term.Terms.abstract_range.go_src hstore hlevels legal go
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have finish := (body_lift_ok run).1
  cases Result.ok_injective finish
  exact ⟨rfl, post, hu, hpre⟩

/-- Replay `term.Terms.abstract_free` under `TermsFlatWF`. -/
theorem terms_abstract_free_flat_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).entry q = Result.ok (out, rest)) :
    t.abstract_free e var depth = Result.ok out ∧ TermsFlatWF out.2 ∧ out.2.u = t.u ∧ TermsPrefix t out.2 := by
  rw [Twin.Body.Kernel.term.Terms.abstract_free.eq_body] at run
  rw [term.Terms.abstract_free.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨bound, _, probe, run⟩ := body_bind_ok run
  rw [Leap.Host.Transfer.scope_backend.Storage.free_at_flat_src pre.storeWF.packed.base pre.storeWF.free_bounds.base legal probe, bind_ok]
  by_cases absent : bound ≤ var
  · rw [ite_eq_left absent]
    have finish := (body_lift_ok ((body_dite_pos absent).symm.trans run)).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  rw [ite_eq_right absent]
  replace run := (body_dite_neg absent).symm.trans run
  obtain ⟨_, before⟩ := body_prefix _ _ probe
  replace legal := allReplies_suffix (before ▸ legal)
  rw [Twin.Body.Kernel.term.scope_adapter.close.eq_body] at run
  rw [term.scope_adapter.close.eq_def]
  obtain ⟨⟨target, t1⟩, _, node, run⟩ := body_bind_ok run
  obtain ⟨hnode, ht1, hu1, hpre1⟩ := term_node_flat_src pre legal node
  simp only [hnode, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, before⟩ := body_prefix _ _ node
  replace legal := allReplies_suffix (before ▸ legal)
  obtain ⟨⟨resOpt, s2⟩, _, abstract, run⟩ := body_bind_ok run
  let Inv : scope_backend.Storage → Prop := fun s => TermStoreWF s ∧ TermArenasExtend t1.scope s
  obtain ⟨hclose, hs2, hext2⟩ := close_atom_of_intern_src (Inv := Inv)
    (fun s h => ⟨h.1.packed, h.1.extra, h.1.free_bounds⟩)
    (fun {s shape x q rest} hInv hleg hrun => by
      obtain ⟨hsrc, hwf', hext'⟩ := scope_intern_flat_src hInv.1 hleg hrun
      exact ⟨hsrc, hwf', TermArenasExtend.trans hInv.2 hext'⟩)
    (fun {s s' e0 target0 depth0 x0} hInv hsave => by
      unfold scope_backend.Storage.Insts.Leap_kernelScope_storeStore.save_abstract at hsave
      obtain ⟨_, _, hret⟩ := bind_eq_ok hsave
      cases Result.ok_injective hret
      exact ⟨{ hInv.1 with }, { hInv.2 with }⟩)
    ⟨ht1.storeWF, TermArenasExtend.refl _⟩ legal abstract
  simp only [hclose, bind_ok, Aeneas.Std.uncurry_apply_pair]
  have finish := (body_lift_ok run).1
  obtain ⟨idx, hidx, hret⟩ := bind_eq_ok finish
  cases Result.ok_injective hret
  have hpre2 : TermsPrefix t1 { t1 with scope := s2 } :=
    termsPrefix_of_extend ht1.storeWF hs2 hext2 rfl
  exact ⟨finish, ⟨hs2, ht1.levelsWF⟩, hu1, TermsPrefix.trans hpre1 hpre2⟩

/-! ### `check.Checker.local` and `check.Checker.bind` transfers -/

private theorem checker_free_flat_src {ck : check.Checker} {e out : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF ck.en.t.scope) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.free ck e).eval
      (Twin.Body.Kernel.check.Checker.free ck e).entry q = Result.ok (out, rest)) :
    ck.free e = Result.ok out := by
  rw [Twin.Body.Kernel.check.Checker.free.eq_body] at run
  rw [check.Checker.free.eq_def]
  obtain ⟨store, derefRun, run⟩ := body_bind_lift_ok run
  have storeEq : ck.en.t.scope = store := Result.ok_injective derefRun
  subst store
  rw [derefRun, bind_ok]
  obtain ⟨_, _, view, run⟩ := body_bind_ok run
  rw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
  exact (body_lift_ok run).1

-- Loop replay for consecutive free-variable check.
private theorem checker_consecutive_flat_src {ck : check.Checker} {vars : Slice U32}
    {out : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF ck.en.t.scope) (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.check.Checker.consecutive ck vars).eval
      (Twin.Body.Kernel.check.Checker.consecutive ck vars).entry q = Result.ok (out, rest)) :
    ck.consecutive vars = Result.ok out := by
  rw [Twin.Body.Kernel.check.Checker.consecutive.eq_body,
    Twin.Body.Kernel.check.Checker.consecutive_loop.eq_body] at run
  rw [check.Checker.consecutive.eq_def]
  let spec (_ : Unit) :
      check.Checker × Slice U32 × term.Terms × nbe.Store × alloc.vec.Vec U32 ×
        alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) × table.Table nbe.V ×
        table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known × limits.Config ×
        Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget ×
        nbe.reduction.Admission × Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
      Option U32 × Bool × Option nbe.Failure × Option inductive.Gadgets × Usize →
      Cursor pureSignature → Bool → Cursor pureSignature → Prop :=
    fun p cursor out _ =>
      let (self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known, config, string,
        eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
        trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, index) := p
      TermStoreWF t.scope → AllReplies (LegalReply pureClosures o) cursor →
        check.Checker.consecutive_loop self vs t st ps locals binders infer eval values scope unsafeFlag
          known config string eager native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure gadgets index = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (ck, vars, ck.en.t, ck.en.s, ck.en.params, ck.en.locals, ck.en.local_binders, ck.en.local_infer,
      ck.en.local_eval, ck.en.local_values, ck.en.scope, ck.en.unsafe_, ck.en.known, ck.en.config,
      ck.en.string_expansion_supported, ck.en.eager, ck.en.native, ck.en.wanted, ck.en.d, ck.en.depth,
      ck.en.depth_limit, ck.en.budget, ck.en.admission, ck.en.in_whnf, ck.en.first_trial_env,
      ck.en.trial_evals, ck.en.region_at, ck.en.region, ck.en.dropped_whnf_fps, ck.en.region_subst_keys,
      ck.en.closures, ck.en.probe, ck.en.aborted, ck.en.failure, ck.gadgets, 1#usize) q out rest run wf legal
  intro _ ⟨self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known, config, string,
    eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
    trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, index⟩ _ ih cursor out rest run wf legal
  dsimp only at run wf ⊢
  rw [check.Checker.consecutive_loop.eq_def]
  by_cases inRange : index < vs.len
  · rw [ite_eq_left inRange]
    replace run := (evalWith_dite_pos inRange).symm.trans run
    obtain ⟨_, latest, run⟩ := bind_lift_ok run
    rw [latest, bind_ok]
    obtain ⟨n, _, read, run⟩ := bind_body_ok run
    rw [checker_free_flat_src wf legal read, bind_ok]
    obtain ⟨_, preRead⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (preRead ▸ legal)
    obtain ⟨_, pred, run⟩ := bind_lift_ok run
    obtain ⟨_, previous, run⟩ := bind_lift_ok run
    rw [pred, bind_ok, previous, bind_ok]
    obtain ⟨_, _, read, run⟩ := bind_body_ok run
    rw [checker_free_flat_src wf legal read, bind_ok]
    obtain ⟨_, preRead⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (preRead ▸ legal)
    obtain ⟨n', successor, run⟩ := bind_lift_ok run
    rw [successor, bind_ok]
    by_cases different : (n != n') = true
    · rw [ite_eq_left different]
      exact (MBody.evalWith_lift_ok ((evalWith_dite_pos different).symm.trans run)).1
    rw [ite_eq_right different]
    replace run := (evalWith_dite_neg different).symm.trans run
    obtain ⟨next, increment, run⟩ := bind_lift_ok run
    rw [increment, bind_ok]
    exact ih () (self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known,
      config, string, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
      trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, next) _ _ _ (MBody.evalWith_call_ok run) wf legal
  · rw [ite_eq_right inRange]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg inRange).symm.trans run)).1

-- Loop replay over contiguous binder range.
start_proof checker_bind_loop0_flat_src
    {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32}
    {locals : alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)}
    {infer : table.Table nbe.V} {evCache : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)}
    {scope : U32} {unsafeFlag : Bool} {known : nbe.Known} {config : limits.Config} {strings : Option Bool} {eager : Bool}
    {native : nbe.Native} {wanted : Option U32} {diagnostic : U32} {depth : U32} {depthLimit : U32}
    {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf : Bool} {trial : U32}
    {trials : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {gadgets : Option inductive.Gadgets}
    {body : U32} {lam : Bool} {first last firstRaw lastRaw lo : U32}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).eval
      (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧
      TermsFlatWF out.1 ∧ out.1.u = t.u ∧ TermsPrefix t out.1 := by
  rw [Twin.Body.Kernel.check.Checker.bind_loop0.eq_body] at run
  let spec (_ : Unit) : (check.Checker × core.iter.adapters.rev.Rev (core.ops.range.Range U32) × term.Terms × env.Environment ×
      synthetic.Context × nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32
      × U32) × table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known × limits.Config ×
      Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
      Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
      Option U32 × Bool × Option nbe.Failure × Option
      inductive.Gadgets × U32 × Bool × U32 × U32 × U32 × U32 × U32) →
      Cursor pureSignature → term.Terms × U32 → Cursor pureSignature → Prop :=
    fun p cursor out tail =>
      let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) := p
      (∃ front, cursor = front ++ tail) ∧
        (TermsFlatWF t → AllReplies (LegalReply pureClosures owner) cursor →
          check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧
          TermsFlatWF out.1 ∧ out.1.u = t.u ∧ TermsPrefix t out.1)
  refine (Body.mutual_spec (spec := spec) _ ?_ ()
      (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) q out rest run).2 pre legal
  intro _ ⟨self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo⟩ callCore ih cursor out rest run
  refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
  intro pre legal
  dsimp only at run pre ⊢
  rw [check.Checker.bind_loop0.eq_def]
  obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next
  case none =>
    have finish := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
  case' some i =>
    obtain ⟨_, localsRun, run⟩ := bind_lift_ok run
    obtain ⟨_, cast, run⟩ := bind_lift_ok run
    obtain ⟨⟨ty, _⟩, index, run⟩ := bind_lift_ok run
    simp only [localsRun, cast, index, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨domainTerms, domain⟩, mid, openDomain, run⟩ := MBody.evalWith_bind_ok run
    have ⟨domainSource, opened, hu1, hpre1⟩ :
        (if i > lo then do
          let hi ← lift (U32.wrapping_sub i 1#u32)
          let (ty', t') ← t.abstract_range ty lo hi
          Result.ok (t', ty')
        else Result.ok (t, ty)) = Result.ok (domainTerms, domain) ∧
        TermsFlatWF domainTerms ∧ domainTerms.u = t.u ∧ TermsPrefix t domainTerms := by
      by_cases needsOpening : i > lo
      · rw [ite_eq_left needsOpening]
        replace openDomain := (evalWith_dite_pos needsOpening).symm.trans openDomain
        obtain ⟨_, upper, openDomain⟩ := bind_lift_ok openDomain
        rw [upper, bind_ok]
        obtain ⟨⟨_, _⟩, _, abstract, openDomain⟩ := bind_body_ok openDomain
        have ⟨source, post, hu, hpre⟩ :=
          Leap.Host.Transfer.term.Terms.abstract_range_src pre.storeWF pre.levelsWF legal abstract
        simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
        have finish := (MBody.evalWith_lift_ok openDomain).1
        cases Result.ok_injective finish
        exact ⟨rfl, post, hu, hpre⟩
      · rw [ite_eq_right needsOpening]
        have finish := (MBody.evalWith_lift_ok ((evalWith_dite_neg needsOpening).symm.trans openDomain)).1
        cases Result.ok_injective finish
        exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
    simp only [domainSource, bind_ok, Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, beforeDomain⟩ := member_prefix
      (fun i a q v m call => (ih i a q v m call).1) _ _ openDomain
    replace legal := allReplies_suffix (beforeDomain ▸ legal)
    clear * - ih run legal opened hu1 hpre1 self iter' ev ctx st params locals binders infer evCache values scope
      unsafeFlag known config strings eager native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure gadgets lam first last firstRaw lastRaw lo

finish_proof checker_bind_loop0_flat_src := by
  obtain ⟨_, shape, run⟩ := bind_lift_ok run
  rw [shape, bind_ok]
  obtain ⟨⟨nextBody, nextTerms⟩, _, node, run⟩ := bind_body_ok run
  have ⟨source, post, hu2, hpre2⟩ := term_node_flat_src opened legal node
  simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
  obtain ⟨_, beforeNode⟩ := body_prefix _ _ node
  have ⟨hrec, hwfRec, huRec, hpreRec⟩ :=
    (ih () (self, iter', nextTerms, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag,
      known, config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
      trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, nextBody, lam, first, last, firstRaw, lastRaw, lo) _ _ _
      (MBody.evalWith_call_ok run)).2 post (allReplies_suffix (beforeNode ▸ legal))
  exact ⟨hrec, hwfRec, huRec.trans (hu2.trans hu1), TermsPrefix.trans (TermsPrefix.trans hpre1 hpre2) hpreRec⟩

theorem checker_bind_loop0_src
    {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32}
    {locals : alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)}
    {infer : table.Table nbe.V} {evCache : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)}
    {scope : U32} {unsafeFlag : Bool} {known : nbe.Known} {config : limits.Config} {strings : Option Bool} {eager : Bool}
    {native : nbe.Native} {wanted : Option U32} {diagnostic : U32} {depth : U32} {depthLimit : U32}
    {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf : Bool} {trial : U32}
    {trials : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {gadgets : Option inductive.Gadgets}
    {body : U32} {lam : Bool} {first last firstRaw lastRaw lo : U32}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).eval
      (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo = Result.ok out :=
  (checker_bind_loop0_flat_src pre legal run).1

-- Loop replay over arbitrary binder slice.
private theorem checker_bind_loop1_flat_src
    {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32}
    {locals : alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)}
    {infer : table.Table nbe.V} {evCache : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)}
    {scope : U32} {unsafeFlag : Bool} {known : nbe.Known} {config : limits.Config} {strings : Option Bool} {eager : Bool}
    {native : nbe.Native} {wanted : Option U32} {diagnostic : U32} {depth : U32} {depthLimit : U32}
    {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf : Bool} {trial : U32}
    {trials : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {body : U32} {lam : Bool}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermsFlatWF t) (legal : AllReplies (LegalReply pureClosures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        body lam).eval
      (Twin.Body.Kernel.check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        body lam).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        body lam = Result.ok out ∧ TermsFlatWF out.1 ∧ out.1.u = t.u ∧ TermsPrefix t out.1 := by
  rw [Twin.Body.Kernel.check.Checker.bind_loop1.eq_body] at run
  let spec (_ : Unit) : (check.Checker × core.iter.adapters.rev.Rev (core.slice.iter.Iter U32) × term.Terms × env.Environment ×
      synthetic.Context × nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32
      × U32) × table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known × limits.Config ×
      Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
      Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation ×
      Usize × Option nbe.region.RegionFrame ×
      std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global ×
      std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global ×
      Option U32 × Bool × Option nbe.Failure × U32 × Bool) →
      Cursor pureSignature → term.Terms × U32 → Cursor pureSignature → Prop :=
    fun p cursor out tail =>
      let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials, threshold, region, fps, keys, closures, probe, aborted, failure, body, lam) := p
      (∃ front, cursor = front ++ tail) ∧
        (TermsFlatWF t → AllReplies (LegalReply pureClosures owner) cursor →
          check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        body lam = Result.ok out ∧ TermsFlatWF out.1 ∧ out.1.u = t.u ∧ TermsPrefix t out.1)
  exact (Body.mutual_spec (spec := spec) _ (by
    intro _ ⟨self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials, threshold, region, fps, keys, closures, probe, aborted, failure, body, lam⟩ callCore ih cursor out rest run
    refine ⟨member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run, ?_⟩
    intro pre legal
    dsimp only at run pre ⊢
    rw [check.Checker.bind_loop1.eq_def]
    obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_lift_ok run
    rw [pop, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    cases next with
    | none =>
      have finish := (MBody.evalWith_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, pre, rfl, TermsPrefix.refl _⟩
    | some e =>
      dsimp only at run ⊢
      obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
      have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
      subst store
      rw [derefRun, bind_ok]
      obtain ⟨view, _, inspect, run⟩ := bind_body_ok run
      erw [scope_backend.Storage.view_node_src pre.storeWF.packed pre.storeWF.extra legal inspect, bind_ok]
      obtain ⟨_, preInspect⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (preInspect ▸ legal)
      cases view <;> dsimp only at run ⊢
      all_goals try (have failed := (MBody.evalWith_lift_ok run).1; simp [fail] at failed)
      obtain ⟨⟨body1, t1⟩, _, absRun, run⟩ := bind_body_ok run
      obtain ⟨habs, ht1, hu1, hpre1⟩ := terms_abstract_free_flat_src pre legal absRun
      simp only [habs, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, preAbs⟩ := body_prefix _ _ absRun
      replace legal := allReplies_suffix (preAbs ▸ legal)
      obtain ⟨_, localsRun, run⟩ := bind_lift_ok run
      obtain ⟨_, cast, run⟩ := bind_lift_ok run
      obtain ⟨⟨ty, _⟩, index, run⟩ := bind_lift_ok run
      obtain ⟨_, shape, run⟩ := bind_lift_ok run
      simp only [localsRun, cast, index, shape, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨⟨nextBody, nextTerms⟩, _, nodeRun, run⟩ := bind_body_ok run
      obtain ⟨hnode, ht2, hu2, hpre2⟩ := term_node_flat_src ht1 legal nodeRun
      simp only [hnode, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, preNode⟩ := body_prefix _ _ nodeRun
      have ⟨hrec, hwfRec, huRec, hpreRec⟩ :=
        (ih () (self, iter', nextTerms, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag,
        known, config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
        trials, threshold, region, fps, keys, closures, probe, aborted, failure, nextBody, lam) _ _ _ (MBody.evalWith_call_ok run)).2 ht2
        (allReplies_suffix (preNode ▸ legal))
      exact ⟨hrec, hwfRec, huRec.trans (hu2.trans hu1), TermsPrefix.trans (TermsPrefix.trans hpre1 hpre2) hpreRec⟩) ()
      (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials, threshold, region, fps, keys, closures, probe, aborted, failure, body, lam) q out rest run).2 pre legal

/-- Row-T transfer for `check.Checker.local` under `EvalTransferWF`. -/
theorem checker_local_transfer : CheckerLocalTransferSpec := by
  intro own used ck ck' ty val binder out hwf hleg hrun
  rw [Twin.Body.Kernel.check.Checker.local.eq_body] at hrun
  rw [check.Checker.local.eq_def]
  obtain ⟨⟨i, e⟩, hpush, hrun⟩ := body_bind_lift_ok hrun
  rw [hpush, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair] at hrun ⊢
  -- `push_local` preserves `t`, `env`, `context`, and `s`
  have hpushFields : e.t = ck.en.t ∧ e.env = ck.en.env ∧ e.context = ck.en.context ∧ e.s = ck.en.s := by
    unfold nbe.Engine.push_local at hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hwfE : EvalTransferWF e :=
    { storeWF := hpushFields.1 ▸ hwf.storeWF
      termLevelsWF := hpushFields.1 ▸ hwf.termLevelsWF
      termLevelMapFlat := hpushFields.1 ▸ hwf.termLevelMapFlat
      namesWF := hpushFields.2.1 ▸ hwf.namesWF
      declsFlat := hpushFields.2.1 ▸ hwf.declsFlat
      nameMapFlat := hpushFields.2.1 ▸ hwf.nameMapFlat
      storeLevelsWF := hpushFields.2.2.2 ▸ hwf.storeLevelsWF
      storeLevelMapFlat := hpushFields.2.2.2 ▸ hwf.storeLevelMapFlat }
  cases binder with
  | none =>
    dsimp only at hrun ⊢
    obtain ⟨⟨i1, t'⟩, _, hnode, hrun⟩ := body_bind_ok hrun
    obtain ⟨hnsrc, ht', hu', hpre'⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwfE) hleg hnode
    rw [hnsrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun ⊢
    have hf := (body_lift_ok hrun).1
    cases Result.ok_injective hf
    exact ⟨rfl, hwfE.withTerms ht' hu', ⟨hpushFields.2.1, hpushFields.2.2.1, hpushFields.1 ▸ hpre'⟩⟩
  | some binder1 =>
    dsimp only at hrun ⊢
    obtain ⟨v, hv, hrun⟩ := body_bind_lift_ok hrun
    rw [hv, bind_ok]
    obtain ⟨⟨i1, t'⟩, _, hnode, hrun⟩ := body_bind_ok hrun
    obtain ⟨hnsrc, ht', hu', hpre'⟩ := term_node_flat_src (TermsFlatWF.of_evalTransferWF hwfE) hleg hnode
    rw [hnsrc, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair] at hrun ⊢
    have hf := (body_lift_ok hrun).1
    cases Result.ok_injective hf
    exact ⟨rfl,
      { storeWF := ht'.storeWF
        termLevelsWF := ht'.levelsWF
        termLevelMapFlat := hu' ▸ hwfE.termLevelMapFlat
        namesWF := hwfE.namesWF
        declsFlat := hwfE.declsFlat
        nameMapFlat := hwfE.nameMapFlat
        storeLevelsWF := hwfE.storeLevelsWF
        storeLevelMapFlat := hwfE.storeLevelMapFlat },
      ⟨hpushFields.2.1, hpushFields.2.2.1, hpushFields.1 ▸ hpre'⟩⟩

private def FlatBindChoiceOK (ck : check.Checker) :
    Sum Unit (U32 × check.Checker) → Prop
  | .inl _ => True
  | .inr (_, ck') => EvalTransferWF ck'.en ∧ EngineStepFrame ck.en ck'.en

/-- Row-T transfer for `check.Checker.bind` under `EvalTransferWF`. -/
theorem checker_bind_transfer : CheckerBindTransferSpec := by
  intro own used ck ck' vars body lam out hwf hleg hrun
  have pre : TermsFlatWF ck.en.t := TermsFlatWF.of_evalTransferWF hwf
  rw [Twin.Body.Kernel.check.Checker.bind.eq_body] at hrun
  rw [check.Checker.bind.eq_def]
  obtain ⟨first, getFirst, hrun⟩ := body_bind_lift_ok hrun
  obtain ⟨last, getLast, hrun⟩ := body_bind_lift_ok hrun
  rw [getFirst, bind_ok, getLast, bind_ok]
  obtain ⟨choice, _, select, hrun⟩ := body_bind_ok hrun
  obtain ⟨_, preSelect⟩ := body_prefix _ _ select
  refine sourceBindInv (a := choice) (P := FlatBindChoiceOK ck) ?_ ?_
  · cases first with
    | none =>
      have finish := (body_lift_ok select).1
      cases Result.ok_injective finish
      exact ⟨rfl, trivial⟩
    | some first =>
      dsimp only at select ⊢
      obtain ⟨fast, _, build, wrap⟩ := body_bind_ok select
      refine sourceBindInv (a := fast) (P := FlatBindChoiceOK ck) ?_ ?_
      · cases last with
        | none =>
          have finish := (body_lift_ok build).1
          cases Result.ok_injective finish
          exact ⟨rfl, trivial⟩
        | some last =>
          dsimp only at build ⊢
          obtain ⟨yes, _, test, build⟩ := body_bind_ok build
          rw [checker_consecutive_flat_src pre.storeWF hleg test, bind_ok]
          by_cases contiguous : yes = true
          · rw [ite_eq_left contiguous]
            replace build := (body_dite_pos contiguous).symm.trans build
            obtain ⟨_, before⟩ := body_prefix _ _ test
            replace hleg := allReplies_suffix (before ▸ hleg)
            obtain ⟨_, _, read, build⟩ := body_bind_ok build
            rw [checker_free_flat_src pre.storeWF hleg read, bind_ok]
            obtain ⟨_, before⟩ := body_prefix _ _ read
            replace hleg := allReplies_suffix (before ▸ hleg)
            obtain ⟨_, _, read, build⟩ := body_bind_ok build
            rw [checker_free_flat_src pre.storeWF hleg read, bind_ok]
            obtain ⟨_, before⟩ := body_prefix _ _ read
            replace hleg := allReplies_suffix (before ▸ hleg)
            obtain ⟨⟨_, _⟩, _, abstractRange, build⟩ := body_bind_ok build
            have ⟨source, opened, hu1, hpre1⟩ :=
              Leap.Host.Transfer.term.Terms.abstract_range_src pre.storeWF pre.levelsWF hleg abstractRange
            simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
            obtain ⟨_, before⟩ := body_prefix _ _ abstractRange
            replace hleg := allReplies_suffix (before ▸ hleg)
            iterate 3
              obtain ⟨_, lifted, build⟩ := body_bind_lift_ok build
              rw [lifted, bind_ok]
            obtain ⟨⟨tFin, resFin⟩, _, runLoop, build⟩ := body_bind_ok build
            have ⟨source, post, hu2, hpre2⟩ := checker_bind_loop0_flat_src opened hleg runLoop
            simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
            have finish := (body_lift_ok build).1
            cases Result.ok_injective finish
            exact ⟨rfl, hwf.withTerms post (hu2.trans hu1), ⟨rfl, rfl, TermsPrefix.trans hpre1 hpre2⟩⟩
          · rw [ite_eq_right contiguous]
            have finish := (body_lift_ok ((body_dite_neg contiguous).symm.trans build)).1
            cases Result.ok_injective finish
            exact ⟨rfl, trivial⟩
      · intro buildOK
        cases fast <;> dsimp only at wrap ⊢
        all_goals
          have finish := (body_lift_ok wrap).1
          cases Result.ok_injective finish
          exact ⟨rfl, buildOK⟩
  · intro choiceOK
    cases choice with
    | inr ready =>
      have finish := (body_lift_ok hrun).1
      cases Result.ok_injective finish
      exact ⟨rfl, choiceOK⟩
    | inl empty =>
      dsimp only at hrun ⊢
      have hleg := allReplies_suffix (preSelect ▸ hleg)
      iterate 2
        obtain ⟨_, lifted, hrun⟩ := body_bind_lift_ok hrun
        rw [lifted, bind_ok]
      obtain ⟨⟨tFin, resFin⟩, _, runLoop, hrun⟩ := body_bind_ok hrun
      have ⟨source, post, hu, hpre⟩ := checker_bind_loop1_flat_src pre hleg runLoop
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      have finish := (body_lift_ok hrun).1
      cases Result.ok_injective finish
      exact ⟨rfl, hwf.withTerms post hu, ⟨rfl, rfl, hpre⟩⟩

end Layered.Stateful.EvalPollSim
