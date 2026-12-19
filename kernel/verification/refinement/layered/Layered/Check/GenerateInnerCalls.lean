import Layered.Check.PackageVerdicts
import Layered.Check.FreshEngine
import Layered.Check.Iter
import Model.ProofParts

/-! # Context and store selection at the checker binds of inductive generation -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Layered.Nbe.Physical
namespace Layered.Check

/-- A stage's context read and store selection: `stage_store` (`parse.rs`) at the entry input's context, from
the checking store handed to the stage. -/
structure PackageCapture (entry : parse.Input) (checks : nbe.Store) where
  ctx : synthetic.Context
  selected : nbe.Store
  rest : nbe.Store
  capture : parse.views.Input.context entry = Result.ok ctx
  selectStore : parse.Input.stage_store entry checks ctx = Result.ok (selected, rest)

/-- The captured context is the entry input's context. -/
theorem PackageCapture.ctx_eq {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks) :
    p.ctx = entry.context :=
  input_context_eq p.capture

/-- The selected store is justified at a checker over the entry's terms and environment at the captured context. -/
theorem PackageCapture.checker_native {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    {ck : check.Checker} (cache : KnownResolutions entry.env entry.context entry.context.known)
    (holder : HolderOK entry.t entry.env checks.verdict_known checks.native)
    (base : HolderOK entry.t entry.env entry.base_verdicts.1 entry.base_verdicts.2)
    (ht : ck.en.t = entry.t) (he : ck.en.env = entry.env) (hc : ck.en.context = p.ctx) :
    VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native ∧
    NativeOK (engineWorld ck.en) ⟨p.selected, entry.env⟩ := by
  have res : KnownResolutions entry.env p.ctx p.ctx.known := by
    rw [p.ctx_eq]
    exact cache
  obtain ⟨_, _, _, _, _, valid, _⟩ := stage_store_frame res holder base p.selectStore
  have v : VerdictsOK ck.en.t ck.en.env ck.en.context p.selected.native := by
    rw [ht, he, hc]
    exact valid
  exact ⟨v, v.nativeOK_for⟩

/-- At an input with a clean cache, the live environment invariant holds at the captured context, over any terms. -/
theorem PackageCapture.envCtx {entry : parse.Input} {checks : nbe.Store} (p : PackageCapture entry checks)
    (cache : CachedContextOK entry) (names : NameMapTotal entry.env) (route : SpellingRouteTotal entry) :
    ∀ (t' : term.Terms) (rows' : U32 → Option env.Decl),
      EnvOK t' entry.env synthetic.Context.LIVE rows' → EnvOK t' entry.env p.ctx rows' :=
  fun _ _ live => input_context_envOK live cache names route p.capture

/-- The locals a checker saves before handing back its parts are the engine's locals. -/
theorem saved_locals_eq {en : nbe.Engine} {s : Slice (U32 × Option U32)} {sl : alloc.vec.Vec (U32 × Option U32)}
    (hs : nbe.Engine.impl.locals en = Result.ok s)
    (hsl : alloc.slice.Slice.to_vec (BuiltinClone (U32 × Option U32)) s = Result.ok sl) : sl = en.locals := by
  unfold nbe.Engine.impl.locals at hs
  cases Result.ok_injective hs
  have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) (alloc.vec.Vec.deref en.locals)
    (fun _ _ => rfl)
  rw [hsl, WP.spec_ok] at hsp
  exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using (congrArg Slice.val hsp).symm)

open scoped Model.ProofParts

start_proof generate_inner_calls_parts {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names decls recursive reflexive result indexLevels}
    (run : inductive.generate_inner inp cfg checks inds ctors names =
      Result.ok (.Ok (decls, recursive, reflexive, result, indexLevels), out, checksOut)) :
    ∃ t i ps levels formerParams local1 binders1 local2 binders2 formCtorNames shapes onlyProp
      k recPs elim, ∃ p1 : PackageCapture { inp with t } checks, ∃ ck1 end1 t2 checks1 before2,
      ∃ p2 : PackageCapture before2 checks1, ∃ ck2 end2 t4 checks2 before3,
      ∃ p3 : PackageCapture { before2 with t := t4 } checks2,
      ∃ ck3 end3 t6 checks3 t7 e7, ∃ p4 : PackageCapture { before3 with t := t7, env := e7 } checks3,
      ∃ ck4 end4 t9 checks4 depCtx known without declared checked rulesChecks,
      Slice.index_usize inds 0#usize = Result.ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      local2 = end2.en.locals ∧ binders2 = end2.en.local_binders ∧
      term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = Result.ok (levels, t) ∧
      check.Checker.with_safety cfg t inp.env p1.ctx p1.selected ps i.d.unsafe_ = Result.ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), end1, formerParams) ∧
      check.Checker.into_parts end1 = Result.ok (t2, checks1) ∧
      inductive.has_recursive_ctor t2 inp.env ctors (alloc.vec.Vec.deref formCtorNames) = Result.ok recursive ∧
      inductive.declare_checked_inductives { inp with t := t2 } inds ctors (alloc.vec.Vec.deref formCtorNames)
        recursive result (alloc.vec.Vec.deref indexLevels) = Result.ok (.Ok (), before2) ∧
      check.Checker.continuing cfg before2.t before2.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 =
        Result.ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result (alloc.vec.Vec.deref formCtorNames) .Positive = Result.ok (.Ok (reflexive, shapes), end2) ∧
      check.Checker.into_parts end2 = Result.ok (t4, checks2) ∧
      check.Checker.continuing cfg t4 before2.env p3.ctx p3.selected ps i.d.unsafe_ local2 binders2 =
        Result.ok ck3 ∧
      inductive.eliminates_only_into_prop ck3 inds ctors (alloc.vec.Vec.deref formerParams) result =
        Result.ok (.Ok onlyProp, end3) ∧
      (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq end3.en.t result 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let ctor ← Slice.index_usize ctors 0#usize
              Result.ok (end3, decide (ctor.fields = 0#usize))
            else Result.ok (end3, false)
          else Result.ok (end3, false)
        else Result.ok (end3, false)) = Result.ok (end3, k) ∧
      check.Checker.into_parts end3 = Result.ok (t6, checks3) ∧
      inductive.declare_constructors { before2 with t := t6 } ctors i.params = Result.ok (.Ok (), before3) ∧
      (if onlyProp then Result.ok (before3.t, before3.env, ps, 0#u32) else do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recPs, elim) ∧
      check.Checker.with_safety cfg t7 e7 p4.ctx p4.selected recPs i.d.unsafe_ = Result.ok ck4 ∧
      inductive.recursor_declarations ck4 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, end4) ∧
      check.Checker.into_parts end4 = Result.ok (t9, checks4) ∧
      parse.views.Input.context { before3 with t := t9, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := t9, env := e7 } known inds ctors (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := t9, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared cfg checks4 (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut) := by
  unfold inductive.generate_inner at run
  simp only [lift, alloc.sync.Arc.deref, bind_ok, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default] at run
  obtain ⟨table, collectEq, run⟩ := bind_eq_ok run
  obtain ⟨i, at0, run⟩ := bind_eq_ok run
  simp only [at0, bind_ok] at run
  obtain ⟨ps, clone0, run⟩ := bind_eq_ok run
  obtain ⟨⟨levels, t⟩, paramsEq, run⟩ := bind_eq_ok run
  obtain ⟨ctx1, capEq1, run⟩ := bind_eq_ok run
  obtain ⟨⟨store1, take1⟩, sel1, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms1, empty1⟩, termsEq1, run⟩ := bind_eq_ok run
  have termsSame1 := take_terms termsEq1
  subst terms1
  obtain ⟨vp1, clone1, run⟩ := bind_eq_ok run
  obtain ⟨ck1, open1, run⟩ := bind_eq_ok run
  obtain ⟨⟨r1, end1, params⟩, formers, run⟩ := bind_eq_ok run
  obtain ⟨ls, lsEq1, run⟩ := bind_eq_ok run
  obtain ⟨local1, localEq1, run⟩ := bind_eq_ok run
  obtain ⟨bs1, bsEq1, run⟩ := bind_eq_ok run
  obtain ⟨⟨t2, checks1⟩, partsEq1, run⟩ := bind_eq_ok run
  obtain ⟨v, hOk⟩ : ∃ value, r1 = .Ok value := by
    cases r1 with
    | Err err => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok value => exact ⟨value, rfl⟩
  subst r1
  rcases v with ⟨res, ils⟩
  dsimp only at run
  obtain ⟨rec, recursiveEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨d2, before2⟩, declare2, run⟩ := bind_eq_ok run
  cases d2
  case Err => cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨ctx2, capEq2, run⟩ := bind_eq_ok run
  obtain ⟨⟨store2, take2⟩, sel2, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms2, empty2⟩, termsEq2, run⟩ := bind_eq_ok run
  have termsSame2 := take_terms termsEq2
  subst terms2
  obtain ⟨vp2, clone2, run⟩ := bind_eq_ok run
  obtain ⟨ck2, open2, run⟩ := bind_eq_ok run
  obtain ⟨⟨r2, end2⟩, ctorsEq, run⟩ := bind_eq_ok run
  obtain ⟨ls2, lsEq2, run⟩ := bind_eq_ok run
  obtain ⟨local2, localEq2, run⟩ := bind_eq_ok run
  obtain ⟨bs2, bsEq2, run⟩ := bind_eq_ok run
  obtain ⟨⟨t4, checks2⟩, partsEq2, run⟩ := bind_eq_ok run
  obtain ⟨v, hOk⟩ : ∃ value, r2 = .Ok value := by
    cases r2 with
    | Err err => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok value => exact ⟨value, rfl⟩
  subst r2
  rcases v with ⟨refl, shapes⟩
  dsimp only at run
  clear * - inp out checks checksOut inds ctors names decls recursive reflexive result indexLevels run table collectEq i at0 ps clone0 levels t paramsEq ctx1 store1 take1 capEq1 sel1 clone1 ck1 open1 end1 params formers ls lsEq1 local1 localEq1 bs1 bsEq1 t2 checks1 partsEq1 rec recursiveEq before2 declare2 ctx2 store2 take2 capEq2 sel2 clone2 ck2 open2 end2 ctorsEq ls2 lsEq2 local2 localEq2 bs2 bsEq2 t4 checks2 partsEq2 refl shapes

resume_proof generate_inner_calls_parts := by
  obtain ⟨ctx3, capEq3, run⟩ := bind_eq_ok run
  obtain ⟨⟨store3, take3⟩, sel3, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms3, empty3⟩, termsEq3, run⟩ := bind_eq_ok run
  have termsSame3 := take_terms termsEq3
  subst terms3
  obtain ⟨vp3, clone3, run⟩ := bind_eq_ok run
  obtain ⟨ck3, open3, run⟩ := bind_eq_ok run
  obtain ⟨⟨r3, end3⟩, elimProp, run⟩ := bind_eq_ok run
  obtain ⟨⟨post3, k⟩, flag, run⟩ := bind_eq_ok run
  have peer : post3 = end3 := by
    split at flag
    · obtain ⟨b, _, flag⟩ := bind_eq_ok flag
      split at flag
      · split at flag
        · obtain ⟨c, _, flag⟩ := bind_eq_ok flag
          exact (Prod.mk.inj (Result.ok_injective flag)).1.symm
        · exact (Prod.mk.inj (Result.ok_injective flag)).1.symm
      · exact (Prod.mk.inj (Result.ok_injective flag)).1.symm
    · exact (Prod.mk.inj (Result.ok_injective flag)).1.symm
  subst post3
  obtain ⟨⟨t6, checks3⟩, partsEq3, run⟩ := bind_eq_ok run
  obtain ⟨prop, hOk⟩ : ∃ value, r3 = .Ok value := by
    cases r3 with
    | Err err => cases (Prod.mk.inj (Result.ok_injective run)).1
    | Ok value => exact ⟨value, rfl⟩
  subst r3
  obtain ⟨⟨d3, before3⟩, declare3, run⟩ := bind_eq_ok run
  cases d3
  case Err => cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨rp0, cloneRps, run⟩ := bind_eq_ok run
  obtain ⟨⟨input7, rps, elim⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨t7, e7, rfl, branch⟩ : ∃ t7 e7, input7 = { before3 with t := t7, env := e7 } ∧
      (if prop then Result.ok (before3.t, before3.env, rp0, 0#u32) else do
        let (n, e) ← inductive.fresh_universe before3.env ps.deref
        let recps ← alloc.vec.Vec.insert rp0 0#usize n
        let (level, t) ← term.Terms.level before3.t (.Param n)
        Result.ok (t, e, recps, level)) = Result.ok (t7, e7, rps, elim) := by
    split at step
    · rename_i h
      cases Result.ok_injective step
      exact ⟨_, _, rfl, by rw [ite_eq_left h]⟩
    · rename_i h
      obtain ⟨⟨n, e⟩, fresh, step⟩ := bind_eq_ok step
      obtain ⟨ps', ins, step⟩ := bind_eq_ok step
      obtain ⟨⟨level, t'⟩, lvl, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
      refine ⟨t', e, rfl, ?_⟩
      rw [ite_eq_right h, fresh, bind_ok]
      change Aeneas.Std.bind (alloc.vec.Vec.insert rp0 0#usize n) (fun ps' =>
        Aeneas.Std.bind (term.Terms.level before3.t (.Param n)) (fun lt =>
          Result.ok (lt.2, e, ps', lt.1))) = _
      rw [ins, bind_ok, lvl, bind_ok]
  obtain ⟨ctx4, capEq4, run⟩ := bind_eq_ok run
  obtain ⟨⟨store4, take4⟩, sel4, run⟩ := bind_eq_ok run
  obtain ⟨⟨terms4, empty4⟩, termsEq4, run⟩ := bind_eq_ok run
  have termsSame4 := take_terms termsEq4
  subst terms4
  obtain ⟨vp4, clone4, run⟩ := bind_eq_ok run
  clear * - inp out checks checksOut inds ctors names decls recursive reflexive result indexLevels run table collectEq i at0 ps clone0 levels t paramsEq ctx1 store1 take1 capEq1 sel1 clone1 ck1 open1 end1 params formers ls lsEq1 local1 localEq1 bs1 bsEq1 t2 checks1 partsEq1 rec recursiveEq before2 declare2 ctx2 store2 take2 capEq2 sel2 clone2 ck2 open2 end2 ctorsEq ls2 lsEq2 local2 localEq2 bs2 bsEq2 t4 checks2 partsEq2 refl shapes before3 declare3 ctx3 store3 take3 capEq3 sel3 clone3 ck3 open3 end3 prop elimProp k flag t6 checks3 partsEq3 cloneRps t7 e7 rps elim branch ctx4 store4 take4 capEq4 sel4 vp4 clone4

finish_proof generate_inner_calls_parts := by
  obtain ⟨ck4, open4, run⟩ := bind_eq_ok run
  obtain ⟨⟨r4, end4⟩, recs, run⟩ := bind_eq_ok run
  obtain ⟨⟨t9, checks4⟩, partsEq4, run⟩ := bind_eq_ok run
  cases r4 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok ds =>
  obtain ⟨depCtx, depCapture, run⟩ := bind_eq_ok run
  obtain ⟨known, key, run⟩ := bind_eq_ok run
  obtain ⟨dep, deps, run⟩ := bind_eq_ok run
  cases dep with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨without, withoutEq, run⟩ := bind_eq_ok run
  obtain ⟨⟨d, declared⟩, declareD, run⟩ := bind_eq_ok run
  cases d with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨⟨cr, checked, rulesChecks⟩, checkD, run⟩ := bind_eq_ok run
  cases cr with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  obtain ⟨⟨last, finalChecks⟩, install, run⟩ := bind_eq_ok run
  obtain ⟨ret, tail⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj tail
  have fields := core.result.Result.Ok.inj ret
  simp only [Prod.mk.injEq] at fields
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := fields
  rw [vec_clone_ok (fun _ => rfl) rps] at clone4
  cases Result.ok_injective clone4
  rw [vec_clone_ok (fun _ => rfl) ps] at clone1 clone2 clone3 cloneRps
  cases Result.ok_injective clone1
  cases Result.ok_injective clone2
  cases Result.ok_injective clone3
  cases Result.ok_injective cloneRps
  rw [vec_clone_ok (fun _ => rfl) i.d.params] at clone0
  rw [vec_clone_ok (fun _ => rfl) end1.en.local_binders] at bsEq1
  rw [vec_clone_ok (fun _ => rfl) end2.en.local_binders] at bsEq2
  have namesEq : table.val = inds.val.map (·.d.name) := by
    unfold core.iter.traits.iterator.Iterator.collect.default core.iter.traits.collect.FromIteratorVec
      alloc.vec.FromIteratorVec.from_iter at collectEq
    simp only [core.iter.traits.collect.IntoIterator.Blanket.into_iter, bind_ok] at collectEq
    obtain ⟨l, hl, collectEq⟩ := bind_eq_ok collectEq
    have hl' := iterToList_spec (map_pops
      (f := inductive.generate_inner.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndU32) slice_pops
      (g := fun _ (x : inductive.Ind) => x.d.name)
      (fun _ _ _ _ hc => ⟨(Prod.mk.inj (Result.ok_injective hc)).1.symm,
        (Prod.mk.inj (Result.ok_injective hc)).2.symm⟩)) _ _ _ hl
    split at collectEq
    · cases Result.ok_injective collectEq
      rw [alloc.vec.Vec.from_val, hl']
      simp [sliceRest]
    · simp at collectEq
  exact ⟨t, i, ps, levels, params, local1, bs1, local2, bs2, table, shapes, prop, k, rps, elim,
    ⟨ctx1, store1, take1, capEq1, sel1⟩, ck1, end1, t2, checks1, before2,
    ⟨ctx2, store2, take2, capEq2, sel2⟩, ck2, end2, t4, checks2, before3,
    ⟨ctx3, store3, take3, capEq3, sel3⟩, ck3, end3, t6, checks3, t7, e7,
    ⟨ctx4, store4, take4, capEq4, sel4⟩, ck4, end4, t9, checks4, depCtx, known, without, declared,
    checked, rulesChecks, at0, (Result.ok_injective clone0).symm, namesEq,
    saved_locals_eq lsEq1 localEq1, (Result.ok_injective bsEq1).symm, saved_locals_eq lsEq2 localEq2,
    (Result.ok_injective bsEq2).symm, paramsEq, open1, formers, partsEq1, recursiveEq, declare2, open2, ctorsEq,
    partsEq2, open3, elimProp, flag, partsEq3, declare3, branch, open4, recs, partsEq4, depCapture, key, deps,
    withoutEq, declareD, checkD, install⟩

/-- Successful generation checks four stages, each with a checker on the store `stage_store` selects from the
checking store the previous stage handed back. Dependencies read the context once more. -/
theorem generate_inner_calls {cfg : limits.Config} {inp out : parse.Input} {checks checksOut : nbe.Store}
    {inds ctors names decls recursive reflexive result indexLevels}
    (run : inductive.generate_inner inp cfg checks inds ctors names =
      Result.ok (.Ok (decls, recursive, reflexive, result, indexLevels), out, checksOut)) :
    ∃ t i ps levels formerParams local1 binders1 local2 binders2 formCtorNames shapes onlyProp
      k recPs elim, ∃ p1 : PackageCapture { inp with t } checks, ∃ ck1 end1 t2 checks1 before2,
      ∃ p2 : PackageCapture before2 checks1, ∃ ck2 end2 t4 checks2 before3,
      ∃ p3 : PackageCapture { before2 with t := t4 } checks2,
      ∃ ck3 end3 t6 checks3 t7 e7, ∃ p4 : PackageCapture { before3 with t := t7, env := e7 } checks3,
      ∃ ck4 end4 t9 checks4 depCtx known without declared checked rulesChecks,
      Slice.index_usize inds 0#usize = Result.ok i ∧
      ps = i.d.params ∧ formCtorNames.val = inds.val.map (·.d.name) ∧
      local1 = end1.en.locals ∧ binders1 = end1.en.local_binders ∧
      local2 = end2.en.locals ∧ binders2 = end2.en.local_binders ∧
      term.Terms.param_levels inp.t (alloc.vec.Vec.deref ps) = Result.ok (levels, t) ∧
      check.Checker.with_safety cfg t inp.env p1.ctx p1.selected ps i.d.unsafe_ = Result.ok ck1 ∧
      inductive.check_formers_and_domains ck1 inds ctors i.params (alloc.vec.Vec.new U32) =
        Result.ok (.Ok (result, indexLevels), end1, formerParams) ∧
      check.Checker.into_parts end1 = Result.ok (t2, checks1) ∧
      inductive.has_recursive_ctor t2 inp.env ctors (alloc.vec.Vec.deref formCtorNames) = Result.ok recursive ∧
      inductive.declare_checked_inductives { inp with t := t2 } inds ctors (alloc.vec.Vec.deref formCtorNames)
        recursive result (alloc.vec.Vec.deref indexLevels) = Result.ok (.Ok (), before2) ∧
      check.Checker.continuing cfg before2.t before2.env p2.ctx p2.selected ps i.d.unsafe_ local1 binders1 =
        Result.ok ck2 ∧
      inductive.check_ctors ck2 ctors inds (alloc.vec.Vec.deref formerParams) (alloc.vec.Vec.deref levels)
        result (alloc.vec.Vec.deref formCtorNames) .Positive = Result.ok (.Ok (reflexive, shapes), end2) ∧
      check.Checker.into_parts end2 = Result.ok (t4, checks2) ∧
      check.Checker.continuing cfg t4 before2.env p3.ctx p3.selected ps i.d.unsafe_ local2 binders2 =
        Result.ok ck3 ∧
      inductive.eliminates_only_into_prop ck3 inds ctors (alloc.vec.Vec.deref formerParams) result =
        Result.ok (.Ok onlyProp, end3) ∧
      (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq end3.en.t result 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let ctor ← Slice.index_usize ctors 0#usize
              Result.ok (end3, decide (ctor.fields = 0#usize))
            else Result.ok (end3, false)
          else Result.ok (end3, false)
        else Result.ok (end3, false)) = Result.ok (end3, k) ∧
      check.Checker.into_parts end3 = Result.ok (t6, checks3) ∧
      inductive.declare_constructors { before2 with t := t6 } ctors i.params = Result.ok (.Ok (), before3) ∧
      (if onlyProp then Result.ok (before3.t, before3.env, ps, 0#u32) else do
          let (freshName, nextEnv) ← inductive.fresh_universe before3.env (alloc.vec.Vec.deref ps)
          let recParams ← alloc.vec.Vec.insert ps 0#usize freshName
          let (elimLevel, nextTerms) ← term.Terms.level before3.t (.Param freshName)
          Result.ok (nextTerms, nextEnv, recParams, elimLevel)) = Result.ok (t7, e7, recPs, elim) ∧
      check.Checker.with_safety cfg t7 e7 p4.ctx p4.selected recPs i.d.unsafe_ = Result.ok ck4 ∧
      inductive.recursor_declarations ck4 inds ctors (alloc.vec.Vec.deref shapes) names
        (alloc.vec.Vec.deref recPs) (alloc.vec.Vec.deref levels) k elim = Result.ok (.Ok decls, end4) ∧
      check.Checker.into_parts end4 = Result.ok (t9, checks4) ∧
      parse.views.Input.context { before3 with t := t9, env := e7 } = Result.ok depCtx ∧
      synthetic.Context.impl.known depCtx = Result.ok known ∧
      inductive.dependencies.check { before3 with t := t9, env := e7 } known inds ctors (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok ()) ∧
      inductive.without_rules (alloc.vec.Vec.deref decls) = Result.ok without ∧
      inductive.declare { before3 with t := t9, env := e7 } (alloc.vec.Vec.deref without) =
        Result.ok (.Ok (), declared) ∧
      inductive.check_computation_rules declared cfg checks4 (alloc.vec.Vec.deref decls) =
        Result.ok (.Ok (), checked, rulesChecks) ∧
      inductive.install_rules checked rulesChecks (alloc.vec.Vec.deref decls) = Result.ok (out, checksOut) := by
  exact generate_inner_calls_parts run

/-- Checking a recursor's computation rules changes only the input's terms. -/
theorem check_recursor_rules_frame {cfg : limits.Config} {entry out : parse.Input} {checks checks' : nbe.Store} {d r}
    (h : inductive.check_recursor_rules entry cfg checks d = Result.ok (r, out, checks')) :
    out = { entry with t := out.t } := by
  unfold inductive.check_recursor_rules at h
  unwind h
  cases Result.ok_injective h
  rfl

private theorem check_computation_rules_loop_frame {cfg : limits.Config} :
    ∀ it inp checks res, inductive.check_computation_rules_loop it inp cfg checks = Result.ok res →
      res.2.1 = { inp with t := res.2.1.t } := by
  partial_induct inductive.check_computation_rules_loop
  intro loop ih it inp checks res h
  obtain ⟨⟨item, it'⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases item with
  | none => cases Result.ok_injective h; rfl
  | some d =>
    obtain ⟨⟨answer, inp1, checks1⟩, hcheck, h⟩ := bind_eq_ok h
    have hf := check_recursor_rules_frame hcheck
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases answer with
    | Err err => cases Result.ok_injective h; exact hf
    | Ok u =>
      have hout := ih _ _ _ _ h
      rw [hout, hf]

theorem check_computation_rules_frame {cfg : limits.Config} {inp out : parse.Input} {checks checks' : nbe.Store} {recs r}
    (run : inductive.check_computation_rules inp cfg checks recs = Result.ok (r, out, checks')) :
    out = { inp with t := out.t } := by
  unfold inductive.check_computation_rules at run
  obtain ⟨it, _, run⟩ := bind_eq_ok run
  exact check_computation_rules_loop_frame it inp checks _ run


end Layered.Check
