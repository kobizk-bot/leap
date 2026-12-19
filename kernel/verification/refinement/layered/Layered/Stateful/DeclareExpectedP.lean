import Layered.Stateful.EvalPollSimBind
import Layered.Stateful.CallFrames
import Layered.Stateful.DeclareNodeP
import LeapRefinement.Transfer.Twin.TermLevels
import LeapRefinement.Transfer.Twin.ProjectionReplay

/-! Keep the term-store facts needed for source replay while building canonical signatures. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Stateful

/-- Physical term-store facts needed when replaying a checker write. -/
structure TermReplayOK (t : term.Terms) : Prop where
  phys : TermsPhysOK t
  universeMap : (alloc.sync.Arc.deref t.u.map.base).flat = none
  hints : HintBasesUnpacked t.scope.hints

theorem TermReplayOK.fromPhys {s : parse.Input} {rows : U32 → Option env.Decl} (h : RepPhysFailed s rows) :
    TermReplayOK s.t := by
  obtain ⟨-, -, -, -, -, -, -, -, map, -⟩ := h.unpacked
  exact ⟨h.terms, map, h.hintBasesUnpacked⟩

private theorem TermReplayOK.transport {t t' : term.Terms} (pre : TermReplayOK t)
    (phys : TermsPhysOK t') (backing : TermsBackingKept t t') : TermReplayOK t' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, map, keep⟩ := backing
  exact ⟨phys, Option.isNone_iff_eq_none.mp (map.trans (Option.isNone_iff_eq_none.mpr pre.universeMap)),
    keep pre.hints⟩

private theorem TermReplayOK.node {t t' : term.Terms} {node : expr_ast.Node} {out : U32}
    (pre : TermReplayOK t) (run : t.node node = Result.ok (out, t')) :
    TermReplayOK t' :=
  pre.transport (terms_node_terms_frame pre.phys run).1 (terms_node_backing run).2

private theorem TermReplayOK.level {t t' : term.Terms} {u : level_ast.Univ} {out : U32}
    (pre : TermReplayOK t) (run : t.level u = Result.ok (out, t')) :
    TermReplayOK t' :=
  pre.transport (terms_level_terms_frame pre.phys run).1 (terms_level_backing run).2

theorem TermReplayOK.node_src {t : term.Terms} {node : expr_ast.Node}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.node t node).eval
      (Twin.Body.Kernel.term.Terms.node t node).entry q = Result.ok (out, rest)) :
    t.node node = Result.ok out ∧ TermReplayOK out.2 := by
  have source := term.Terms.node_src pre.phys.store.terms.store pre.phys.levels.mem legal
    run
  exact ⟨source, pre.node source⟩

/-- Replay level interning during reserved-signature construction. -/
theorem TermReplayOK.level_src {t : term.Terms} {u : level_ast.Univ}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.level t u).eval
      (Twin.Body.Kernel.term.Terms.level t u).entry q = Result.ok (out, rest)) :
    t.level u = Result.ok out ∧ TermReplayOK out.2 := by
  have source := term.Terms.level_src pre.phys.levels.mem
    (fun _ flat => by rw [pre.universeMap] at flat; cases flat) legal run
  exact ⟨source, pre.level source⟩

/-- A returning pure run of `parse::Input::level` on a cursor of legal replies gives the source
equation, for both unpacked and packed inputs. -/
theorem parse.Input.level_src {self : parse.Input} {u : level_ast.Univ} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hlv : ArenaWF self.t.u.levels)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.t.u.map.base).flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (run : (Twin.Body.Kernel.parse.Input.level self u).eval
      (Twin.Body.Kernel.parse.Input.level self u).entry q = Result.ok (r, rest)) :
    parse.Input.level self u = Result.ok r := by
  rw [Twin.Body.Kernel.parse.Input.level.eq_body] at run
  cases u with
  | Param nm =>
    obtain ⟨i0, castRun, run⟩ := body_bind_lift_ok run
    obtain ⟨cnt, countRun, run⟩ := body_bind_lift_ok run
    obtain ⟨_, assertRun, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨index, t'⟩, mid, levelRun, run⟩ := body_bind_ok run
    have source := term.Terms.level_src hlv hfm legal levelRun
    unfold parse.Input.level
    dsimp only
    rw [castRun, countRun]
    simp only [bind_ok]
    rw [assertRun, bind_ok, source, bind_ok]
    exact (body_lift_ok run).1
  | Zero | Succ _ | Max _ _ | IMax _ _ =>
    obtain ⟨⟨index, t'⟩, mid, levelRun, run⟩ := body_bind_ok run
    have source := term.Terms.level_src hlv hfm legal levelRun
    unfold parse.Input.level
    rw [source, bind_ok]
    exact (body_lift_ok run).1

/-- The public `node` entry on a legal run is its source equation, for both unpacked and packed
inputs. `Const` and `Proj` cast the name index, read the name count and replay its assertion before
interning the node through `term.Terms.node_src`; every other node interns directly. -/
theorem parse.Input.node_src {self : parse.Input} {node : expr_ast.Node} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hts : TermStoreWF self.t.scope)
    (hlv : ArenaWF self.t.u.levels)
    (legal : AllReplies (LegalReply pureSessionProgram.closures own) q)
    (run : (Twin.Body.Kernel.parse.Input.node self node).eval
      (Twin.Body.Kernel.parse.Input.node self node).entry q = Result.ok (r, rest)) :
    parse.Input.node self node = Result.ok r := by
  rw [Twin.Body.Kernel.parse.Input.node.eq_body] at run
  cases node
  case Const nm ls =>
    simp only at run
    obtain ⟨s, mid, sRun, run⟩ := body_bind_ok run
    obtain ⟨hs, hmid⟩ := body_lift_ok sRun
    cases Result.ok_injective hs
    cases hmid
    simp only at run
    obtain ⟨i0, castRun, run⟩ := body_bind_lift_ok run
    obtain ⟨cnt, countRun, run⟩ := body_bind_lift_ok run
    obtain ⟨_, assertRun, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨index, t'⟩, mid2, nodeRun, run⟩ := body_bind_ok run
    have source := term.Terms.node_src hts hlv legal nodeRun
    unfold parse.Input.node
    simp only [bind_ok]
    change (do
          let i ← lift (UScalar.cast .Usize nm)
          let i1 ← self.name_count
          massert (i < i1)
          let (i2, t) ← self.t.node (expr_ast.Node.Const nm ls)
          Result.ok (i2, { self with t }) : Result (U32 × parse.Input)) = _
    rw [castRun, countRun]
    simp only [bind_ok]
    rw [assertRun, bind_ok, source, bind_ok]
    exact (body_lift_ok run).1
  case Proj nm ix ex =>
    simp only at run
    obtain ⟨s, mid, sRun, run⟩ := body_bind_ok run
    obtain ⟨hs, hmid⟩ := body_lift_ok sRun
    cases Result.ok_injective hs
    cases hmid
    simp only at run
    obtain ⟨i0, castRun, run⟩ := body_bind_lift_ok run
    obtain ⟨cnt, countRun, run⟩ := body_bind_lift_ok run
    obtain ⟨_, assertRun, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨index, t'⟩, mid2, nodeRun, run⟩ := body_bind_ok run
    have source := term.Terms.node_src hts hlv legal nodeRun
    unfold parse.Input.node
    simp only [bind_ok]
    change (do
          let i ← lift (UScalar.cast .Usize nm)
          let i1 ← self.name_count
          massert (i < i1)
          let (i2, t) ← self.t.node (expr_ast.Node.Proj nm ix ex)
          Result.ok (i2, { self with t }) : Result (U32 × parse.Input)) = _
    rw [castRun, countRun]
    simp only [bind_ok]
    rw [assertRun, bind_ok, source, bind_ok]
    exact (body_lift_ok run).1
  all_goals
    simp only at run
    obtain ⟨s, mid, sRun, run⟩ := body_bind_ok run
    obtain ⟨⟨index, t'⟩, mid2, nodeRun, sRun⟩ := body_bind_ok sRun
    have source := term.Terms.node_src hts hlv legal nodeRun
    obtain ⟨hs, -⟩ := body_lift_ok sRun
    cases Result.ok_injective hs
    simp only at run
    have fin := (body_lift_ok run).1
    unfold parse.Input.node
    simp only [source, bind_ok]
    change (Aeneas.Std.bind (Aeneas.Std.Result.ok (Sum.inr (index, { self with t := t' }) : Sum (expr_ast.Node × U32) (U32 × parse.Input))) _) = _
    rw [bind_ok]
    exact fin

theorem TermReplayOK.succ_src {t : term.Terms} {u : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.succ t u).eval
      (Twin.Body.Kernel.term.Terms.succ t u).entry q = Result.ok (out, rest)) :
    t.succ u = Result.ok out ∧ TermReplayOK out.2 := by
  have source : t.succ u = Result.ok out :=
    term.Terms.succ_src pre.phys.levels.mem
      (fun _ flat => by rw [pre.universeMap] at flat; cases flat) legal run
  exact ⟨source, pre.level (u := .Succ u) source⟩

theorem TermReplayOK.app_src {t : term.Terms} {f a : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.app t f a).eval
      (Twin.Body.Kernel.term.Terms.app t f a).entry q = Result.ok (out, rest)) :
    t.app f a = Result.ok out ∧ TermReplayOK out.2 := by
  have source := term.Terms.app_src pre.phys.store.terms.store pre.phys.levels.mem legal run
  exact ⟨source, pre.node source⟩

theorem TermReplayOK.apps_src {t : term.Terms} {f : U32} {args : Slice U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.apps t f args).eval
      (Twin.Body.Kernel.term.Terms.apps t f args).entry q = Result.ok (out, rest)) :
    t.apps f args = Result.ok out ∧ TermReplayOK out.2 := by
  have source := term.Terms.apps_src pre.phys.store.terms.store pre.phys.levels.mem legal run
  have post := (term.Terms.apps_preserve (Inv := TermReplayOK) (Rel := fun _ _ => True)
    (fun _ => trivial) (fun _ _ => trivial)
    (fun h node => ⟨h.node node, trivial⟩) pre source).1
  exact ⟨source, post⟩

private theorem push_local_fields {en en' : nbe.Engine} {ty i : U32} {value : Option U32}
    (push : en.push_local ty value = Result.ok (i, en')) : en'.t = en.t ∧ en'.env = en.env := by
  unfold nbe.Engine.push_local at push
  iterate 3 obtain ⟨_, _, push⟩ := bind_eq_ok push
  cases Result.ok_injective push
  exact ⟨rfl, rfl⟩

theorem TermReplayOK.local_src {ck : check.Checker} {ty : U32} {value binder : Option U32}
    {out : U32 × check.Checker} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.local ck ty value binder).eval
      (Twin.Body.Kernel.check.Checker.local ck ty value binder).entry q = Result.ok (out, rest)) :
    ck.local ty value binder = Result.ok out ∧ TermReplayOK out.2.en.t ∧ out.2.en.env = ck.en.env := by
  rw [Twin.Body.Kernel.check.Checker.local.eq_body] at run
  rw [check.Checker.local.eq_def]
  obtain ⟨⟨i, en⟩, push, run⟩ := body_bind_lift_ok run
  have ⟨terms, env⟩ := push_local_fields push
  have entry : TermReplayOK en.t := terms ▸ pre
  rw [push, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases binder <;> dsimp only at run ⊢
  case' some =>
    obtain ⟨_, append, run⟩ := body_bind_lift_ok run
    erw [append, bind_ok]
  all_goals
    obtain ⟨⟨_, t'⟩, _, node, run⟩ := body_bind_ok run
    have ⟨source, post⟩ := entry.node_src legal node
    rw [source, bind_ok]
    have finish := (body_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, post, env⟩

theorem TermReplayOK.free_src {ck : check.Checker} {e : U32}
    {out : U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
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
  let wf := pre.phys.store.terms.store
  rw [scope_backend.Storage.view_node_src wf.packed wf.extra legal view, bind_ok]
  exact (body_lift_ok run).1

theorem TermReplayOK.consecutive_src {ck : check.Checker} {vars : Slice U32}
    {out : Bool} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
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
      TermReplayOK t → AllReplies (LegalReply pureSessionProgram.closures o) cursor →
        check.Checker.consecutive_loop self vs t st ps locals binders infer eval values scope unsafeFlag
          known config string eager native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure gadgets index = Result.ok out
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (ck, vars, ck.en.t, ck.en.s, ck.en.params, ck.en.locals, ck.en.local_binders, ck.en.local_infer,
      ck.en.local_eval, ck.en.local_values, ck.en.scope, ck.en.unsafe_, ck.en.known, ck.en.config,
      ck.en.string_expansion_supported, ck.en.eager, ck.en.native, ck.en.wanted, ck.en.d, ck.en.depth,
      ck.en.depth_limit, ck.en.budget, ck.en.admission, ck.en.in_whnf, ck.en.first_trial_env,
      ck.en.trial_evals, ck.en.region_at, ck.en.region, ck.en.dropped_whnf_fps, ck.en.region_subst_keys,
      ck.en.closures, ck.en.probe, ck.en.aborted, ck.en.failure, ck.gadgets, 1#usize) q out rest run pre legal
  intro _ ⟨self, vs, t, st, ps, locals, binders, infer, eval, values, scope, unsafeFlag, known, config, string,
    eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
    trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, index⟩ _ ih cursor out rest run pre legal
  dsimp only at run pre ⊢
  rw [check.Checker.consecutive_loop.eq_def]
  by_cases inRange : index < vs.len
  · rw [ite_eq_left inRange]
    replace run := (evalWith_dite_pos inRange).symm.trans run
    obtain ⟨_, latest, run⟩ := bind_lift_ok run
    rw [latest, bind_ok]
    obtain ⟨n, _, read, run⟩ := bind_body_ok run
    rw [TermReplayOK.free_src pre legal read, bind_ok]
    obtain ⟨_, preRead⟩ := body_prefix _ _ read
    replace legal := allReplies_suffix (preRead ▸ legal)
    obtain ⟨_, pred, run⟩ := bind_lift_ok run
    obtain ⟨_, previous, run⟩ := bind_lift_ok run
    rw [pred, bind_ok, previous, bind_ok]
    obtain ⟨_, _, read, run⟩ := bind_body_ok run
    rw [TermReplayOK.free_src pre legal read, bind_ok]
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
      trials, threshold, region, fps, keys, closures, probe, aborted, failure, gadgets, next) _ _ _ (MBody.evalWith_call_ok run) pre legal
  · rw [ite_eq_right inRange]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg inRange).symm.trans run)).1

private theorem TermReplayOK.abstract_range {t : term.Terms} {e lo hi : U32}
    {out : U32 × term.Terms} (pre : TermReplayOK t)
    (source : t.abstract_range e lo hi = Result.ok out) : TermReplayOK out.2 := by
  obtain ⟨store, arenas, levels, _, _⟩ := Layered.Terms.abstract_range_ok pre.phys.store source
  have scope := Layered.Check.abstract_range_scope source
  have phys : TermsPhysOK out.2 :=
    ⟨store, levels.symm ▸ pre.phys.levels, pre.phys.inst.scope_grow scope arenas⟩
  exact pre.transport phys (terms_abstract_range_backing source)

theorem TermReplayOK.abstract_range_src {t : term.Terms} {e lo hi : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).eval
      (Twin.Body.Kernel.term.Terms.abstract_range t e lo hi).entry q = Result.ok (out, rest)) :
    t.abstract_range e lo hi = Result.ok out ∧ TermReplayOK out.2 := by
  have source := (term.Terms.abstract_range_src pre.phys.store.terms.store pre.phys.levels.mem legal run).1
  exact ⟨source, pre.abstract_range source⟩

theorem TermReplayOK.named_const_src {ck : check.Checker} {nm : Str} {us : Slice U32}
    {out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (names : ArenaWF ck.en.env.names) (unpackedNames : ck.en.env.name_map.flat = none)
    (unpackedDecls : ck.en.env.decls.flat = none)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.check.Checker.named_const ck nm us).eval
      (Twin.Body.Kernel.check.Checker.named_const ck nm us).entry q = Result.ok (out, rest)) :
    ck.named_const nm us = Result.ok out ∧ TermReplayOK out.2.en.t ∧ out.2.en.env = ck.en.env := by
  obtain ⟨source, _, _, _⟩ := check.Checker.named_const_flat_src names
    (fun fm flat => by change ck.en.env.name_map.flat = some fm at flat; rw [unpackedNames] at flat; cases flat)
    (fun fm flat => by change ck.en.env.decls.flat = some fm at flat; rw [unpackedDecls] at flat; cases flat)
    pre.phys.store.terms.store pre.phys.levels.mem legal run
  refine ⟨source, ?_⟩
  rw [check.Checker.named_const.eq_def] at source
  obtain ⟨resolved, _, source⟩ := bind_eq_ok source
  cases resolved with
  | Err err =>
    cases Result.ok_injective source
    exact ⟨pre, rfl⟩
  | Ok resolved =>
    obtain ⟨row, _, source⟩ := bind_eq_ok source
    cases row with
    | Err err =>
      cases Result.ok_injective source
      exact ⟨pre, rfl⟩
    | Ok row =>
      obtain ⟨⟨index, t⟩, constant, source⟩ := bind_eq_ok source
      cases Result.ok_injective source
      rw [term.Terms.constant.eq_def] at constant
      obtain ⟨_, _, node⟩ := bind_eq_ok constant
      exact ⟨pre.node node, rfl⟩

private theorem bind_loop0_open_domain_src {I : Type} {A B : I → Type} {cc : ∀ i, A i → Core pureSignature (B i)}
    {t domainTerms : term.Terms} {ty i lo domain : U32} {owner : Option InputId}
    {cursor mid : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures owner) cursor)
    (openDomain :
      let b : MBody pureSignature I A B (term.Terms × U32) :=
        if i > lo then
          (MBody.lift (lift (U32.wrapping_sub i 1#u32))).bind fun hi =>
          (MBody.ofBody (Twin.Body.Kernel.term.Terms.abstract_range t ty lo hi)).bind fun x =>
          MBody.lift (Result.ok (x.2, x.1))
        else MBody.lift (Result.ok (t, ty))
      b.evalWith cc b.entry cursor = Result.ok ((domainTerms, domain), mid)) :
    (if i > lo then do
      let hi ← lift (U32.wrapping_sub i 1#u32)
      let (ty', t') ← t.abstract_range ty lo hi
      Result.ok (t', ty')
    else Result.ok (t, ty)) = Result.ok (domainTerms, domain) ∧ TermReplayOK domainTerms := by
  dsimp only at openDomain
  by_cases needsOpening : i > lo
  · rw [ite_eq_left needsOpening]
    replace openDomain := (evalWith_dite_pos needsOpening).symm.trans openDomain
    obtain ⟨_, upper, openDomain⟩ := bind_lift_ok openDomain
    rw [upper, bind_ok]
    obtain ⟨⟨_, _⟩, _, abstract, openDomain⟩ := bind_body_ok openDomain
    have ⟨source, post⟩ := TermReplayOK.abstract_range_src pre legal abstract
    simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
    have finish := (MBody.evalWith_lift_ok openDomain).1
    cases Result.ok_injective finish
    exact ⟨rfl, post⟩
  · rw [ite_eq_right needsOpening]
    have finish := (MBody.evalWith_lift_ok ((evalWith_dite_neg needsOpening).symm.trans openDomain)).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre⟩

private abbrev BindLoop0Args :=
  check.Checker × core.iter.adapters.rev.Rev (core.ops.range.Range U32) × term.Terms × env.Environment ×
  synthetic.Context × nbe.Store × alloc.vec.Vec U32 × alloc.vec.Vec (U32 × Option U32) × alloc.vec.Vec (U32 × U32) ×
  table.Table nbe.V × table.Table nbe.V × alloc.vec.Vec (Option nbe.V) × U32 × Bool × nbe.Known ×
  Option Bool × Bool × nbe.Native × Option U32 × U32 × U32 × U32 × limits.Budget × nbe.reduction.Admission ×
  Bool × U32 × alloc.vec.Vec nbe.reduction.Evaluation × Option U32 × Bool × Option nbe.Failure × Option
  inductive.Gadgets × U32 × Bool × U32 × U32 × U32 × U32 × U32

private def bindLoop0Spec (owner : Option InputId) (_ : Unit) (p : BindLoop0Args)
    (cursor : Cursor pureSignature) (out : term.Terms × U32) (tail : Cursor pureSignature) : Prop :=
  let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
    probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) := p
  (∃ front, cursor = front ++ tail) ∧
    (TermReplayOK t → AllReplies (LegalReply pureSessionProgram.closures owner) cursor →
      check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
    native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
    gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧ TermReplayOK out.1)

private noncomputable def bindLoop0Body (p : BindLoop0Args) :
    MBody pureSignature Unit (fun _ => BindLoop0Args) (fun _ => term.Terms × U32) (term.Terms × U32) :=
  let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
    probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) := p
  ((MBody.lift (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepU32) iter)).bind fun a =>
  Option.casesOn a.1 (MBody.lift (Result.ok (t, body))) fun val =>
  (MBody.lift (nbe.Engine.impl.locals
    (have __src := self.en;
     { t := t, packed := __src.packed, extra := __src.extra, decl_meta := __src.decl_meta,
       env := ev, context := ctx, s := st, params := params, locals := locals,
       local_binders := binders, local_infer := infer, local_eval := evCache,
       local_values := values, scope := scope, unsafe_ := unsafeFlag, known := known,
       string_expansion_supported := strings, eager := eager, native := native, wanted := wanted,
       d := diagnostic, depth := depth, depth_limit := depthLimit, budget := budget,
       admission := admission, in_whnf := whnf, first_trial_env := trial, trial_evals := trials,
       probe := probe, aborted := aborted, failure := failure }))).bind fun s1 =>
  (MBody.lift (lift (UScalar.cast .Usize val))).bind fun i6 =>
  (MBody.lift (s1.index_usize i6)).bind fun a_1 =>
  (if val > lo then
    (MBody.lift (lift (U32.wrapping_sub val 1#u32))).bind fun i7 =>
    (MBody.ofBody (Twin.Body.Kernel.term.Terms.abstract_range t a_1.1 lo i7)).bind fun a =>
    MBody.lift (let (ty2, t4) := a; Result.ok (t4, ty2))
  else MBody.lift (Result.ok (t, a_1.1))).bind fun a_2 =>
  (MBody.lift (if lam = true then Result.ok (expr_ast.Node.Lam a_2.2 body)
    else Result.ok (expr_ast.Node.Pi a_2.2 body))).bind fun n1 =>
  (MBody.ofBody (Twin.Body.Kernel.term.Terms.node a_2.1 n1)).bind fun a_3 =>
  MBody.call () (self, a.2, a_3.2, ev, ctx, st, params, locals, binders, infer, evCache, values, scope,
    unsafeFlag, known, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission,
    whnf, trial, trials, probe, aborted, failure, gadgets, a_3.1, lam, first, last, firstRaw, lastRaw, lo))

private theorem bind_loop0_prefix (owner : Option InputId)
    {p : BindLoop0Args}
    {callCore : ∀ (_ : Unit), BindLoop0Args → Core pureSignature (term.Terms × U32)}
    (ih : ∀ i a q v m, callCore i a q = Result.ok (v, m) → bindLoop0Spec owner i a q v m)
    {cursor rest : Cursor pureSignature} {out : term.Terms × U32}
    (run : (bindLoop0Body p).evalWith callCore (bindLoop0Body p).entry cursor = Result.ok (out, rest)) :
    ∃ front, cursor = front ++ rest :=
  member_prefix (fun i a q v m call => (ih i a q v m call).1) _ _ run

private theorem bind_loop0_replay (owner : Option InputId)
    {p : BindLoop0Args}
    {callCore : ∀ (_ : Unit), BindLoop0Args → Core pureSignature (term.Terms × U32)}
    (ih : ∀ i a q v m, callCore i a q = Result.ok (v, m) → bindLoop0Spec owner i a q v m)
    {cursor rest : Cursor pureSignature} {out : term.Terms × U32}
    (run : (bindLoop0Body p).evalWith callCore (bindLoop0Body p).entry cursor = Result.ok (out, rest)) :
    let (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
      probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo) := p
    TermReplayOK t → AllReplies (LegalReply pureSessionProgram.closures owner) cursor →
      check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known strings eager
    native wanted diagnostic depth depthLimit budget admission whnf trial trials probe aborted failure
    gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧ TermReplayOK out.1 := by
  rcases p with ⟨self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
    strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials,
    probe, aborted, failure, gadgets, body, lam, first, last, firstRaw, lastRaw, lo⟩
  unfold bindLoop0Body at run
  intro pre legal
  dsimp only at run pre ⊢
  rw [check.Checker.bind_loop0.eq_def]
  obtain ⟨⟨next, iter'⟩, pop, run⟩ := bind_lift_ok run
  rw [pop, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases next with
  | none =>
    have finish := (MBody.evalWith_lift_ok run).1
    cases Result.ok_injective finish
    exact ⟨rfl, pre⟩
  | some i =>
    dsimp only
    obtain ⟨_, localsRun, run⟩ := bind_lift_ok run
    obtain ⟨_, cast, run⟩ := bind_lift_ok run
    obtain ⟨⟨ty, _⟩, index, run⟩ := bind_lift_ok run
    rw [localsRun, bind_ok, cast, bind_ok, index, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨⟨domainTerms, domain⟩, mid, openDomain, run⟩ := MBody.evalWith_bind_ok run
    have ⟨domainSource, opened⟩ := bind_loop0_open_domain_src pre legal openDomain
    rw [domainSource, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, beforeDomain⟩ := member_prefix
      (fun i a q v m call => (ih i a q v m call).1) _ _ openDomain
    replace legal := allReplies_suffix (beforeDomain ▸ legal)
    obtain ⟨_, shape, run⟩ := bind_lift_ok run
    rw [shape, bind_ok]
    clear localsRun cast index domainSource shape openDomain beforeDomain
    obtain ⟨⟨nextBody, nextTerms⟩, _, node, run⟩ := bind_body_ok run
    have ⟨source, post⟩ := TermReplayOK.node_src opened legal node
    rw [source, bind_ok]
    simp only [Aeneas.Std.uncurry_apply_pair]
    obtain ⟨_, beforeNode⟩ := body_prefix _ _ node
    have hrec := (ih () _ _ _ _ (MBody.evalWith_call_ok run)).2
    dsimp only [bindLoop0Spec] at hrec
    exact hrec post (allReplies_suffix (beforeNode ▸ legal))

private theorem bind_loop0_member (owner : Option InputId) :
    ∀ (_ : Unit) (p : BindLoop0Args)
      (callCore : ∀ (_ : Unit), BindLoop0Args → Core pureSignature (term.Terms × U32)),
      (∀ i a q v m, callCore i a q = Result.ok (v, m) → bindLoop0Spec owner i a q v m) →
      ∀ cursor out rest,
        (bindLoop0Body p).evalWith callCore (bindLoop0Body p).entry cursor = Result.ok (out, rest) →
        bindLoop0Spec owner () p cursor out rest :=
  fun _ _ _ ih _ _ _ run => ⟨bind_loop0_prefix owner ih run, bind_loop0_replay owner ih run⟩

theorem TermReplayOK.bind_loop0_src {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)} {t : term.Terms} {ev :
    env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32} {locals :
    alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)} {infer : table.Table nbe.V} {evCache
    : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)} {scope : U32} {unsafeFlag : Bool} {known :
    nbe.Known} {config : limits.Config} {strings : Option Bool} {eager : Bool} {native : nbe.Native} {wanted : Option U32} {diagnostic :
    U32} {depth : U32} {depthLimit : U32} {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf :
    Bool} {trial : U32} {trials : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {gadgets : Option inductive.Gadgets} {body : U32} {lam : Bool} {first : U32}
    {last : U32} {firstRaw : U32} {lastRaw : U32} {lo : U32}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).eval
      (Twin.Body.Kernel.check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop0 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        gadgets body lam first last firstRaw lastRaw lo = Result.ok out ∧ TermReplayOK out.1 := by
  have source := EvalPollSim.checker_bind_loop0_src
    ⟨pre.phys.store.terms.store, pre.phys.levels.mem⟩ legal run
  refine ⟨source, ?_⟩
  clear run legal
  revert iter t body out source pre
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out pre source
  obtain ⟨⟨next, iter'⟩, -, source⟩ := bind_eq_ok source
  cases next with
  | none =>
    cases Result.ok_injective source
    exact pre
  | some i =>
    obtain ⟨_, -, source⟩ := bind_eq_ok source
    obtain ⟨_, -, source⟩ := bind_eq_ok source
    obtain ⟨⟨ty, _⟩, -, source⟩ := bind_eq_ok source
    obtain ⟨⟨domainTerms, domain⟩, openDomain, source⟩ := bind_eq_ok source
    have opened : TermReplayOK domainTerms := by
      split at openDomain
      · obtain ⟨_, -, openDomain⟩ := bind_eq_ok openDomain
        obtain ⟨⟨_, _⟩, abstract, openDomain⟩ := bind_eq_ok openDomain
        cases Result.ok_injective openDomain
        exact pre.abstract_range abstract
      · cases Result.ok_injective openDomain
        exact pre
    obtain ⟨_, -, source⟩ := bind_eq_ok source
    obtain ⟨⟨_, _⟩, node, source⟩ := bind_eq_ok source
    exact ih (opened.node node) source

theorem TermReplayOK.bind_loop1_of_abstract_src {self : check.Checker} {iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)} {t : term.Terms} {ev :
    env.Environment} {ctx : synthetic.Context} {st : nbe.Store} {params : alloc.vec.Vec U32} {locals :
    alloc.vec.Vec (U32 × Option U32)} {binders : alloc.vec.Vec (U32 × U32)} {infer : table.Table nbe.V} {evCache
    : table.Table nbe.V} {values : alloc.vec.Vec (Option nbe.V)} {scope : U32} {unsafeFlag : Bool} {known :
    nbe.Known} {config : limits.Config} {strings : Option Bool} {eager : Bool} {native : nbe.Native} {wanted : Option U32} {diagnostic :
    U32} {depth : U32} {depthLimit : U32} {budget : limits.Budget} {admission : nbe.reduction.Admission} {whnf :
    Bool} {trial : U32} {trials : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {probe : Option U32} {aborted : Bool}
    {failure : Option nbe.Failure} {body : U32} {lam : Bool}
    {out : term.Terms × U32} {owner : Option InputId} {q rest : Cursor pureSignature}
    (abstractSrc : ∀ {a : term.Terms} {body var depth : U32} {out : U32 × term.Terms}
        {q rest : Cursor pureSignature}, TermReplayOK a →
      AllReplies (LegalReply pureSessionProgram.closures owner) q →
      (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).eval
        (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).entry q = Result.ok (out, rest) →
      a.abstract_free body var depth = Result.ok out ∧ TermReplayOK out.2)
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        body lam).eval
      (Twin.Body.Kernel.check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        body lam).entry q = Result.ok (out, rest)) :
    check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        body lam = Result.ok out ∧ TermReplayOK out.1 := by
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
        (TermReplayOK t → AllReplies (LegalReply pureSessionProgram.closures owner) cursor →
          check.Checker.bind_loop1 self iter t ev ctx st params locals binders infer evCache values scope unsafeFlag known config strings eager
        native wanted diagnostic depth depthLimit budget admission whnf trial trials threshold region fps keys closures probe aborted failure
        body lam = Result.ok out ∧ TermReplayOK out.1)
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
      exact ⟨rfl, pre⟩
    | some e =>
      dsimp only at run ⊢
      obtain ⟨store, derefRun, run⟩ := bind_lift_ok run
      have storeEq : store = t.scope := (Result.ok_injective derefRun).symm
      subst store
      rw [derefRun, bind_ok]
      obtain ⟨view, _, inspect, run⟩ := bind_body_ok run
      have wf := pre.phys.store.terms.store
      erw [scope_backend.Storage.view_node_src wf.packed wf.extra legal inspect, bind_ok]
      obtain ⟨_, preInspect⟩ := body_prefix _ _ inspect
      replace legal := allReplies_suffix (preInspect ▸ legal)
      cases view <;> dsimp only at run ⊢
      all_goals try (have failed := (MBody.evalWith_lift_ok run).1; simp [fail] at failed)
      obtain ⟨⟨openedBody, openedTerms⟩, _, abstract, run⟩ := bind_body_ok run
      have ⟨source, opened⟩ := abstractSrc pre legal abstract
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, preAbstract⟩ := body_prefix _ _ abstract
      replace legal := allReplies_suffix (preAbstract ▸ legal)
      obtain ⟨_, localsRun, run⟩ := bind_lift_ok run
      obtain ⟨_, cast, run⟩ := bind_lift_ok run
      obtain ⟨⟨ty, _⟩, index, run⟩ := bind_lift_ok run
      obtain ⟨_, shape, run⟩ := bind_lift_ok run
      simp only [localsRun, cast, index, shape, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨⟨nextBody, nextTerms⟩, _, node, run⟩ := bind_body_ok run
      have ⟨source, post⟩ := opened.node_src legal node
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      obtain ⟨_, beforeNode⟩ := body_prefix _ _ node
      exact (ih () (self, iter', nextTerms, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag,
      known, config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial,
      trials, threshold, region, fps, keys, closures, probe, aborted, failure, nextBody, lam) _ _ _ (MBody.evalWith_call_ok run)).2 post
        (allReplies_suffix (beforeNode ▸ legal))) () (self, iter, t, ev, ctx, st, params, locals, binders, infer, evCache, values, scope, unsafeFlag, known,
      config, strings, eager, native, wanted, diagnostic, depth, depthLimit, budget, admission, whnf, trial, trials, threshold, region, fps, keys, closures, probe, aborted, failure, body, lam) q out rest run).2 pre legal

private theorem sourceBindInv {A B : Type} {step : Result A} {next : A → Result B}
    {a : A} {b : B} {P : A → Prop} {Q : B → Prop}
    (hStep : step = Result.ok a ∧ P a) (hNext : P a → next a = Result.ok b ∧ Q b) :
    Aeneas.Std.bind step next = Result.ok b ∧ Q b := by
  rw [hStep.1, bind_ok]
  exact hNext hStep.2

private def BoundCheckerOK (start : check.Checker) (out : U32 × check.Checker) : Prop :=
  TermReplayOK out.2.en.t ∧ out.2.en.env = start.en.env

private def BoundChoiceOK (start : check.Checker) (out : Sum Unit (U32 × check.Checker)) : Prop :=
  match out with
  | .inl _ => True
  | .inr out => BoundCheckerOK start out

theorem TermReplayOK.bind_of_abstract_src {ck : check.Checker} {vars : Slice U32} {body : U32}
    {lam : Bool} {out : U32 × check.Checker} {owner : Option InputId} {q rest : Cursor pureSignature}
    (abstractSrc : ∀ {a : term.Terms} {body var depth : U32} {out : U32 × term.Terms}
        {q rest : Cursor pureSignature}, TermReplayOK a →
      AllReplies (LegalReply pureSessionProgram.closures owner) q →
      (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).eval
        (Twin.Body.Kernel.term.Terms.abstract_free a body var depth).entry q = Result.ok (out, rest) →
      a.abstract_free body var depth = Result.ok out ∧ TermReplayOK out.2)
    (pre : TermReplayOK ck.en.t) (legal : AllReplies (LegalReply pureSessionProgram.closures owner) q)
    (run : (Twin.Body.Kernel.check.Checker.bind ck vars body lam).eval
      (Twin.Body.Kernel.check.Checker.bind ck vars body lam).entry q = Result.ok (out, rest)) :
    ck.bind vars body lam = Result.ok out ∧ BoundCheckerOK ck out := by
  rw [Twin.Body.Kernel.check.Checker.bind.eq_body] at run
  rw [check.Checker.bind.eq_def]
  obtain ⟨first, getFirst, run⟩ := body_bind_lift_ok run
  obtain ⟨last, getLast, run⟩ := body_bind_lift_ok run
  rw [getFirst, bind_ok, getLast, bind_ok]
  obtain ⟨choice, _, select, run⟩ := body_bind_ok run
  obtain ⟨_, preSelect⟩ := body_prefix _ _ select
  refine sourceBindInv (a := choice) (P := BoundChoiceOK ck) ?_ ?_
  · cases first with
    | none =>
      have finish := (body_lift_ok select).1
      cases Result.ok_injective finish
      exact ⟨rfl, trivial⟩
    | some first =>
      dsimp only at select ⊢
      obtain ⟨fast, _, build, wrap⟩ := body_bind_ok select
      refine sourceBindInv (a := fast) (P := BoundChoiceOK ck) ?_ ?_
      · cases last with
        | none =>
          have finish := (body_lift_ok build).1
          cases Result.ok_injective finish
          exact ⟨rfl, trivial⟩
        | some last =>
          dsimp only at build ⊢
          obtain ⟨yes, _, test, build⟩ := body_bind_ok build
          rw [pre.consecutive_src legal test, bind_ok]
          by_cases contiguous : yes = true
          · rw [ite_eq_left contiguous]
            replace build := (body_dite_pos contiguous).symm.trans build
            obtain ⟨_, before⟩ := body_prefix _ _ test
            replace legal := allReplies_suffix (before ▸ legal)
            obtain ⟨_, _, read, build⟩ := body_bind_ok build
            rw [pre.free_src legal read, bind_ok]
            obtain ⟨_, before⟩ := body_prefix _ _ read
            replace legal := allReplies_suffix (before ▸ legal)
            obtain ⟨_, _, read, build⟩ := body_bind_ok build
            rw [pre.free_src legal read, bind_ok]
            obtain ⟨_, before⟩ := body_prefix _ _ read
            replace legal := allReplies_suffix (before ▸ legal)
            obtain ⟨⟨_, _⟩, _, abstractRange, build⟩ := body_bind_ok build
            have ⟨source, opened⟩ := pre.abstract_range_src legal abstractRange
            simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
            obtain ⟨_, before⟩ := body_prefix _ _ abstractRange
            replace legal := allReplies_suffix (before ▸ legal)
            iterate 3
              obtain ⟨_, lifted, build⟩ := body_bind_lift_ok build
              rw [lifted, bind_ok]
            obtain ⟨⟨_, _⟩, _, runLoop, build⟩ := body_bind_ok build
            have ⟨source, post⟩ := opened.bind_loop0_src legal runLoop
            simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
            have finish := (body_lift_ok build).1
            cases Result.ok_injective finish
            exact ⟨rfl, post, rfl⟩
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
      have finish := (body_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, choiceOK⟩
    | inl empty =>
      dsimp only at run ⊢
      have legal := allReplies_suffix (preSelect ▸ legal)
      iterate 2
        obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
        rw [lifted, bind_ok]
      obtain ⟨⟨_, _⟩, _, runLoop, run⟩ := body_bind_ok run
      have ⟨source, post⟩ := TermReplayOK.bind_loop1_of_abstract_src abstractSrc pre legal runLoop
      simp only [source, bind_ok, Aeneas.Std.uncurry_apply_pair]
      have finish := (body_lift_ok run).1
      cases Result.ok_injective finish
      exact ⟨rfl, post, rfl⟩

/-- Replay free-variable abstraction and recover the physical store facts for the next builder. -/
theorem TermReplayOK.abstract_free_src {t : term.Terms} {e var depth : U32}
    {out : U32 × term.Terms} {o : Option InputId} {q rest : Cursor pureSignature}
    (pre : TermReplayOK t) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).eval
      (Twin.Body.Kernel.term.Terms.abstract_free t e var depth).entry q = Result.ok (out, rest)) :
    t.abstract_free e var depth = Result.ok out ∧ TermReplayOK out.2 := by
  have source := term.Terms.abstract_free_src pre.phys.store.terms.store pre.phys.levels.mem legal run
  obtain ⟨store, arenas, levels, _⟩ := Layered.Terms.abstract_free_ok pre.phys.store source
  have scope := Layered.Check.abstract_free_scope source
  have phys : TermsPhysOK out.2 :=
    ⟨store, levels.symm ▸ pre.phys.levels, pre.phys.inst.scope_grow scope arenas⟩
  exact ⟨source, pre.transport phys (terms_abstract_free_backing source)⟩

end Leap.Host.Transfer
