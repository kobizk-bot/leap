import Layered.Stateful.Inductive
import Layered.Stateful.EvalPollSimInductive
import Layered.Stateful.EvalPollSimNestedReplay
import Layered.Stateful.WorkerPhysWiringP
import Layered.Stateful.EvalPollSimTermFrame
import Layered.Stateful.PackedNestedFrames
import Layered.Stateful.DeclareRewindP
import LeapRefinement.Host.Accessors
import LeapRefinement.Transfer.Twin.ParseViewsLoops
import LeapRefinement.Host.Twin.Bodies.L022_0
import LeapRefinement.Host.Twin.Bodies.L022_1
import LeapRefinement.Host.Twin.Bodies.L026_0
import LeapRefinement.Host.Twin.Bodies.L028_0
import LeapRefinement.Host.Twin.Bodies.L030_0

open Aeneas Aeneas.Std Result Kernel
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Host.Transfer Leap.Host.Accessors
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Fixpoint
open Layered.Check Layered.Terms
open Layered.Stateful.EvalPollSim Layered.Stateful.EvalPollSim.Rec Layered.Stateful.EvalPollSim.RecL014

namespace Layered.Stateful

/-- The actual reply consumed by the declaration-save run gives the same
saved token and environment in the reply model. -/
theorem save_decls_reply_of_twin {ev ev' : env.Environment} {saved : env.SavedDecls}
    {own : Option InputId} {q : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : bodyAt (Twin.Body.Kernel.env.Environment.save_decls ev) q = .ok (saved, ev')) :
    ∃ reply, ArcReplyOK ev.decls reply ∧ saveDeclsReply ev reply = .ok (saved, ev') := by
  obtain ⟨_, run⟩ := of_bodyAt run
  rw [Twin.Body.Kernel.env.Environment.save_decls.eq_body] at run
  obtain ⟨reply, _, read, tail⟩ := body_bind_ok run
  obtain ⟨ticket, cursor⟩ := body_read_ok read
  refine ⟨reply, ?_, (body_lift_ok tail).1⟩
  obtain ⟨_, _, h⟩ := legal ⟨.arcGetMut .declMap, ev.decls, reply, ticket⟩
    (by rw [cursor]; exact List.mem_cons_self ..)
  cases h with
  | arcGetMut hSome hNone => exact ⟨hSome, hNone⟩

/-- `withSavedDeclsGenAuxReply` on an auxiliary run that refuses: the saved declarations are discarded. -/
private theorem with_saved_decls_gen_aux_reply_err {reply : DeclMapReply} {s s₁ : parse.Input}
    {cfg : limits.Config} {checks checks₁ : nbe.Store} {nst : inductive.Nested} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {saved : env.SavedDecls} {ev discarded : env.Environment} {err : error_ast.Error error.Diagnostic}
    (hsave : saveDeclsReply s.env reply = .ok (saved, ev))
    (hgen : inductive.generate_auxiliary { s with env := ev, transaction_failed := true } cfg checks nst inds ctors
      (alloc.vec.Vec.deref aux) (alloc.vec.Vec.deref recmap) = .ok (.Err err, s₁, checks₁))
    (hdiscard : env.Environment.discard_decls s₁.env saved = .ok discarded) :
    withSavedDeclsGenAuxReply reply s (cfg, checks, nst, inds, ctors, aux, recmap) =
      .ok (.Err err, { s₁ with transaction_failed := s.transaction_failed, env := discarded },
        (cfg, checks₁, nst, inds, ctors, aux, recmap)) := by
  simp only [withSavedDeclsGenAuxReply, hsave, hgen, bind_ok, Aeneas.Std.uncurry_apply_pair]
  simp only [hdiscard, bind_ok]

/-- Bridge from an enclosing twin `with_saved_decls` run (`generate_nested` auxiliary save) to the
single-reply model `withSavedDeclsGenAuxReply`, given the auxiliary callback replay and the flat-base
reads for the post-restore context refresh. -/
private theorem with_saved_decls_gen_aux_of_twin {s s' : parse.Input}
    {cap cap' : inductive.generate_nested.closure_1}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).entry q = .ok ((r, s', cap'), rest))
    (haux : ∀ saved ev reply q₁ mid r₁ s₁ checks₁,
      ArcReplyOK s.env.decls reply →
      saveDeclsReply s.env reply = .ok (saved, ev) →
      AllReplies (LegalReply pureClosures own) q₁ →
      (Twin.Body.Kernel.inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1 cap.2.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2.2)).eval
        (Twin.Body.Kernel.inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1 cap.2.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2.2)).entry q₁ =
        .ok ((r₁, s₁, checks₁), mid) →
      r₁ = r →
      inductive.generate_auxiliary
        { s with env := ev, transaction_failed := true } cap.1 cap.2.1 cap.2.2.1 cap.2.2.2.1 cap.2.2.2.2.1
        (alloc.vec.Vec.deref cap.2.2.2.2.2.1) (alloc.vec.Vec.deref cap.2.2.2.2.2.2) =
        .ok (r₁, s₁, checks₁) ∧
      (∀ val, r₁ = .Ok val →
        ∀ restored, env.Environment.restore_decls s₁.env saved = .ok restored →
          (∀ m, env.Environment.impl.name_map restored = .ok m → ∀ fm, m.flat = some fm →
            FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
          (∀ m, env.Environment.impl.decls restored = .ok m → ∀ fm, m.flat = some fm →
            FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) ∧
          (∀ current, s₁.views.current = some current →
            FlatBaseOK GetKind.VecU64.kind.record s₁.views.closures))) :
    ∃ reply, ArcReplyOK s.env.decls reply ∧ withSavedDeclsGenAuxReply reply s cap = .ok (r, s', cap') := by
  rw [Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_body] at run
  dsimp only at run
  obtain ⟨⟨saved, ev⟩, q₁, saveRun, run⟩ := body_bind_ok run
  obtain ⟨reply, hreply, hsave⟩ := save_decls_reply_of_twin legal (bodyAt_of saveRun)
  obtain ⟨_, preSave⟩ := body_prefix _ _ saveRun
  have legal₁ := allReplies_suffix (preSave ▸ legal)
  obtain ⟨⟨r₁, self₁, c₁⟩, q₂, guardRun, run⟩ := body_bind_ok run
  obtain ⟨_, preGuard⟩ := body_prefix _ _ guardRun
  have legal₂ := allReplies_suffix (preGuard ▸ legal₁)
  rw [Twin.Body.Kernel.parse.Input.guarded0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_body] at guardRun
  dsimp only [core.mem.replace] at guardRun
  obtain ⟨⟨r₂, c₂, inner₁⟩, _, callRun, guardTail⟩ := body_bind_ok guardRun
  obtain ⟨guardRet, _⟩ := body_lift_ok guardTail
  cases Result.ok_injective guardRet
  rw [Twin.Body.Kernel.inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once.eq_body] at callRun
  obtain ⟨config, checks, nst, inds, ctors, auxrecnames, recmap⟩ := cap
  dsimp only at callRun
  obtain ⟨⟨r₃, mid, checks₁⟩, qAux, auxRun, callTail⟩ := body_bind_ok callRun
  obtain ⟨callRet, _⟩ := body_lift_ok callTail
  cases Result.ok_injective callRet
  dsimp only at run
  cases r₁ with
  | Ok val =>
    obtain ⟨restored, hrestore, run⟩ := body_bind_lift_ok run
    obtain ⟨out, _, refreshRun, run⟩ := body_bind_ok run
    obtain ⟨retEq, _⟩ := body_lift_ok run
    cases Result.ok_injective retEq
    obtain ⟨hgen, hreads⟩ := haux saved ev reply q₁ qAux (.Ok val) inner₁ checks₁ hreply hsave legal₁ auxRun rfl
    obtain ⟨hN, hD, hC⟩ := hreads val rfl restored hrestore
    have hrefresh := parse.views.Input.refresh_context_src
      (self := { inner₁ with transaction_failed := s.transaction_failed, env := restored })
      hN hD hC legal₂ refreshRun
    refine ⟨reply, hreply, ?_⟩
    simp only [withSavedDeclsGenAuxReply, hsave, hgen, hrestore, hrefresh, bind_ok, Aeneas.Std.uncurry_apply_pair]
  | Err err =>
    obtain ⟨errEq, _⟩ := body_lift_ok run
    obtain ⟨discarded, hdiscard, retEq⟩ := Leap.Refinement.Fixpoint.bind_eq_ok errEq
    cases Result.ok_injective retEq
    obtain ⟨hgen, _⟩ := haux saved ev reply q₁ qAux (.Err err) inner₁ checks₁ hreply hsave legal₁ auxRun rfl
    refine ⟨reply, hreply, ?_⟩
    exact with_saved_decls_gen_aux_reply_err hsave hgen hdiscard

private theorem save_decls_reply_backing {ev ev' : env.Environment} {reply : DeclMapReply}
    {saved : env.SavedDecls} (hreply : ArcReplyOK ev.decls reply)
    (hsave : saveDeclsReply ev reply = .ok (saved, ev')) :
    ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern ∧
      ev'.name_map = ev.name_map ∧
      (alloc.sync.Arc.deref ev'.decls).flat = (alloc.sync.Arc.deref ev.decls).flat ∧
      (saved.map = none ∨ saved.map = some ev.decls) ∧ ev'.written = ev.written := by
  obtain ⟨o, back⟩ := reply
  cases o with
  | none =>
    have hb : back none = ev.decls := hreply.2 rfl
    unfold saveDeclsReply at hsave
    obtain ⟨⟨label, ledger⟩, _, hsave⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsave
    simp only [hb, lift, alloc.sync.Arc.clone, bind_ok] at hsave
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsave)
    exact ⟨rfl, rfl, rfl, rfl, rfl, .inr rfl, rfl⟩
  | some decls =>
    obtain ⟨heq, hb⟩ := hreply.1 decls rfl
    change ∀ y, back (some y) = y at hb
    subst decls
    unfold saveDeclsReply at hsave
    obtain ⟨begun, hbegin, hsave⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hsave
    simp only [hb, lift, bind_ok] at hsave
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsave)
    exact ⟨rfl, rfl, rfl, rfl, Leap.Image.map_begin_flat hbegin, .inl rfl, rfl⟩

private theorem restore_decls_backing {ev restored : env.Environment} {saved : env.SavedDecls}
    {origDecls : alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl))}
    (hsaved : saved.map = none ∨ saved.map = some origDecls)
    (hrestore : env.Environment.restore_decls ev saved = .ok restored) :
    restored.name_map = ev.name_map ∧
      ((alloc.sync.Arc.deref restored.decls).flat = (alloc.sync.Arc.deref ev.decls).flat ∨
        restored.decls = origDecls) := by
  unfold env.Environment.restore_decls at hrestore
  cases hmap : saved.map with
  | none =>
    rw [hmap] at hrestore
    simp only [lift, alloc.sync.Arc.make_mut, bind_ok] at hrestore
    obtain ⟨_, _, hrestore⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrestore
    obtain ⟨rolled, hroll, hrestore⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrestore
    cases Result.ok_injective hrestore
    exact ⟨rfl, .inl (Leap.Image.map_rollback_flat hroll)⟩
  | some map =>
    rw [hmap] at hrestore hsaved
    obtain ⟨_, _, hrestore⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrestore
    cases Result.ok_injective hrestore
    rcases hsaved with h | h
    · cases h
    · exact ⟨rfl, .inr (Option.some.inj h)⟩

/-- Callback-free composite bridge from an accepted twin `with_saved_decls` run (`generate_nested` auxiliary save)
to the single-reply model `withSavedDeclsGenAuxReply`, discharging the auxiliary replay internally via
`inductive_generate_auxiliary_accepted`. -/
theorem with_saved_decls_gen_aux_accepted_of_twin {s s' : parse.Input}
    {cap cap' : inductive.generate_nested.closure_1}
    {val : Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (terms : TermsFlatWF s.t) (levelMap : Layered.Nbe.LevelMapFlatOK s.t.u)
    (names : ArenaWF s.env.names)
    (nameKeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (nameIntern : ∀ fm, s.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord fm.deref.entries)
    (decls : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (nameMap : NameMapFlatOK s.env)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK Leap.Host.Accessors.GetKind.VecU64.kind.record s.views.closures)
    (storeLevels : ArenaWF cap.2.1.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK cap.2.1.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).entry q = .ok ((.Ok val, s', cap'), rest)) :
    ∃ reply, ArcReplyOK s.env.decls reply ∧ withSavedDeclsGenAuxReply reply s cap = .ok (.Ok val, s', cap') := by
  refine with_saved_decls_gen_aux_of_twin legal run fun saved ev reply q₁ mid r₁ s₁ checks₁ hreply hsave legal₁ auxRun hr₁ => ?_
  subst hr₁
  obtain ⟨hnames, hkeys, hintern, hnm, hdecls, hsaved, _⟩ := save_decls_reply_backing hreply hsave
  obtain ⟨hgen, hviews1, hnm1, hdecls1⟩ := inductive_generate_auxiliary_accepted
    (input := { s with env := ev, transaction_failed := true })
    terms levelMap (by rw [hnames]; exact names) (by rw [hkeys]; exact nameKeys)
    (fun fm hfm => nameIntern fm (by rw [← hintern]; exact hfm))
    (fun fm hfm => decls fm (by rw [← hdecls]; exact hfm))
    (fun fm hfm => nameMap fm (by rw [← hnm]; exact hfm))
    closures storeLevels storeMap legal₁ auxRun
  dsimp only at hviews1 hnm1 hdecls1
  change (alloc.sync.Arc.deref s₁.env.name_map).flat = (alloc.sync.Arc.deref ev.name_map).flat at hnm1
  refine ⟨hgen, fun _ _ restored hrestore => ?_⟩
  obtain ⟨hnmR, hdeclsR⟩ := restore_decls_backing hsaved hrestore
  refine ⟨?_, ?_, ?_⟩
  · intro m hm fm hfm
    have hmEq : m = alloc.sync.Arc.deref restored.name_map := (Result.ok_injective hm).symm
    rw [hmEq, hnmR] at hfm
    exact nameMap fm (by rw [← hnm, ← hnm1]; exact hfm)
  · intro m hm fm hfm
    have hmEq : m = alloc.sync.Arc.deref restored.decls := (Result.ok_injective hm).symm
    rw [hmEq] at hfm
    rcases hdeclsR with hflat | horig
    · exact decls fm (by rw [← hdecls, ← hdecls1, ← hflat]; exact hfm)
    · rw [horig] at hfm
      exact decls fm hfm
  · intro current hcur
    rw [hviews1] at hcur ⊢
    exact closures current hcur

/-! ### Twin polling physical refusal frames for `generate_auxiliary` -/

private structure CheckerTwinPhysPost (rows : U32 → Option env.Decl) (en en' : nbe.Engine) : Prop where
  phys : EnginePhysRunPost rows en en'
  term : TermFrameRunPost Layered.Session.TermsFlatBasesKept en en'
  utf8 : StrsUtf8 en.t → StrsUtf8 en'.t

private theorem CheckerTwinPhysPost.refl {rows : U32 → Option env.Decl} {en : nbe.Engine}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en) :
    CheckerTwinPhysPost rows en en :=
  ⟨⟨hp, TermsPrefix.refl _, rfl, rfl, id⟩,
   ⟨wf, mode, checkerBackingFrame.sameStores rfl rfl, checkerPackedBases.sameStores rfl rfl⟩,
   id⟩

private theorem CheckerTwinPhysPost.trans {rows : U32 → Option env.Decl} {a b c : nbe.Engine}
    (h1 : CheckerTwinPhysPost rows a b) (h2 : CheckerTwinPhysPost rows b c) :
    CheckerTwinPhysPost rows a c :=
  ⟨⟨h2.phys.1, h1.phys.2.1.trans h2.phys.2.1, h2.phys.2.2.1.trans h1.phys.2.2.1,
    h2.phys.2.2.2.1.trans h1.phys.2.2.2.1, fun hn => h2.phys.2.2.2.2 (h1.phys.2.2.2.2 hn)⟩,
   ⟨h2.term.wf, h2.term.mode, h1.term.backing.trans h2.term.backing,
    checkerPackedBases.trans h1.term.kept h2.term.kept⟩,
   h2.utf8 ∘ h1.utf8⟩

private theorem CheckerTwinPhysPost.of_terms_eq {rows : U32 → Option env.Decl} {en en' : nbe.Engine}
    (hphys : EnginePhysRunPost rows en en') (hwf : EvalTransferWF en') (hmode : HasRecMode false en')
    (ht : en'.t = en.t) :
    CheckerTwinPhysPost rows en en' :=
  ⟨hphys,
   ⟨hwf, hmode, by rw [ht]; exact checkerBackingFrame.sameStores rfl rfl,
    by rw [ht]; exact checkerPackedBases.sameStores rfl rfl⟩,
   by intro h; unfold StrsUtf8 at h ⊢; rwa [ht]⟩

private theorem CheckerTwinPhysPost.hints {rows : U32 → Option env.Decl} {a b : nbe.Engine}
    (h : CheckerTwinPhysPost rows a b) (hh : HintBasesUnpacked a.t.scope.hints) :
    HintBasesUnpacked b.t.scope.hints :=
  h.term.backing.hintBasesUnpacked hh

private theorem verdict_twin_phys {α : Type} {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {r0 : core.result.Result α nbe.Fail}
    {r : core.result.Result α (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (workerVerdictBody en r0).eval (workerVerdictBody en r0).entry q = .ok ((r, en'), rest)) :
    CheckerTwinPhysPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨hpost, hstrs, -, -, -⟩ := diagnostic_verdict_phys_frameP (rows := rows) wf hp legal run
  have hterm := verdict_run_post checkerPackedBases wf mode hints legal (workerVerdictBody en r0) rfl run
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨⟨hpost.1, hterm, by intro h; unfold StrsUtf8 at h ⊢; rwa [hstrs]⟩, allReplies_suffix (cut ▸ legal)⟩

private theorem engine_eval_term_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.eval_term en e).eval
      (Twin.Body.Kernel.nbe.Engine.eval_term en e).entry q = .ok ((r, en'), rest)) :
    CheckerTwinPhysPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, stepRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, cut⟩ := body_prefix _ _ stepRun
  have legU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (cut.symm ▸ List.mem_append_left after hx)
  have legA := allReplies_suffix (cut ▸ legal)
  obtain ⟨hpost1, ht1⟩ := engine_eval_worker_phys_runP (rows := rows) wf hp legU (body_truncate _ (cut ▸ stepRun))
  have stepRun' := stepRun
  rw [Twin.Body.Kernel.nbe.Engine.eval.eq_body] at stepRun'
  have hmode1 := ((l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Twin.Body.Kernel.nbe.Engine.eval.index (en, nbe.ROOT, e) q (r0, mid) after stepRun').2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial⟩ false ⟨mode, trivial, trivial⟩).2.2
  have p1 : CheckerTwinPhysPost rows en mid := .of_terms_eq hpost1.1 hpost1.2.2.1 hmode1 ht1
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at vRun
  obtain ⟨p2, legR⟩ := verdict_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) legA vRun
  exact ⟨p1.trans p2, legR⟩

private theorem engine_infer_term_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {checked : Bool} {e : U32}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.infer_term en checked e).eval
      (Twin.Body.Kernel.nbe.Engine.infer_term en checked e).entry q = .ok ((r, en'), rest)) :
    CheckerTwinPhysPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, stepRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, cut⟩ := body_prefix _ _ stepRun
  have legU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (cut.symm ▸ List.mem_append_left after hx)
  have legA := allReplies_suffix (cut ▸ legal)
  obtain ⟨hpost1, ht1⟩ := engine_infer_worker_phys_runP (rows := rows) wf hp legU (body_truncate _ (cut ▸ stepRun))
  have stepRun' := stepRun
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at stepRun'
  have hmode1 := ((l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Twin.Body.Kernel.nbe.Engine.infer.index (en, checked, nbe.ROOT, e) q (r0, mid) after stepRun').2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial, trivial, trivial⟩ false
      ⟨mode, trivial, trivial, trivial⟩).2.2
  have p1 : CheckerTwinPhysPost rows en mid := .of_terms_eq hpost1.1 hpost1.2.2.1 hmode1 ht1
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at vRun
  obtain ⟨p2, legR⟩ := verdict_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) legA vRun
  exact ⟨p1.trans p2, legR⟩

private theorem engine_weak_head_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result nbe.V (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.weak_head en v).eval
      (Twin.Body.Kernel.nbe.Engine.weak_head en v).entry q = .ok ((r, en'), rest)) :
    CheckerTwinPhysPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.weak_head.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, stepRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, cut⟩ := body_prefix _ _ stepRun
  have legU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (cut.symm ▸ List.mem_append_left after hx)
  have legA := allReplies_suffix (cut ▸ legal)
  obtain ⟨hpost1, ht1⟩ := engine_whnf_worker_phys_runP (rows := rows) wf hp legU (body_truncate _ (cut ▸ stepRun))
  have stepRun' := stepRun
  rw [Twin.Body.Kernel.nbe.Engine.whnf.eq_body] at stepRun'
  have hmode1 := ((l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Twin.Body.Kernel.nbe.Engine.whnf.index (en, v) q (r0, mid) after stepRun').2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial⟩ false ⟨mode, trivial⟩).2.2
  have p1 : CheckerTwinPhysPost rows en mid := .of_terms_eq hpost1.1 hpost1.2.2.1 hmode1 ht1
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at vRun
  obtain ⟨p2, legR⟩ := verdict_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) legA vRun
  exact ⟨p1.trans p2, legR⟩

private theorem engine_types_agree_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {x y : nbe.V}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.types_agree en x y).eval
      (Twin.Body.Kernel.nbe.Engine.types_agree en x y).entry q = .ok ((r, en'), rest)) :
    CheckerTwinPhysPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, stepRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, cut⟩ := body_prefix _ _ stepRun
  have legU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (cut.symm ▸ List.mem_append_left after hx)
  have legA := allReplies_suffix (cut ▸ legal)
  obtain ⟨hpost1, ht1⟩ := engine_conv_entry_worker_phys_runP (rows := rows) wf hp legU (body_truncate _ (cut ▸ stepRun))
  have hmode1 := (conv_entry_rec_uncond false wf mode legal stepRun).2.2
  have p1 : CheckerTwinPhysPost rows en mid := .of_terms_eq hpost1.1 hpost1.2.2.1 hmode1 ht1
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1581052555.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at vRun
  obtain ⟨p2, legR⟩ := verdict_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) legA vRun
  exact ⟨p1.trans p2, legR⟩

private theorem engine_read_back_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.read_back en v).eval
      (Twin.Body.Kernel.nbe.Engine.read_back en v).entry q = .ok ((r, en'), rest)) :
    CheckerTwinPhysPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.read_back.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, quoteRun, vRun⟩ := body_bind_ok run
  obtain ⟨used, cut⟩ := body_prefix _ _ quoteRun
  have legU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (cut.symm ▸ List.mem_append_left after hx)
  have legA := allReplies_suffix (cut ▸ legal)
  obtain ⟨hpost1, hstrs1, -⟩ := engine_quote_worker_phys_runP (rows := rows) wf hp legU (body_truncate _ (cut ▸ quoteRun))
  have hterm1 := engine_quote_term_frame_run checkerPackedBases wf mode hints legal quoteRun
  have p1 : CheckerTwinPhysPost rows en mid := ⟨hpost1.1, hterm1, by intro h; unfold StrsUtf8 at h ⊢; rwa [hstrs1]⟩
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i1271201899.LeapRefinement.Host.Twin.Bodies.L022_1.eq_body] at vRun
  obtain ⟨p2, legR⟩ := verdict_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) legA vRun
  exact ⟨p1.trans p2, legR⟩

private theorem engine_is_sort_zero_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hints : HintBasesUnpacked en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.nbe.Engine.is_sort_zero en v).eval
      (Twin.Body.Kernel.nbe.Engine.is_sort_zero en v).entry q = .ok ((r, en'), rest)) :
    CheckerTwinPhysPost rows en en' ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.nbe.Engine.is_sort_zero.eq_body] at run
  obtain ⟨⟨r0, mid⟩, after, stepRun, run⟩ := body_bind_ok run
  obtain ⟨used, cut⟩ := body_prefix _ _ stepRun
  have legU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (cut.symm ▸ List.mem_append_left after hx)
  have legA := allReplies_suffix (cut ▸ legal)
  obtain ⟨hpost1, ht1⟩ := engine_whnf_worker_phys_runP (rows := rows) wf hp legU (body_truncate _ (cut ▸ stepRun))
  have stepRun' := stepRun
  rw [Twin.Body.Kernel.nbe.Engine.whnf.eq_body] at stepRun'
  have hmode1 := ((l014_rec_uncond own en.t en.env en.context (WF.EvalTransferWF.toStatic wf)
    Twin.Body.Kernel.nbe.Engine.whnf.index (en, v) q (r0, mid) after stepRun').2 legal
      ⟨⟨rfl, rfl, rfl, wf.storeLevelsWF, wf.storeLevelMapFlat⟩, trivial⟩ false ⟨mode, trivial⟩).2.2
  have p1 : CheckerTwinPhysPost rows en mid := .of_terms_eq hpost1.1 hpost1.2.2.1 hmode1 ht1
  obtain ⟨⟨r1, en2⟩, after2, vRun, run⟩ := body_bind_ok run
  rw [Twin.Body.Kernel.nbe.diagnostic.verdict.i596844599.LeapRefinement.Host.Twin.Bodies.L022_0.eq_body] at vRun
  obtain ⟨p2, leg2⟩ := verdict_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) legA vRun
  have p12 := p1.trans p2
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p12, leg2⟩
  | Ok val =>
    obtain ⟨v1, _, run⟩ := body_bind_lift_ok run
    obtain ⟨v2, _, run⟩ := body_bind_lift_ok run
    cases v2 with
    | «Sort» l =>
      obtain ⟨⟨b, en3⟩, after3, leqRun, run⟩ := body_bind_ok run
      have hsrc := Leap.Host.Transfer.nbe.Engine.level_eq_src p12.term.wf.storeLevelsWF leg2 leqRun
      obtain ⟨_, cut3⟩ := body_prefix _ _ leqRun
      have leg3 := allReplies_suffix (cut3 ▸ leg2)
      have hmode3 : HasRecMode false en3 := by
        unfold nbe.Engine.level_eq at hsrc
        split at hsrc
        · cases Result.ok_injective hsrc; exact p12.term.mode
        · obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
          obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
          obtain ⟨cached, _, hsrc⟩ := bind_eq_ok hsrc
          cases cached with
          | some _ => cases Result.ok_injective hsrc; exact p12.term.mode
          | none =>
            obtain ⟨_, _, hsrc⟩ := bind_eq_ok hsrc
            obtain ⟨⟨_, _⟩, _, hsrc⟩ := bind_eq_ok hsrc
            cases Result.ok_injective hsrc; exact p12.term.mode
      have hzeroRun : (Twin.Body.Kernel.nbe.Engine.is_level_zero en2 l).eval
          (Twin.Body.Kernel.nbe.Engine.is_level_zero en2 l).entry after2 = .ok ((b, en3), after3) := by
        rw [Twin.Body.Kernel.nbe.Engine.is_level_zero.eq_body]
        exact leqRun
      obtain ⟨hpost3, ht3⟩ := engine_is_level_zero_worker_phys_runP (rows := rows)
        p12.term.wf p12.phys.1 leg2 hzeroRun
      have p3 : CheckerTwinPhysPost rows en2 en3 := .of_terms_eq hpost3.1 hpost3.2.2.1 hmode3 ht3
      cases b <;> (obtain ⟨hret, rfl⟩ := body_lift_ok run; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret); exact ⟨p12.trans p3, leg3⟩)
    | _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p12, leg2⟩

private theorem checker_infer_sort_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).eval
      (Twin.Body.Kernel.check.Checker.infer_sort ck e check1).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨used, cut⟩ := body_prefix _ _ run
  have legU : AllReplies (LegalReply pureClosures own) used :=
    fun x hx => legal x (cut.symm ▸ List.mem_append_left rest hx)
  have runU := body_truncate _ (cut ▸ run)
  have p1 := (checker_infer_sort_phys_run (rows := rows) wf hp legU runU).1
  have p2 := checker_infer_sort_term_frame_run checkerPackedBases wf mode hints legU runU
  have p3 := checker_infer_sort_term_frame_run checkerUtf8Frame wf mode hints legU runU
  exact ⟨⟨p1, p2, p3.kept⟩, allReplies_suffix (cut ▸ legal)⟩

private theorem checker_defeq_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {a b : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.defeq ck a b).eval
      (Twin.Body.Kernel.check.Checker.defeq ck a b).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.defeq.eq_body] at run
  obtain ⟨⟨r1, en1⟩, _, e1Run, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := engine_eval_term_twin_phys (rows := rows) wf hp mode hints legal e1Run
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, leg1⟩
  | Ok v1 =>
    obtain ⟨⟨r2, en2⟩, _, e2Run, run⟩ := body_bind_ok run
    obtain ⟨p2, leg2⟩ := engine_eval_term_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg1 e2Run
    have p12 := p1.trans p2
    cases r2 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p12, leg2⟩
    | Ok v2 =>
      obtain ⟨⟨r3, en3⟩, _, taRun, run⟩ := body_bind_ok run
      obtain ⟨p3, leg3⟩ := engine_types_agree_twin_phys (rows := rows) p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints) leg2 taRun
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p12.trans p3, leg3⟩

private theorem checker_certify_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e w : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.certify ck e w).eval
      (Twin.Body.Kernel.check.Checker.certify ck e w).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.certify.eq_body] at run
  by_cases heq : w = e
  · replace run := (body_dite_pos heq).symm.trans run
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨.refl wf hp mode, legal⟩
  · replace run := (body_dite_neg heq).symm.trans run
    obtain ⟨⟨r1, ck1⟩, _, s1Run, run⟩ := body_bind_ok run
    obtain ⟨p1, leg1⟩ := checker_infer_sort_twin_phys (rows := rows) wf hp mode hints legal s1Run
    cases r1 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p1, leg1⟩
    | Ok _ =>
      obtain ⟨⟨r2, ck2⟩, _, s2Run, run⟩ := body_bind_ok run
      obtain ⟨p2, leg2⟩ := checker_infer_sort_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg1 s2Run
      have p12 := p1.trans p2
      cases r2 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨p12, leg2⟩
      | Ok _ =>
        obtain ⟨⟨r3, ck3⟩, _, dRun, run⟩ := body_bind_ok run
        obtain ⟨p3, leg3⟩ := checker_defeq_twin_phys (rows := rows) p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints) leg2 dRun
        have p123 := p12.trans p3
        cases r3 with
        | Err _ =>
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨p123, leg3⟩
        | Ok val =>
          cases val with
          | true =>
            obtain ⟨hret, rfl⟩ := body_lift_ok run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
            exact ⟨p123, leg3⟩
          | false =>
            obtain ⟨hret, rfl⟩ := body_lift_ok run
            obtain ⟨_, _, hret⟩ := bind_eq_ok hret
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
            exact ⟨p123, leg3⟩

private theorem checker_reduce_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.reduce ck e).eval
      (Twin.Body.Kernel.check.Checker.reduce ck e).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.reduce.eq_body] at run
  obtain ⟨b, _, whnfRun, run⟩ := body_bind_ok run
  obtain ⟨_, cut0⟩ := body_prefix _ _ whnfRun
  have leg0 := allReplies_suffix (cut0 ▸ legal)
  cases b with
  | true =>
    replace run := (body_dite_pos rfl).symm.trans run
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨.refl wf hp mode, leg0⟩
  | false =>
    replace run := (body_dite_neg (by decide)).symm.trans run
    obtain ⟨⟨r1, en1⟩, _, eRun, run⟩ := body_bind_ok run
    obtain ⟨p1, leg1⟩ := engine_eval_term_twin_phys (rows := rows) wf hp mode hints leg0 eRun
    cases r1 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p1, leg1⟩
    | Ok v1 =>
      obtain ⟨⟨r2, en2⟩, _, wRun, run⟩ := body_bind_ok run
      obtain ⟨p2, leg2⟩ := engine_weak_head_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg1 wRun
      have p12 := p1.trans p2
      cases r2 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨p12, leg2⟩
      | Ok v2 =>
        obtain ⟨⟨r3, en3⟩, _, rbRun, run⟩ := body_bind_ok run
        obtain ⟨p3, leg3⟩ := engine_read_back_twin_phys (rows := rows) p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints) leg2 rbRun
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨p12.trans p3, leg3⟩

private theorem checker_whnf_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.whnf ck e).eval
      (Twin.Body.Kernel.check.Checker.whnf ck e).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.whnf.eq_body] at run
  obtain ⟨⟨r1, ck1⟩, _, redRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := checker_reduce_twin_phys (rows := rows) wf hp mode hints legal redRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, leg1⟩
  | Ok w =>
    obtain ⟨⟨r2, ck2⟩, _, certRun, run⟩ := body_bind_ok run
    obtain ⟨p2, leg2⟩ := checker_certify_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg1 certRun
    cases r2 <;> (obtain ⟨hret, rfl⟩ := body_lift_ok run; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret); exact ⟨p1.trans p2, leg2⟩)

private theorem checker_infer_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {check1 : Bool}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.infer ck e check1).eval
      (Twin.Body.Kernel.check.Checker.infer ck e check1).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.infer.eq_body] at run
  obtain ⟨⟨r1, en1⟩, _, infRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := engine_infer_term_twin_phys (rows := rows) wf hp mode hints legal infRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, leg1⟩
  | Ok v1 =>
    obtain ⟨⟨r2, en2⟩, _, rbRun, run⟩ := body_bind_ok run
    obtain ⟨p2, leg2⟩ := engine_read_back_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg1 rbRun
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1.trans p2, leg2⟩

private theorem checker_ensure_sort_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.ensure_sort ck e).eval
      (Twin.Body.Kernel.check.Checker.ensure_sort ck e).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.ensure_sort.eq_body] at run
  obtain ⟨⟨r1, ck1⟩, _, wRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := checker_whnf_twin_phys (rows := rows) wf hp mode hints legal wRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, leg1⟩
  | Ok val =>
    obtain ⟨s, _, run⟩ := body_bind_lift_ok run
    obtain ⟨nv, _, vnRun, run⟩ := body_bind_ok run
    obtain ⟨_, cutV⟩ := body_prefix _ _ vnRun
    have legV := allReplies_suffix (cutV ▸ leg1)
    cases nv with
    | «Sort» l =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p1, legV⟩
    | _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p1, legV⟩

private theorem checker_is_prop_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.is_prop ck e).eval
      (Twin.Body.Kernel.check.Checker.is_prop ck e).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.is_prop.eq_body] at run
  obtain ⟨⟨r1, en1⟩, _, infRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := engine_infer_term_twin_phys (rows := rows) wf hp mode hints legal infRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, leg1⟩
  | Ok v1 =>
    obtain ⟨⟨r2, en2⟩, _, szRun, run⟩ := body_bind_ok run
    obtain ⟨p2, leg2⟩ := engine_is_sort_zero_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg1 szRun
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1.trans p2, leg2⟩

private theorem view_node_pi_bounds {t : term.Terms} {e a b : U32}
    (ht : TermsPhysOK t) (hview : scope_backend.Storage.view_node t.scope e = .ok (.Pi a b)) :
    e.val < termLen t.scope ∧ a.val < termLen t.scope ∧ b.val < termLen t.scope := by
  have hviewOrig := hview
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed at hview
  obtain ⟨idx, hcast, hview⟩ := bind_eq_ok hview
  obtain ⟨p, hp, _⟩ := bind_eq_ok hview
  have hc : arenaCell t.scope.packed e.val = some p := by
    cases Result.ok_injective hcast
    rw [← cast_usize_val e]
    exact ht.store.terms.store.packed.arenaCell_of_packed_uncached hp
  have he : e.val < termLen t.scope := ht.store.terms.store.packed.some_lt hc
  obtain ⟨raw, hraw⟩ := ht.store.terms.decodes e he
  obtain ⟨nd, hnd⟩ := rawTermDenotes_cell hraw
  have heq := Layered.Check.view_node_cell ht.store.terms.store.packed ht.store.terms.store.extra hviewOrig hnd
  rw [heq] at hnd
  cases hraw with
  | pi hcell ha hb =>
    rw [hnd] at hcell
    cases Option.some.inj hcell
    obtain ⟨_, hca⟩ := rawTermDenotes_cell ha
    obtain ⟨_, hcb⟩ := rawTermDenotes_cell hb
    exact ⟨he, termCell_some_lt ht.store.terms.store.packed hca,
      termCell_some_lt ht.store.terms.store.packed hcb⟩
  | bound hcell | free hcell | sort hcell | const hcell | app hcell _ _
  | lam hcell _ _ | letE hcell _ _ _ | proj hcell _ | natLit hcell | strLit hcell =>
    rw [hnd] at hcell
    cases hcell

private theorem pi_err_lift_ok {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck1 ck' : check.Checker}
    {r : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    {α₁ α₂ α₃ α₄ α₅ : Type}
    {m1 : Result α₁} {m2 : α₁ → Result α₂} {m3 : α₁ → α₂ → Result α₃}
    {m4 : α₁ → α₂ → α₃ → Result α₄} {m5 : α₁ → α₂ → α₃ → α₄ → Result α₅}
    {m6 : α₁ → α₂ → α₃ → α₄ → α₅ → Result (error_ast.Error error.Diagnostic)}
    (p1 : CheckerTwinPhysPost rows ck.en ck1.en)
    (legV : AllReplies (LegalReply pureClosures own) q)
    (run : (Body.lift (do
      let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2
      let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4
      let e1 ← m6 x1 x2 x3 x4 x5
      Result.ok (core.result.Result.Err e1, ck1))).eval
      (Body.lift (do
      let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2
      let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4
      let e1 ← m6 x1 x2 x3 x4 x5
      Result.ok (core.result.Result.Err e1, ck1))).entry q = Result.ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ val a b, r = .Ok (val, a, b) →
        val.val < termLen ck'.en.t.scope ∧ a.val < termLen ck'.en.t.scope ∧ b.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨fin, rfl⟩ := body_lift_ok run
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  obtain ⟨_, _, fin⟩ := bind_eq_ok fin
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
  exact ⟨p1, fun _ _ _ h => (by cases h), legV⟩

private theorem checker_pi_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32}
    {r : core.result.Result (U32 × U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.pi ck e).eval
      (Twin.Body.Kernel.check.Checker.pi ck e).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ val a b, r = .Ok (val, a, b) →
        val.val < termLen ck'.en.t.scope ∧ a.val < termLen ck'.en.t.scope ∧ b.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.pi.eq_body] at run
  obtain ⟨⟨r1, ck1⟩, _, wRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := checker_whnf_twin_phys (rows := rows) wf hp mode hints legal wRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, fun _ _ _ h => (by cases h), leg1⟩
  | Ok val =>
    dsimp only at run
    obtain ⟨s, hs, run⟩ := body_bind_lift_ok run
    change Result.ok ck1.en.t.scope = Result.ok s at hs
    cases Result.ok_injective hs
    obtain ⟨nv, _, vnRun, run⟩ := body_bind_ok run
    obtain ⟨_, cutV⟩ := body_prefix _ _ vnRun
    have legV := allReplies_suffix (cutV ▸ leg1)
    cases nv with
    | Pi a b =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      have hvSrc := scope_backend.Storage.view_node_flat_src p1.term.wf.storeWF.packed.base
        p1.term.wf.storeWF.extra.base leg1 vnRun
      have hb := view_node_pi_bounds p1.phys.1.terms hvSrc
      exact ⟨p1, fun _ _ _ h => by cases h; exact hb, legV⟩
    | _ => exact pi_err_lift_ok p1 legV run

private theorem engine_infer_bound_of_run {own : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {checked : Bool} {env1 : nbe.EnvId} {e : U32}
    {res : core.result.Result nbe.V nbe.Fail}
    (hp : EngineTermsPhysOK en) (hleg : AllReplies (LegalReply pureClosures own) q)
    (hrun : (Twin.Body.Kernel.nbe.Engine.infer en checked env1 e).eval
      (Twin.Body.Kernel.nbe.Engine.infer en checked env1 e).entry q = .ok ((res, en'), rest)) :
    e.val < termLen en.t.scope := by
  rw [Twin.Body.Kernel.nbe.Engine.infer.eq_body] at hrun
  obtain ⟨calls, _, hstep⟩ := Body.mutual_local_run _ hrun
  erw [show Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members Twin.Body.Kernel.nbe.Engine.infer.index =
    Twin.Body.Kernel.nbe.Engine.infer.member from member_eq% Twin.Body.Kernel.nbe.Engine.infer.index] at hstep
  unfold Twin.Body.Kernel.nbe.Engine.infer.member at hstep
  obtain ⟨view, hview, hstep⟩ := bind_lift_ok hstep
  obtain ⟨pn, _, hpn, _⟩ := bind_body_ok hstep
  have hv := nbe.Engine.view.phys_kept en.t en view hview hp.terms hp.keeps
  have hsrc := Leap.Host.Transfer.nbe.View.impl.packed_src
    (hv.1 ▸ hp.terms.store.terms.store.packed) hleg hpn
  exact hp.terms.store.terms.store.packed.some_lt (view_packed_cell hsrc hv hp.terms)

private theorem checker_withTerms_phys {rows : U32 → Option env.Decl} {en : nbe.Engine} {t' : term.Terms}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (ht : TermsPhysOK t') (hpre : TermsPrefix en.t t')
    (hback : TermsBackingKept en.t t') (hflat : Layered.Session.TermsFlatBasesKept en.t t')
    (hutf8 : StrsUtf8 en.t → StrsUtf8 t')
    (hnames : TermNamesIn en.t en.env.names → TermNamesIn t' en.env.names) :
    CheckerTwinPhysPost rows en { en with t := t' } := by
  have hle : termLen en.t.scope ≤ termLen t'.scope :=
    termLen_le_of_prefix hp.terms.store.terms.store ht.store.terms.store hpre
  have hp' : EngineTermsPhysOK { en with t := t' } :=
    { terms := ht
      storeTerms := hp.storeTerms.mono hle
      locals := fun p hp' => ⟨(hp.locals p hp').1.trans_le hle, fun v hv => ((hp.locals p hp').2 v hv).trans_le hle⟩
      frozen := ⟨hp.frozen.1.trans hpre.packed, hp.frozen.2.trans hpre.extra⟩
      failureExpr := fun f hf => (hp.failureExpr f hf).mono hle }
  have wf' : EvalTransferWF { en with t := t' } :=
    { storeWF := ht.store.terms.store
      termLevelsWF := ht.levels.mem
      termLevelMapFlat := fun fm hfm => wf.termLevelMapFlat fm (hflat.2.2.2.2.2.2.2.2.symm.trans hfm)
      namesWF := wf.namesWF
      declsFlat := wf.declsFlat
      nameMapFlat := wf.nameMapFlat
      storeLevelsWF := wf.storeLevelsWF
      storeLevelMapFlat := wf.storeLevelMapFlat }
  exact ⟨⟨hp', hpre, rfl, rfl, fun hn => { hn with tNames := hnames hn.tNames }⟩,
    ⟨wf', mode, hback, hflat⟩, hutf8⟩

private theorem terms_node_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {nd : expr_ast.Node} {out : U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hnd : NodeNamesIn (arenaLen en.env.names) nd)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.node en.t nd).eval
      (Twin.Body.Kernel.term.Terms.node en.t nd).entry q = .ok ((out, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧ out.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have hsrc := term.Terms.node_src wf.storeWF wf.termLevelsWF legal run
  obtain ⟨ht', hpre, hback, hflat, hutf8, hnames, hlt⟩ := terms_node_storage_frame hp.terms hsrc
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨checker_withTerms_phys wf hp mode ht' hpre hback hflat hutf8 (fun hn => hnames hn hnd),
    hlt, allReplies_suffix (cut ▸ legal)⟩

private theorem terms_subst_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {body arg out : U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hbody : body.val < termLen en.t.scope) (harg : arg.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst en.t body arg).eval
      (Twin.Body.Kernel.term.Terms.subst en.t body arg).entry q = .ok ((out, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧ out.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have hsrc := (terms_subst_flat_src (TermsFlatWF.of_evalTransferWF wf) legal run).1
  obtain ⟨ht', hpre, hback, hflat, hutf8, hnames, hlt⟩ := terms_subst_storage_frame hp.terms hbody harg hsrc
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨checker_withTerms_phys wf hp mode ht' hpre hback hflat hutf8 hnames,
    hlt, allReplies_suffix (cut ▸ legal)⟩

private theorem terms_subst_many_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {e out : U32} {values : Slice U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (he : e.val < termLen en.t.scope) (hvals : ∀ v ∈ values.val, v.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.subst_many en.t e values).eval
      (Twin.Body.Kernel.term.Terms.subst_many en.t e values).entry q = .ok ((out, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧ out.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have hsrc := (term.Terms.subst_many_src wf.storeWF legal run).1
  have hback := checkerBackingFrame.substMany hsrc
  have hflat := checkerPackedBases.substMany hsrc
  have hutf8 := checkerUtf8Frame.substMany hsrc
  have hphys : TermsPhysOK t' ∧ TermsPrefix en.t t' ∧ out.val < termLen t'.scope ∧
      (TermNamesIn en.t en.env.names → TermNamesIn t' en.env.names) := by
    obtain ⟨raw, heRaw⟩ := hp.terms.store.terms.decodes e he
    have hargs : ∀ v ∈ values.val, ∃ rv, RawTermDenotes (termCell en.t.scope) v rv :=
      fun v hv => hp.terms.store.terms.decodes v (hvals v hv)
    have hlist : ∃ args, List.Forall₂ (RawTermDenotes (termCell en.t.scope)) values.val args := by
      clear heRaw hsrc hback hflat hutf8
      generalize values.val = vs at hargs ⊢
      induction vs with
      | nil => exact ⟨[], .nil⟩
      | cons v vs ih =>
        obtain ⟨rv, hrv⟩ := hargs v (List.mem_cons_self ..)
        obtain ⟨rvs, hrvs⟩ := ih (fun w hw => hargs w (List.mem_cons_of_mem _ hw))
        exact ⟨rv :: rvs, .cons hrv hrvs⟩
    obtain ⟨args, hargs'⟩ := hlist
    obtain ⟨hsc, hst, hx, hr⟩ := terms_subst_many_ok hp.terms.store heRaw hargs' hsrc
    have hu : t'.u = en.t.u := by rw [hsc]
    have ht' : TermsPhysOK t' := ⟨hst, hu.symm ▸ hp.terms.levels, hp.terms.inst.scope_grow hsc hx⟩
    have hpre : TermsPrefix en.t t' :=
      ⟨arenaVals_prefix_of_extends hp.terms.store.terms.store.packed hst.terms.store.packed hx.packed,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.extra hst.terms.store.extra hx.extra,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.level_args hst.terms.store.level_args hx.level_args,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.wide_masks hst.terms.store.wide_masks hx.wide_masks,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.nats hst.terms.store.nats hx.nats,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.strs hst.terms.store.strs hx.strs, by rw [hu]⟩
    obtain ⟨_, hcell⟩ := rawTermDenotes_cell hr
    exact ⟨ht', hpre, termCell_some_lt hst.terms.store.packed hcell,
      fun hn => (terms_subst_many_phys_frame hp.terms hn he hvals hsrc).2.1⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨checker_withTerms_phys wf hp mode hphys.1 hphys.2.1 hback hflat hutf8 hphys.2.2.2,
    hphys.2.2.1, allReplies_suffix (cut ▸ legal)⟩

private theorem terms_instantiate_levels_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {e out : U32} {ps us : Slice U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (he : e.val < termLen en.t.scope) (hus : ∀ l ∈ us.val, l.val < arenaLen en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.instantiate_levels en.t e ps us).eval
      (Twin.Body.Kernel.term.Terms.instantiate_levels en.t e ps us).entry q = .ok ((out, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧ out.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have hsrc := (term.Terms.instantiate_levels_src wf.storeWF wf.termLevelsWF wf.termLevelMapFlat legal run).1
  have hback := checkerBackingFrame.instantiate hsrc
  have hflat := checkerPackedBases.instantiate hsrc
  have hutf8 := checkerUtf8Frame.instantiate hsrc
  have hphys : TermsPhysOK t' ∧ TermsPrefix en.t t' ∧ out.val < termLen t'.scope ∧
      (TermNamesIn en.t en.env.names → TermNamesIn t' en.env.names) := by
    have hlvls : ∃ vals, List.Forall₂ (Layered.Nbe.LvlEval (arenaCell en.t.u.levels)) us.val vals := by
      clear hsrc hback hflat hutf8
      generalize us.val = ls at hus ⊢
      induction ls with
      | nil => exact ⟨[], .nil⟩
      | cons l ls ih =>
        obtain ⟨vl, hvl⟩ := lvlEval_exists hp.terms.levels l.val l rfl (hus l (List.mem_cons_self ..))
        obtain ⟨vls, hvls⟩ := ih (fun x hx => hus x (List.mem_cons_of_mem _ hx))
        exact ⟨vl :: vls, .cons hvl hvls⟩
    obtain ⟨vals, hvals⟩ := hlvls
    obtain ⟨hxt, hxl, hok', hw', hinst', hden⟩ :=
      instantiate_levels_ok hp.terms.store hp.terms.levels hvals hp.terms.inst hsrc
    obtain ⟨raw, hraw⟩ := hp.terms.store.terms.decodes e he
    obtain ⟨_, hraw', -⟩ := hden raw hraw
    obtain ⟨_, hxc⟩ := rawTermDenotes_cell hraw'
    have ht' : TermsPhysOK t' := ⟨hok', hw', hinst'⟩
    have hpre : TermsPrefix en.t t' :=
      ⟨arenaVals_prefix_of_extends hp.terms.store.terms.store.packed hok'.terms.store.packed hxt.packed,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.extra hok'.terms.store.extra hxt.extra,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.level_args hok'.terms.store.level_args hxt.level_args,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.wide_masks hok'.terms.store.wide_masks hxt.wide_masks,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.nats hok'.terms.store.nats hxt.nats,
       arenaVals_prefix_of_extends hp.terms.store.terms.store.strs hok'.terms.store.strs hxt.strs,
       arenaVals_prefix_of_extends hp.terms.levels.mem hw'.mem hxl⟩
    exact ⟨ht', hpre, termCell_some_lt hok'.terms.store.packed hxc,
      fun hn => (terms_instantiate_levels_phys_frame hp.terms hn he hus hsrc).2.1⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨checker_withTerms_phys wf hp mode hphys.1 hphys.2.1 hback hflat hutf8 hphys.2.2.2,
    hphys.2.2.1, allReplies_suffix (cut ▸ legal)⟩

private theorem terms_max_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {a b out : U32} {t' : term.Terms} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.max en.t a b).eval
      (Twin.Body.Kernel.term.Terms.max en.t a b).entry q = .ok ((out, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧ AllReplies (LegalReply pureClosures own) rest := by
  have hsrc := terms_max_flat_src wf.termLevelsWF wf.termLevelMapFlat legal run
  have hlvsFromRun : Leap.Refinement.Levels.LevelArenaWF t'.u.levels ∧ ArenaExtends en.t.u.levels t'.u.levels := by
    have run' := run
    rw [Twin.Body.Kernel.term.Terms.max.eq_body] at run'
    obtain ⟨⟨_, u'⟩, _, uRun, run'⟩ := body_bind_ok run'
    obtain ⟨hret, _⟩ := body_lift_ok run'
    obtain ⟨_, htEq⟩ := Prod.mk.inj (Result.ok_injective hret)
    rw [Twin.Body.Kernel.term.Universes.max.eq_body] at uRun
    obtain ⟨⟨_, lvs, mp⟩, _, mxRun, uRun⟩ := body_bind_ok uRun
    obtain ⟨huret, _⟩ := body_lift_ok uRun
    obtain ⟨_, _, huret⟩ := bind_eq_ok huret
    obtain ⟨_, huEq⟩ := Prod.mk.inj (Result.ok_injective huret)
    have hpost := (verified_level_store_make_max_frameP hp.terms.levels legal mxRun).1
    have hu' : t'.u.levels = lvs := by rw [← htEq, ← huEq]
    rw [hu']
    exact ⟨hpost.wf, hpost.ext⟩
  unfold term.Terms.max term.Universes.max at hsrc
  obtain ⟨⟨u_out, u'⟩, hu_call, hsrc⟩ := bind_eq_ok hsrc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsrc)
  obtain ⟨⟨o, lvs, mp⟩, hmx, hu_call⟩ := bind_eq_ok hu_call
  obtain ⟨i1, hexp, hu_call⟩ := bind_eq_ok hu_call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hu_call)
  have ho : o = some i1 := by
    unfold core.option.Option.expect at hexp
    cases o with
    | none => simp at hexp
    | some v => cases Result.ok_injective hexp; rfl
  subst ho
  have hstep : TermsPhysOK { en.t with u := { levels := lvs, map := mp } } ∧
      TermsPrefix en.t { en.t with u := { levels := lvs, map := mp } } ∧
      TermsBackingKept en.t { en.t with u := { levels := lvs, map := mp } } ∧
      Layered.Session.TermsFlatBasesKept en.t { en.t with u := { levels := lvs, map := mp } } ∧
      (TermNamesIn en.t en.env.names → TermNamesIn { en.t with u := { levels := lvs, map := mp } } en.env.names) := by
    have hmxOrig := hmx
    unfold verified_level_store.make_max at hmx
    split at hmx
    · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx)
      exact ⟨hp.terms, TermsPrefix.refl _, checkerBackingFrame.sameStores rfl rfl,
        checkerPackedBases.sameStores rfl rfl, id⟩
    · split at hmx
      · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx)
        exact ⟨hp.terms, TermsPrefix.refl _, checkerBackingFrame.sameStores rfl rfl,
          checkerPackedBases.sameStores rfl rfl, id⟩
      · split at hmx
        · obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmx)
          exact ⟨hp.terms, TermsPrefix.refl _, checkerBackingFrame.sameStores rfl rfl,
            checkerPackedBases.sameStores rfl rfl, id⟩
        · have hlv : term.Terms.level en.t (.Max a b) = .ok (i1, { en.t with u := { levels := lvs, map := mp } }) := by
            unfold term.Terms.level term.Universes.level core.option.Option.expect ofOption
            rw [hmx, bind_ok]
            simp only [Aeneas.Std.uncurry_apply_pair, bind_ok]
          have hback := checkerBackingFrame.level hlv
          have hflat := checkerPackedBases.level hlv
          have hpre : TermsPrefix en.t { en.t with u := { levels := lvs, map := mp } } :=
            ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _,
             List.prefix_refl _, List.prefix_refl _, arenaVals_prefix_of_extends hp.terms.levels.mem hlvsFromRun.1.mem hlvsFromRun.2⟩
          have ht' : TermsPhysOK { en.t with u := { levels := lvs, map := mp } } :=
            ⟨hp.terms.store.mono_levels hlvsFromRun.2 hlvsFromRun.1.mem, hlvsFromRun.1, hp.terms.inst.level_grow hlvsFromRun.2⟩
          exact ⟨ht', hpre, hback, hflat, fun hn => ⟨(make_max_names hp.terms.levels hn.levels hmxOrig).2, hn.nodes⟩⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨checker_withTerms_phys wf hp mode hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 id hstep.2.2.2.2,
    allReplies_suffix (cut ▸ legal)⟩

private theorem terms_app_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {f a out : U32} {t' : term.Terms} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.app en.t f a).eval
      (Twin.Body.Kernel.term.Terms.app en.t f a).entry q = .ok ((out, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧ out.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.term.Terms.app.eq_body] at run
  exact terms_node_twin_phys (nd := .App f a) wf hp mode trivial legal run

private theorem terms_constant_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {nm out : U32} {us : Slice U32} {t' : term.Terms} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hnm : nm.val < arenaLen en.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.constant en.t nm us).eval
      (Twin.Body.Kernel.term.Terms.constant en.t nm us).entry q = .ok ((out, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧ out.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.term.Terms.constant.eq_body] at run
  obtain ⟨ua, _, run⟩ := body_bind_lift_ok run
  exact terms_node_twin_phys (nd := .Const nm ua) wf hp mode hnm legal run

private theorem terms_apps_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {f out : U32} {args : Slice U32} {t' : term.Terms} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hf : f.val < termLen en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.apps en.t f args).eval
      (Twin.Body.Kernel.term.Terms.apps en.t f args).entry q = .ok ((out, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧ out.val < termLen t'.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.term.Terms.apps.eq_body] at run
  obtain ⟨iter, _, run⟩ := body_bind_lift_ok run
  rw [Twin.Body.Kernel.term.Terms.apps_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter U32 × term.Terms × U32)
      (start : Cursor pureSignature) (res : U32 × term.Terms) (finish : Cursor pureSignature) :=
    (∃ u, start = u ++ finish) ∧
      (∀ (e0 : nbe.Engine), e0.t = p.2.1 → EvalTransferWF e0 → EngineTermsPhysOK e0 → HasRecMode false e0 →
        p.2.2.val < termLen e0.t.scope →
        AllReplies (LegalReply pureClosures own) start →
        CheckerTwinPhysPost rows e0 { e0 with t := res.2 } ∧ res.1.val < termLen res.2.scope ∧
          AllReplies (LegalReply pureClosures own) finish)
  exact (Body.mutual_spec (spec := spec) _ (by
    intro _ ⟨it, t0, cur⟩ calls ih start value finish lrun
    refine ⟨member_prefix (fun j x q w r hr => (ih j x q w r hr).1) _ _ lrun,
      fun e0 ht0 wf0 hp0 mode0 hcur leg0 => ?_⟩
    obtain ⟨⟨o, it1⟩, _, lrun⟩ := bind_lift_ok lrun
    cases o with
    | none =>
      obtain ⟨hret, rfl⟩ := MBody.evalWith_lift_ok lrun
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective hret)
      rw [← h1, ← h2, ← ht0]
      exact ⟨.refl wf0 hp0 mode0, hcur, leg0⟩
    | some arg =>
      obtain ⟨⟨cur1, t1⟩, mid, appRun, lrun⟩ := bind_body_ok lrun
      have appRun' : (Twin.Body.Kernel.term.Terms.app e0.t cur arg).eval
          (Twin.Body.Kernel.term.Terms.app e0.t cur arg).entry start = .ok ((cur1, t1), mid) := by
        rw [ht0]; exact appRun
      obtain ⟨p1, hcur1, leg1⟩ := terms_app_twin_phys (rows := rows) wf0 hp0 mode0 leg0 appRun'
      obtain ⟨p2, hout, leg2⟩ := (ih () (it1, t1, cur1) mid value finish (MBody.evalWith_call_ok lrun)).2
        { e0 with t := t1 } rfl p1.term.wf p1.phys.1 p1.term.mode hcur1 leg1
      exact ⟨p1.trans p2, hout, leg2⟩)
    () (iter, en.t, f) q (out, t') rest run).2 en rfl wf hp mode hf legal

private theorem checker_local_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty out : U32} {val binder : Option U32}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hty : ty.val < termLen ck.en.t.scope) (hval : ∀ v, val = some v → v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.local ck ty val binder).eval
      (Twin.Body.Kernel.check.Checker.local ck ty val binder).entry q = .ok ((out, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ out.val < termLen ck'.en.t.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.local.eq_body] at run
  obtain ⟨⟨idx, e⟩, hpush, run⟩ := body_bind_lift_ok run
  have hpushFields : ∃ ls, e = { ck.en with locals := ls } ∧ LocalsIn ls ck.en.t.scope := by
    unfold nbe.Engine.push_local at hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
    obtain ⟨v, hv, hpush⟩ := bind_eq_ok hpush
    cases Result.ok_injective hpush
    refine ⟨v, rfl, fun p hp' => ?_⟩
    unfold alloc.vec.Vec.push at hv
    dsimp only at hv
    split at hv
    · cases Result.ok_injective hv
      rcases (by simpa using hp' : p ∈ ck.en.locals.val ∨ p = (ty, val)) with h1 | h1
      · exact hp.locals p h1
      · subst h1
        exact ⟨hty, hval⟩
    · simp at hv
  obtain ⟨ls, rfl, hloc⟩ := hpushFields
  cases binder with
  | none =>
    obtain ⟨⟨i1, t'⟩, _, nRun, run⟩ := body_bind_ok run
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    have hsrc := term.Terms.node_src wf.storeWF wf.termLevelsWF legal nRun
    obtain ⟨ht', hpre, hback, hflat, hutf8, hnames, hlt⟩ := terms_node_storage_frame hp.terms hsrc
    let e1 : nbe.Engine := { ck.en with locals := ls }
    have hpe : EngineTermsPhysOK e1 := ⟨hp.terms, hp.storeTerms, hloc, hp.frozen, hp.failureExpr⟩
    have hwfe : EvalTransferWF e1 :=
      ⟨wf.storeWF, wf.termLevelsWF, wf.termLevelMapFlat,
       wf.namesWF, wf.declsFlat, wf.nameMapFlat, wf.storeLevelsWF, wf.storeLevelMapFlat⟩
    have hmodee : HasRecMode false e1 := mode
    have hpost := checker_withTerms_phys (rows := rows) (en := e1)
      hwfe hpe hmodee ht' hpre hback hflat hutf8 (fun hn => hnames hn trivial)
    obtain ⟨_, cut⟩ := body_prefix _ _ nRun
    have p0 : CheckerTwinPhysPost rows ck.en e1 :=
      .of_terms_eq ⟨hpe, TermsPrefix.refl _, rfl, rfl, fun hn => { hn with }⟩ hwfe hmodee rfl
    exact ⟨p0.trans hpost, hlt, allReplies_suffix (cut ▸ legal)⟩
  | some b =>
    obtain ⟨vb, _, run⟩ := body_bind_lift_ok run
    obtain ⟨⟨i1, t'⟩, _, nRun, run⟩ := body_bind_ok run
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    have hsrc := term.Terms.node_src wf.storeWF wf.termLevelsWF legal nRun
    obtain ⟨ht', hpre, hback, hflat, hutf8, hnames, hlt⟩ := terms_node_storage_frame hp.terms hsrc
    let e2 : nbe.Engine := { ck.en with locals := ls, local_binders := vb }
    have hpe2 : EngineTermsPhysOK e2 := ⟨hp.terms, hp.storeTerms, hloc, hp.frozen, hp.failureExpr⟩
    have hwfe2 : EvalTransferWF e2 :=
      ⟨wf.storeWF, wf.termLevelsWF, wf.termLevelMapFlat,
       wf.namesWF, wf.declsFlat, wf.nameMapFlat, wf.storeLevelsWF, wf.storeLevelMapFlat⟩
    have hmodee2 : HasRecMode false e2 := mode
    have hpost := checker_withTerms_phys (rows := rows) (en := e2)
      hwfe2 hpe2 hmodee2 ht' hpre hback hflat hutf8 (fun hn => hnames hn trivial)
    obtain ⟨_, cut⟩ := body_prefix _ _ nRun
    have p0 : CheckerTwinPhysPost rows ck.en e2 :=
      .of_terms_eq ⟨hpe2, TermsPrefix.refl _, rfl, rfl, fun hn => { hn with }⟩ hwfe2 hmodee2 rfl
    exact ⟨p0.trans hpost, hlt, allReplies_suffix (cut ▸ legal)⟩

private theorem checker_checked_local_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty : U32} {binder : Option U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.checked_local ck ty binder).eval
      (Twin.Body.Kernel.check.Checker.checked_local ck ty binder).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ out, r = .Ok out → out.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.checked_local.eq_body] at run
  obtain ⟨⟨r1, en1⟩, _, infRun, run⟩ := body_bind_ok run
  have htyBound : ty.val < termLen ck.en.t.scope := by
    have infRun' := infRun
    rw [Twin.Body.Kernel.nbe.Engine.infer_term.eq_body] at infRun'
    obtain ⟨⟨_, _⟩, _, iStep, _⟩ := body_bind_ok infRun'
    exact engine_infer_bound_of_run hp legal iStep
  obtain ⟨p1, leg1⟩ := engine_infer_term_twin_phys (rows := rows) wf hp mode hints legal infRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, fun _ h => (by cases h), leg1⟩
  | Ok _ =>
    have hty1 : ty.val < termLen en1.t.scope :=
      htyBound.trans_le (termLen_le_of_prefix hp.terms.store.terms.store p1.phys.1.terms.store.terms.store p1.phys.2.1)
    obtain ⟨⟨out, ck1⟩, _, locRun, run⟩ := body_bind_ok run
    obtain ⟨p2, hlt, leg2⟩ := checker_local_twin_phys (rows := rows) p1.term.wf p1.phys.1 p1.term.mode hty1 (fun _ h => by cases h) leg1 locRun
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1.trans p2, fun _ h => (by cases h; exact hlt), leg2⟩

private theorem checker_bind_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {vars : Slice U32} {body out : U32} {lam : Bool}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hvars : ∀ v ∈ vars.val, v.val < termLen ck.en.t.scope)
    (hbody : body.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.bind ck vars body lam).eval
      (Twin.Body.Kernel.check.Checker.bind ck vars body lam).entry q = .ok ((out, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ out.val < termLen ck'.en.t.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨hsrc, wf', -, -⟩ := checker_bind_flat_sim_gen ck.en.budget.cancel wf legal run
  have hsame : withTokenChecker ck.en.budget.cancel ck = ck := by
    cases ck with
    | mk en g =>
      cases en with
      | mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 b a25 a26 a27 a28 a29 a30 =>
        cases b; rfl
  rw [hsame] at hsrc
  obtain ⟨post, hpre, kept, hlt, keepsNames⟩ := checker_bind_frame hp hvars hbody hsrc
  have hback := checker_bind_backing hsrc
  obtain ⟨hflat, hutf8⟩ := checkerBindPacked hsrc
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  have hwt : { ck'.en with budget := { ck'.en.budget with cancel := ck.en.budget.cancel } } =
      { ck.en with t := ck'.en.t } := by
    simpa only [withTokenChecker, withToken, withTokenBudget] using kept
  have henv : ck'.en.env = ck.en.env := by simpa using congrArg nbe.Engine.env hwt
  have hctx : ck'.en.context = ck.en.context := by simpa using congrArg nbe.Engine.context hwt
  have hs : ck'.en.s = ck.en.s := by simpa using congrArg nbe.Engine.s hwt
  have hloc : ck'.en.locals = ck.en.locals := by simpa using congrArg nbe.Engine.locals hwt
  have hpk : ck'.en.packed = ck.en.packed := by simpa using congrArg nbe.Engine.packed hwt
  have hex : ck'.en.extra = ck.en.extra := by simpa using congrArg nbe.Engine.extra hwt
  have hfail : ck'.en.failure = ck.en.failure := by simpa using congrArg nbe.Engine.failure hwt
  have hpar : ck'.en.params = ck.en.params := by simpa using congrArg nbe.Engine.params hwt
  have hkn : ck'.en.known = ck.en.known := by simpa using congrArg nbe.Engine.known hwt
  have hnat : ck'.en.native = ck.en.native := by simpa using congrArg nbe.Engine.native hwt
  have hpost' : EngineTermsPhysOK ck'.en :=
    ⟨post.terms, hs.symm ▸ post.storeTerms, hloc.symm ▸ post.locals,
     ⟨hpk.symm ▸ post.frozen.1, hex.symm ▸ post.frozen.2⟩, hfail.symm ▸ post.failureExpr⟩
  have hmode' : HasRecMode false ck'.en := by
    have hwant : ck'.en.wanted = ck.en.wanted := by simpa using congrArg nbe.Engine.wanted hwt
    exact ⟨hnat.trans mode.1, hwant.trans mode.2.1, fun h => nomatch h⟩
  have hphys : EnginePhysRunPost rows ck.en ck'.en :=
    ⟨hpost', hpre, henv, hctx, fun hn =>
      ⟨henv.symm ▸ keepsNames hn.tNames, hs.symm ▸ henv.symm ▸ hn.storeNames,
       henv.symm ▸ hn.envRows, henv.symm ▸ hn.envNames, henv.symm ▸ hn.keys,
       hkn.symm ▸ henv.symm ▸ hn.known, hctx.symm ▸ henv.symm ▸ hn.ctxNames,
       hpar.symm ▸ henv.symm ▸ hn.params, hfail.symm ▸ henv.symm ▸ hn.failureNames⟩⟩
  exact ⟨⟨hphys, ⟨wf', hmode', hback, hflat⟩, hutf8⟩, hlt, allReplies_suffix (cut ▸ legal)⟩

private theorem inductive_unannotated_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty out : U32} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hty : ty.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.unannotated ck ty).eval
      (Twin.Body.Kernel.inductive.unannotated ck ty).entry q = .ok ((out, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ out.val < termLen ck'.en.t.scope ∧
      AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨hsrc, hsame⟩ := inductive_unannotated_flat_src wf legal run
  obtain ⟨_, _, _, _, hloop⟩ := Layered.Check.unannotated_ok hp.terms.store.terms.store hsrc
  obtain ⟨raw, hraw⟩ := hp.terms.store.terms.decodes ty hty
  obtain ⟨raw', hraw', -⟩ := hloop raw hraw
  obtain ⟨_, hn⟩ := rawTermDenotes_cell hraw'
  have hlt : out.val < termLen ck'.en.t.scope := by
    rw [hsame]; exact termCell_some_lt hp.terms.store.terms.store.packed hn
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  have hpost : CheckerTwinPhysPost rows ck.en ck'.en := by
    rw [hsame]; exact .refl wf hp mode
  exact ⟨hpost, hlt, allReplies_suffix (cut ▸ legal)⟩

/-! ### Twin physical-post combinators and Stage 1 (`check_formers_and_domains`) -/

private theorem CheckerTwinPhysPost.termLen_le {rows : U32 → Option env.Decl} {e0 e1 : nbe.Engine}
    (hp : EngineTermsPhysOK e0) (p : CheckerTwinPhysPost rows e0 e1) :
    termLen e0.t.scope ≤ termLen e1.t.scope :=
  termLen_le_of_prefix hp.terms.store.terms.store p.phys.1.terms.store.terms.store p.phys.2.1

private theorem vec_push_mem {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') : ∀ y ∈ v'.val, y ∈ v.val ∨ y = x := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    intro y hy
    simpa [List.mem_append] using hy
  · simp at h

private theorem vec_index_mem {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) : x ∈ v.val := by
  unfold alloc.vec.Vec.index at h
  exact List.mem_of_getElem? (Layered.Terms.slice_index_usize_val h)

private def TwinPhys {α : Type} (own : Option InputId) (P : α → Prop)
    (q : Cursor pureSignature) (w : α) (rest : Cursor pureSignature) : Prop :=
  AllReplies (LegalReply pureClosures own) q → P w ∧ AllReplies (LegalReply pureClosures own) rest

private theorem TwinPhys.lift {own : Option InputId} {ι : Type _} {A R : ι → Type _}
    {spec : ∀ i, A i → Cursor pureSignature → R i → Cursor pureSignature → Prop}
    {α : Type} {P : α → Prop} {m : Result α}
    (h : ∀ x, m = .ok x → P x) :
    MBodySpec spec (TwinPhys own P) (.lift m) := by
  intro _ _ start value finish run legal
  obtain ⟨hm, rfl⟩ := MBody.evalWith_lift_ok run
  exact ⟨h value hm, legal⟩

private theorem TwinPhys.bind {own : Option InputId} {ι : Type _} {A R : ι → Type _}
    {spec : ∀ i, A i → Cursor pureSignature → R i → Cursor pureSignature → Prop}
    {α β : Type} {Q : α → Prop} {P : β → Prop}
    {b : MBody pureSignature ι A R α} {k : α → MBody pureSignature ι A R β}
    (hb : MBodySpec spec (TwinPhys own Q) b)
    (hk : ∀ x, Q x → MBodySpec spec (TwinPhys own P) (k x)) :
    MBodySpec spec (TwinPhys own P) (.bind b k) := by
  intro calls hcalls start value finish run legal
  obtain ⟨a, mid, r1, r2⟩ := MBody.evalWith_bind_ok run
  obtain ⟨hq, leg1⟩ := hb calls hcalls start a mid r1 legal
  exact hk a hq calls hcalls mid value finish r2 leg1

private theorem TwinPhys.lift_bind {own : Option InputId} {ι : Type _} {A R : ι → Type _}
    {spec : ∀ i, A i → Cursor pureSignature → R i → Cursor pureSignature → Prop}
    {α β : Type} {P : β → Prop} {m : Result α} {k : α → MBody pureSignature ι A R β}
    (hk : ∀ x, m = .ok x → MBodySpec spec (TwinPhys own P) (k x)) :
    MBodySpec spec (TwinPhys own P) (.bind (.lift m) k) :=
  TwinPhys.bind (TwinPhys.lift fun _ h => h) hk

private theorem TwinPhys.ofBody {own : Option InputId} {ι : Type _} {A R : ι → Type _}
    {spec : ∀ i, A i → Cursor pureSignature → R i → Cursor pureSignature → Prop}
    {α : Type} {P : α → Prop} {b : Body pureSignature α}
    (hb : ∀ q x rest, b.eval b.entry q = .ok (x, rest) →
      AllReplies (LegalReply pureClosures own) q → P x ∧ AllReplies (LegalReply pureClosures own) rest) :
    MBodySpec spec (TwinPhys own P) (.ofBody b) := by
  intro _ _ start value finish run legal
  exact hb start value finish (MBody.evalWith_ofBody_ok run) legal

private theorem TwinPhys.ite {own : Option InputId} {ι : Type _} {A R : ι → Type _}
    {spec : ∀ i, A i → Cursor pureSignature → R i → Cursor pureSignature → Prop}
    {α : Type} {P : α → Prop} {c : Prop} [Decidable c]
    {t e : MBody pureSignature ι A R α}
    (ht : c → MBodySpec spec (TwinPhys own P) t)
    (he : ¬ c → MBodySpec spec (TwinPhys own P) e) :
    MBodySpec spec (TwinPhys own P) (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ite_true]; exact ht hc
  · simp only [hc, ite_false]; exact he hc

private theorem TwinPhys.dite {own : Option InputId} {ι : Type _} {A R : ι → Type _}
    {spec : ∀ i, A i → Cursor pureSignature → R i → Cursor pureSignature → Prop}
    {α : Type} {P : α → Prop} {c : Prop} [Decidable c]
    {t : c → MBody pureSignature ι A R α} {e : ¬ c → MBody pureSignature ι A R α}
    (ht : ∀ hc, MBodySpec spec (TwinPhys own P) (t hc))
    (he : ∀ hc, MBodySpec spec (TwinPhys own P) (e hc)) :
    MBodySpec spec (TwinPhys own P) (dite c t e) := by
  by_cases hc : c
  · simp only [hc, _root_.dite_true]; exact ht hc
  · simp only [hc, _root_.dite_false]; exact he hc

private theorem TwinPhys.call {own : Option InputId} {ι : Type _} {A R : ι → Type _}
    {spec : ∀ i, A i → Cursor pureSignature → R i → Cursor pureSignature → Prop}
    {i : ι} {x : A i} {P : R i → Prop}
    (h : ∀ q w mid, spec i x q w mid → TwinPhys own P q w mid) :
    MBodySpec spec (TwinPhys own P) (.call i x) := by
  intro calls hcalls start value finish run
  exact h start value finish (hcalls i x start value finish (MBody.evalWith_call_ok run))

private def typeFormerOutChecker :
    Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
      (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32) →
    check.Checker
  | .inl (_, _, _, c, _) => c
  | .inr (_, c, _) => c

private def typeFormerOutParams :
    Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
      (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32) →
    alloc.vec.Vec U32
  | .inl (_, _, _, _, ps) => ps
  | .inr (_, _, ps) => ps

private theorem type_former_telescope_loop_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck : check.Checker} {ty : U32} {np : Usize} {first : Bool} {params : alloc.vec.Vec U32}
    {ty1 : U32} {count : Usize} {indexLevel : Option U32} {q rest : Cursor pureSignature}
    {w : Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
      (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32)}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).eval
      (Twin.Body.Kernel.inductive.type_former_telescope_loop ck ty np first params ty1 count indexLevel).entry q =
        .ok (w, rest)) :
    CheckerTwinPhysPost rows ck.en (typeFormerOutChecker w).en ∧
      (∀ v ∈ (typeFormerOutParams w).val, v.val < termLen (typeFormerOutChecker w).en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope_loop.eq_body] at run
  let spec (_ : Unit)
      (p : check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32)
      (start : Cursor pureSignature)
      (out : Sum (Usize × U32 × U32 × check.Checker × alloc.vec.Vec U32)
        (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32))
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → (∀ v ∈ p.2.2.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en (typeFormerOutChecker o).en ∧
        ∀ v ∈ (typeFormerOutParams o).val, v.val < termLen (typeFormerOutChecker o).en.t.scope)
        start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, ty, np, first, params, ty1, count, indexLevel)
    q w rest run wf hp mode hints hpar legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨c, tyA, npA, firstA, paramsA, tyB, countA, levelA⟩ calls hcalls start value finish run
    wfC hpC modeC hintsC hparC
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c.en (typeFormerOutChecker o).en ∧
    ∀ v ∈ (typeFormerOutParams o).val, v.val < termLen (typeFormerOutChecker o).en.t.scope) _)
    calls hcalls start value finish run
  refine TwinPhys.lift_bind fun s hs => ?_
  have hsEq : s = c.en.t.scope := (Result.ok_injective hs).symm
  subst hsEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c.en.t.scope tyB = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wfC.storeWF.packed.base wfC.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv with
  | Pi a b =>
    have ⟨_, ha, hb⟩ := view_node_pi_bounds hpC.terms hnv
    let s1Post : Sum (check.Checker × alloc.vec.Vec U32 × Option U32 × U32 × U32)
        (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker) → Prop
      | .inl (c1, ps1, _, b1, x1) =>
          CheckerTwinPhysPost rows c.en c1.en ∧
            (∀ v ∈ ps1.val, v.val < termLen c1.en.t.scope) ∧
            b1.val < termLen c1.en.t.scope ∧ x1.val < termLen c1.en.t.scope
      | .inr (_, c1) => CheckerTwinPhysPost rows c.en c1.en
    refine TwinPhys.bind (Q := s1Post) ?_ fun s1 hs1 => ?_
    · refine TwinPhys.dite (fun _ => ?_) (fun _ => ?_)
      · let s2Post : Sum (check.Checker × alloc.vec.Vec U32 × U32)
            (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker) → Prop
          | .inl (c1, ps1, x1) =>
              CheckerTwinPhysPost rows c.en c1.en ∧
                (∀ v ∈ ps1.val, v.val < termLen c1.en.t.scope) ∧ x1.val < termLen c1.en.t.scope
          | .inr (_, c1) => CheckerTwinPhysPost rows c.en c1.en
        refine TwinPhys.bind (Q := s2Post) ?_ fun s2 hs2 => ?_
        · refine TwinPhys.dite (fun _ => ?_) (fun _ => ?_)
          · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en ∧ r.1.val < termLen r.2.en.t.scope)
              (TwinPhys.ofBody fun q r rest uRun leg => by
                obtain ⟨p1, hlt, leg1⟩ := inductive_unannotated_twin_phys (rows := rows) wfC hpC modeC ha leg uRun
                exact ⟨⟨p1, hlt⟩, leg1⟩) fun ⟨a1, c1⟩ ⟨p1, ha1⟩ => ?_
            refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en ∧
                ∀ x, r.1 = .Ok x → x.val < termLen r.2.en.t.scope)
              (TwinPhys.ofBody fun q r rest clRun leg => by
                obtain ⟨p2, hlt, leg2⟩ := checker_checked_local_twin_phys (rows := rows)
                  p1.term.wf p1.phys.1 p1.term.mode (p1.hints hintsC) leg clRun
                exact ⟨⟨p1.trans p2, hlt⟩, leg2⟩) fun ⟨r1, c2⟩ ⟨p12, hx⟩ => ?_
            rcases r1 with x | e1
            · refine TwinPhys.lift fun z hz => ?_
              obtain ⟨ps1, hpush, hz⟩ := bind_eq_ok hz
              cases Result.ok_injective hz
              have hle := p12.termLen_le hpC
              refine ⟨p12, fun v hv => ?_, hx x rfl⟩
              rcases vec_push_mem hpush v hv with hv' | rfl
              · exact (hparC v hv').trans_le hle
              · exact hx v rfl
            · refine TwinPhys.lift fun z hz => ?_
              cases Result.ok_injective hz; exact p12
          · refine TwinPhys.lift_bind fun p hp => ?_
            have hpIn : p.val < termLen c.en.t.scope := hparC p (vec_index_mem hp)
            refine TwinPhys.bind (Q := fun _ => True)
              (TwinPhys.ofBody fun q pt rest aRun leg => by
                obtain ⟨_, cut⟩ := body_prefix _ _ aRun
                exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩) fun pt _ => ?_
            let s3Post : Sum check.Checker
                (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker) → Prop
              | .inl c1 => CheckerTwinPhysPost rows c.en c1.en
              | .inr (_, c1) => CheckerTwinPhysPost rows c.en c1.en
            refine TwinPhys.bind (Q := s3Post) ?_ fun s3 hs3 => ?_
            · refine TwinPhys.dite (fun _ => ?_) (fun _ => ?_)
              · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en)
                  (TwinPhys.ofBody fun q r rest isRun leg =>
                    checker_infer_sort_twin_phys (rows := rows) wfC hpC modeC hintsC leg isRun)
                  fun ⟨r1, c1⟩ p1 => ?_
                refine TwinPhys.lift fun z hz => ?_
                rcases r1 with _ | _ <;> (cases Result.ok_injective hz; exact p1)
              · refine TwinPhys.lift fun z hz => ?_
                cases Result.ok_injective hz; exact .refl wfC hpC modeC
            · let s4Post : Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
                  (check.Checker × alloc.vec.Vec U32 × U32) → Prop
                | .inl (_, c1) => CheckerTwinPhysPost rows c.en c1.en
                | .inr (c1, ps1, x1) =>
                    CheckerTwinPhysPost rows c.en c1.en ∧
                      (∀ v ∈ ps1.val, v.val < termLen c1.en.t.scope) ∧ x1.val < termLen c1.en.t.scope
              refine TwinPhys.bind (Q := s4Post) ?_ fun s4 hs4 => ?_
              · rcases s3 with c1 | ⟨r1, c1⟩
                · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en)
                    (TwinPhys.ofBody fun q r rest dfRun leg => by
                      obtain ⟨p2, leg2⟩ := checker_defeq_twin_phys (rows := rows)
                        hs3.term.wf hs3.phys.1 hs3.term.mode (hs3.hints hintsC) leg dfRun
                      exact ⟨hs3.trans p2, leg2⟩) fun ⟨r1, c2⟩ p12 => ?_
                  refine TwinPhys.lift fun z hz => ?_
                  obtain ⟨s5, hs5, hz⟩ := bind_eq_ok hz
                  rcases r1 with (_ | _) | _
                  · obtain ⟨_, _, hs5⟩ := bind_eq_ok hs5
                    cases Result.ok_injective hs5; cases Result.ok_injective hz; exact p12
                  · cases Result.ok_injective hs5; cases Result.ok_injective hz
                    exact ⟨p12, fun v hv => (hparC v hv).trans_le (p12.termLen_le hpC), hpIn.trans_le (p12.termLen_le hpC)⟩
                  · cases Result.ok_injective hs5; cases Result.ok_injective hz; exact p12
                · refine TwinPhys.lift fun z hz => ?_
                  cases Result.ok_injective hz; exact hs3
              · refine TwinPhys.lift fun z hz => ?_
                rcases s4 with ⟨_, c1⟩ | ⟨c1, ps1, x1⟩
                · cases Result.ok_injective hz; exact hs4
                · cases Result.ok_injective hz; exact hs4
        · refine TwinPhys.lift fun z hz => ?_
          rcases s2 with ⟨c1, ps1, x1⟩ | ⟨_, c1⟩
          · obtain ⟨_, hs3, hz⟩ := bind_eq_ok hz
            cases Result.ok_injective hs3; cases Result.ok_injective hz
            exact ⟨hs2.1, hs2.2.1, hb.trans_le (hs2.1.termLen_le hpC), hs2.2.2⟩
          · obtain ⟨_, hs3, hz⟩ := bind_eq_ok hz
            cases Result.ok_injective hs3; cases Result.ok_injective hz
            exact hs2
      · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en)
          (TwinPhys.ofBody fun q r rest isRun leg =>
            checker_infer_sort_twin_phys (rows := rows) wfC hpC modeC hintsC leg isRun)
          fun ⟨r1, c1⟩ p1 => ?_
        rcases r1 with val | _
        · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.1.en) ?_ fun ⟨c2, _⟩ p12 => ?_
          · rcases levelA with _ | m
            · refine TwinPhys.lift fun z hz => ?_
              cases Result.ok_injective hz; exact p1
            · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en { c1.en with t := r.2 })
                (TwinPhys.ofBody fun q r rest mxRun leg => by
                  obtain ⟨p2, leg2⟩ := terms_max_twin_phys (rows := rows)
                    p1.term.wf p1.phys.1 p1.term.mode leg mxRun
                  exact ⟨p1.trans p2, leg2⟩) fun ⟨_, _⟩ p12 => ?_
              refine TwinPhys.lift fun z hz => ?_
              cases Result.ok_injective hz; exact p12
          · have ha2 : a.val < termLen c2.en.t.scope := ha.trans_le (p12.termLen_le hpC)
            refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en ∧ r.1.val < termLen r.2.en.t.scope)
              (TwinPhys.ofBody fun q r rest uRun leg => by
                obtain ⟨p3, hlt, leg3⟩ := inductive_unannotated_twin_phys (rows := rows)
                  p12.term.wf p12.phys.1 p12.term.mode ha2 leg uRun
                exact ⟨⟨p12.trans p3, hlt⟩, leg3⟩) fun ⟨a1, c3⟩ ⟨p13, ha3⟩ => ?_
            refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en ∧ r.1.val < termLen r.2.en.t.scope)
              (TwinPhys.ofBody fun q r rest locRun leg => by
                obtain ⟨p4, hlt, leg4⟩ := checker_local_twin_phys (rows := rows)
                  p13.term.wf p13.phys.1 p13.term.mode ha3 (fun _ h => by cases h) leg locRun
                exact ⟨⟨p13.trans p4, hlt⟩, leg4⟩) fun ⟨x4, c4⟩ ⟨p14, hx4⟩ => ?_
            refine TwinPhys.lift fun z hz => ?_
            cases Result.ok_injective hz
            have hle := p14.termLen_le hpC
            exact ⟨p14, fun v hv => (hparC v hv).trans_le hle, hb.trans_le hle, hx4⟩
        · refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz; exact p1
    · let s2Post : Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
          (Sum (check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32)
            (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32)) → Prop
        | .inl (_, c1) => CheckerTwinPhysPost rows c.en c1.en
        | .inr (.inl (c1, _, _, _, ps1, _, _, _)) =>
            CheckerTwinPhysPost rows c.en c1.en ∧ ∀ v ∈ ps1.val, v.val < termLen c1.en.t.scope
        | .inr (.inr (_, c1, ps1)) =>
            CheckerTwinPhysPost rows c.en c1.en ∧ ∀ v ∈ ps1.val, v.val < termLen c1.en.t.scope
      refine TwinPhys.bind (Q := s2Post) ?_ fun s2 hs2 => ?_
      · rcases s1 with ⟨c1, ps1, level1, b1, x1⟩ | ⟨_, c1⟩
        · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c1.en { c1.en with t := r.2 })
            (TwinPhys.ofBody fun q r rest subRun leg => by
              obtain ⟨p2, _, leg2⟩ := terms_subst_twin_phys (rows := rows)
                hs1.1.term.wf hs1.1.phys.1 hs1.1.term.mode hs1.2.2.1 hs1.2.2.2 leg subRun
              exact ⟨p2, leg2⟩) fun ⟨ty2, t1⟩ p2 => ?_
          dsimp only at p2
          refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c1.en r.2.en)
            (TwinPhys.ofBody fun q r rest wRun leg => by
              obtain ⟨p3, leg3⟩ := checker_whnf_twin_phys (rows := rows) (ck := { c1 with en := { c1.en with t := t1 } })
                p2.term.wf p2.phys.1 p2.term.mode (p2.hints (hs1.1.hints hintsC)) leg wRun
              exact ⟨p2.trans p3, leg3⟩) fun ⟨r2, c2⟩ p23 => ?_
          rcases r2 with _ | _
          · refine TwinPhys.lift fun z hz => ?_
            obtain ⟨_, _, hz⟩ := bind_eq_ok hz
            cases Result.ok_injective hz
            exact ⟨hs1.1.trans p23, fun v hv => (hs1.2.1 v hv).trans_le (p23.termLen_le hs1.1.phys.1)⟩
          · refine TwinPhys.lift fun z hz => ?_
            cases Result.ok_injective hz
            exact ⟨hs1.1.trans p23, fun v hv => (hs1.2.1 v hv).trans_le (p23.termLen_le hs1.1.phys.1)⟩
        · refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz; exact hs1
      · let s3Post : Sum (core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32)
            (check.Checker × U32 × Usize × Bool × alloc.vec.Vec U32 × U32 × Usize × Option U32) → Prop
          | .inl (_, c1, ps1) =>
              CheckerTwinPhysPost rows c.en c1.en ∧ ∀ v ∈ ps1.val, v.val < termLen c1.en.t.scope
          | .inr (c1, _, _, _, ps1, _, _, _) =>
              CheckerTwinPhysPost rows c.en c1.en ∧ ∀ v ∈ ps1.val, v.val < termLen c1.en.t.scope
        refine TwinPhys.bind (Q := s3Post) (TwinPhys.lift fun z hz => ?_) fun s3 hs3 => ?_
        · rcases s2 with ⟨_, c1⟩ | ⟨c1, _, _, _, ps1, _, _, _⟩ | ⟨_, c1, ps1⟩
          · cases Result.ok_injective hz
            exact ⟨hs2, fun v hv => (hparC v hv).trans_le (hs2.termLen_le hpC)⟩
          · cases Result.ok_injective hz; exact hs2
          · cases Result.ok_injective hz; exact hs2
        · rcases s3 with ⟨_, c1, ps1⟩ | ⟨c1, _, _, _, ps1, _, _, _⟩
          · refine TwinPhys.lift fun z hz => ?_
            cases Result.ok_injective hz; exact hs3
          · refine TwinPhys.call fun q w mid hspec leg => ?_
            obtain ⟨⟨pTail, hparTail⟩, legTail⟩ := hspec hs3.1.term.wf hs3.1.phys.1 hs3.1.term.mode
              (hs3.1.hints hintsC) hs3.2 leg
            exact ⟨⟨hs3.1.trans pTail, hparTail⟩, legTail⟩
  | _ =>
    refine TwinPhys.lift fun z hz => ?_
    obtain ⟨_, _, hz⟩ := bind_eq_ok hz
    cases Result.ok_injective hz
    exact ⟨.refl wfC hpC modeC, hparC⟩

private theorem type_former_telescope_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty : U32} {np : Usize} {first : Bool} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.type_former_telescope ck ty np first params).eval
      (Twin.Body.Kernel.inductive.type_former_telescope ck ty np first params).entry q =
        .ok ((r, ck', params'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ v ∈ params'.val, v.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.type_former_telescope.eq_body] at run
  obtain ⟨⟨r1, c1⟩, _, wRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := checker_whnf_twin_phys (rows := rows) wf hp mode hints legal wRun
  have hpar1 : ∀ v ∈ params.val, v.val < termLen c1.en.t.scope :=
    fun v hv => (hpar v hv).trans_le (p1.termLen_le hp)
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, hpar1, leg1⟩
  | Ok ty1 =>
    obtain ⟨w, _, lRun, run⟩ := body_bind_ok run
    obtain ⟨p2, hpar2, leg2⟩ := type_former_telescope_loop_twin_phys (rows := rows)
      p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) hpar1 leg1 lRun
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    rcases w with ⟨_, _, _, c2, ps2⟩ | ⟨_, c2, ps2⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p1.trans p2, hpar2, leg2⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p1.trans p2, hpar2, leg2⟩

private theorem check_type_formers_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind} {np : Usize} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_type_formers ck inds np params).eval
      (Twin.Body.Kernel.inductive.check_type_formers ck inds np params).entry q =
        .ok ((r, ck', params'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ v ∈ params'.val, v.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.check_type_formers.eq_body] at run
  obtain ⟨it0, _, run⟩ := body_bind_lift_ok run
  obtain ⟨en0, _, run⟩ := body_bind_lift_ok run
  rw [Twin.Body.Kernel.inductive.check_type_formers_loop.eq_body] at run
  let spec (_ : Unit)
      (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter inductive.Ind) × check.Checker × Usize ×
        alloc.vec.Vec U32 × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker × alloc.vec.Vec U32)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.1.en → EngineTermsPhysOK p.2.1.en → HasRecMode false p.2.1.en →
      HintBasesUnpacked p.2.1.en.t.scope.hints → (∀ v ∈ p.2.2.2.1.val, v.val < termLen p.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.1.en o.2.1.en ∧
        ∀ v ∈ o.2.2.val, v.val < termLen o.2.1.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ ()
    (en0, ck, np, params, 0#u32, alloc.vec.Vec.new U32) q (r, ck', params') rest run wf hp mode hints hpar legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨it, c, npA, psA, resA, lvsA⟩ calls hcalls start value finish lrun wfC hpC modeC hintsC hparC
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c.en o.2.1.en ∧
    ∀ v ∈ o.2.2.val, v.val < termLen o.2.1.en.t.scope) _) calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x _ => ?_
  rcases x with ⟨_ | ⟨idx, ind⟩, it1⟩
  · refine TwinPhys.lift fun z hz => ?_
    cases Result.ok_injective hz; exact ⟨.refl wfC hpC modeC, hparC⟩
  · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en)
      (TwinPhys.ofBody fun q r rest isRun leg =>
        checker_infer_sort_twin_phys (rows := rows) wfC hpC modeC hintsC leg isRun)
      fun ⟨r1, c1⟩ p1 => ?_
    have hpar1 : ∀ v ∈ psA.val, v.val < termLen c1.en.t.scope :=
      fun v hv => (hparC v hv).trans_le (p1.termLen_le hpC)
    rcases r1 with _ | _
    · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.1.en ∧
          ∀ v ∈ r.2.2.val, v.val < termLen r.2.1.en.t.scope)
        (TwinPhys.ofBody fun q r rest tfRun leg => by
          obtain ⟨p2, hpar2, leg2⟩ := type_former_telescope_twin_phys (rows := rows)
            p1.term.wf p1.phys.1 p1.term.mode (p1.hints hintsC) hpar1 leg tfRun
          exact ⟨⟨p1.trans p2, hpar2⟩, leg2⟩) fun ⟨r2, c2, ps1⟩ ⟨p12, hpar2⟩ => ?_
      rcases r2 with ⟨count, ty, level⟩ | _
      · refine TwinPhys.lift_bind fun ls _ => ?_
        refine TwinPhys.ite (fun _ => ?_) (fun _ => ?_)
        · refine TwinPhys.lift fun z hz => ?_
          obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; exact ⟨p12, hpar2⟩
        · refine TwinPhys.lift_bind fun i1 _ => ?_
          refine TwinPhys.ite (fun _ => ?_) (fun _ => ?_)
          · refine TwinPhys.lift fun z hz => ?_
            obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; exact ⟨p12, hpar2⟩
          · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c2.en r.2.en)
              (TwinPhys.ofBody fun q r rest esRun leg =>
                checker_ensure_sort_twin_phys (rows := rows) p12.term.wf p12.phys.1 p12.term.mode
                  (p12.hints hintsC) leg esRun) fun ⟨r3, c3⟩ p3 => ?_
            have p123 := p12.trans p3
            have hpar3 : ∀ v ∈ ps1.val, v.val < termLen c3.en.t.scope :=
              fun v hv => (hpar2 v hv).trans_le (p3.termLen_le p12.phys.1)
            rcases r3 with val1 | _
            · refine TwinPhys.ite (fun _ => ?_) (fun _ => ?_)
              · refine TwinPhys.call fun q w mid hspec leg => ?_
                obtain ⟨⟨pTail, hparTail⟩, legTail⟩ := hspec p123.term.wf p123.phys.1 p123.term.mode
                  (p123.hints hintsC) hpar3 leg
                exact ⟨⟨p123.trans pTail, hparTail⟩, legTail⟩
              · refine TwinPhys.bind (Q := fun _ => True)
                  (TwinPhys.ofBody fun q b rest eqRun leg => by
                    obtain ⟨_, cut⟩ := body_prefix _ _ eqRun
                    exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩) fun b _ => ?_
                refine TwinPhys.ite (fun _ => ?_) (fun _ => ?_)
                · refine TwinPhys.call fun q w mid hspec leg => ?_
                  obtain ⟨⟨pTail, hparTail⟩, legTail⟩ := hspec p123.term.wf p123.phys.1 p123.term.mode
                    (p123.hints hintsC) hpar3 leg
                  exact ⟨⟨p123.trans pTail, hparTail⟩, legTail⟩
                · refine TwinPhys.lift fun z hz => ?_
                  obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; exact ⟨p123, hpar3⟩
            · refine TwinPhys.lift fun z hz => ?_
              cases Result.ok_injective hz; exact ⟨p123, hpar3⟩
      · refine TwinPhys.lift fun z hz => ?_
        cases Result.ok_injective hz; exact ⟨p12, hpar2⟩
    · refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact ⟨p1, hpar1⟩

private theorem param_domains_cb_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {cl cl' : inductive.check_ctor_param_domains.closure}
    {a b : U32} {u : Usize}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hpar : ∀ v ∈ cl.2.1.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, u, a, b)).eval
      (Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, u, a, b)).entry q = .ok ((r, ck', cl'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ cl' = cl ∧
      (∀ v, r = .Ok (some v) → v.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains.closure.Insts.CoreOpsFunctionFnMutTupleMut4CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  rcases cl with ⟨np0, ps0, c0⟩
  by_cases heqI : u = np0
  · replace run := (body_dite_pos heqI).symm.trans run
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨.refl wf hp mode, rfl, fun _ h => (by cases h), legal⟩
  · replace run := (body_dite_neg heqI).symm.trans run
    obtain ⟨p, hpRead, run⟩ := body_bind_lift_ok run
    have hpIn : p.val < termLen ck.en.t.scope := hpar p (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hpRead))
    obtain ⟨pt, mid1, aRun, run⟩ := body_bind_ok run
    obtain ⟨_, cutA⟩ := body_prefix _ _ aRun
    have leg1 := allReplies_suffix (cutA ▸ legal)
    obtain ⟨s1, mid2, s1Run, run⟩ := body_bind_ok run
    have hs1 : (match s1 with
        | Sum.inl ck1 => CheckerTwinPhysPost rows ck.en ck1.en
        | Sum.inr (r0, ck1, cl1) =>
            CheckerTwinPhysPost rows ck.en ck1.en ∧ cl1 = (np0, ps0, c0) ∧ ∀ v, r0 ≠ .Ok (some v)) ∧
        AllReplies (LegalReply pureClosures own) mid2 := by
      by_cases hne : (a != pt) = true
      · replace s1Run := (body_dite_pos hne).symm.trans s1Run
        obtain ⟨⟨r0, ck1⟩, _, isRun, s1Run⟩ := body_bind_ok s1Run
        obtain ⟨p1, leg2⟩ := checker_infer_sort_twin_phys (rows := rows) wf hp mode hints leg1 isRun
        obtain ⟨hret, rfl⟩ := body_lift_ok s1Run
        cases r0 with
        | Ok _ => cases Result.ok_injective hret; exact ⟨p1, leg2⟩
        | Err _ => cases Result.ok_injective hret; exact ⟨⟨p1, rfl, fun _ h => by cases h⟩, leg2⟩
      · replace s1Run := (body_dite_neg hne).symm.trans s1Run
        obtain ⟨hret, rfl⟩ := body_lift_ok s1Run
        cases Result.ok_injective hret
        exact ⟨.refl wf hp mode, leg1⟩
    obtain ⟨hs1P, leg2⟩ := hs1
    cases s1 with
    | inr t0 =>
      rcases t0 with ⟨r0, ck1, cl0⟩
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hs1P.1, hs1P.2.1, fun v hv => absurd hv (hs1P.2.2 v), leg2⟩
    | inl ck1 =>
      obtain ⟨⟨r2, ck2⟩, _, dfRun, run⟩ := body_bind_ok run
      obtain ⟨p2, leg3⟩ := checker_defeq_twin_phys (rows := rows) hs1P.term.wf hs1P.phys.1 hs1P.term.mode
        (hs1P.hints hints) leg2 dfRun
      have p12 := hs1P.trans p2
      cases r2 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨p12, rfl, fun _ h => (by cases h), leg3⟩
      | Ok bval =>
        by_cases hb : bval = true
        · replace run := (body_dite_pos hb).symm.trans run
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨p12, rfl, fun v hv => by cases hv; exact hpIn.trans_le (p12.termLen_le hp), leg3⟩
        · replace run := (body_dite_neg hb).symm.trans run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨_, _, ixRun, run⟩ := body_bind_ok run
          obtain ⟨_, cutX⟩ := body_prefix _ _ ixRun
          have leg4 := allReplies_suffix (cutX ▸ leg3)
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨p12, rfl, fun _ h => (by cases h), leg4⟩

private theorem checker_telescope_param_domains_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.check_ctor_param_domains.closure}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ cl.2.1.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.telescope.i2108726125.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i2936070241.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.check_ctor_param_domains.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → p.2.2.2.val < termLen p.1.en.t.scope →
      (∀ v ∈ p.2.1.2.1.val, v.val < termLen p.1.en.t.scope) →
      (∀ v ∈ p.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en) start out finish
  refine Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e)
    q (r, ck') rest run wf hp mode hints he hpar (fun _ h => nomatch h) legal
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls hcalls start value finish lrun
    wf0 hp0 mode0 hints0 hbody0 hpar0 hvals0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun sc hsc => ?_
  have hscEq : sc = c0.en.t.scope := (Result.ok_injective hsc).symm
  subst hscEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c0.en.t.scope body0 = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wf0.storeWF.packed.base wf0.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv with
  | Pi a b =>
    have ⟨_, ha, hb⟩ := view_node_pi_bounds hp0.terms hnv
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 })
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, _, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 ha
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨p1, leg1⟩) fun ⟨dom, t1⟩ p1 => ?_
    dsimp only at p1
    have hpar1 : ∀ v ∈ nxt0.2.1.val, v.val < termLen t1.scope :=
      fun v hv => (hpar0 v hv).trans_le (p1.termLen_le hp0)
    refine TwinPhys.bind (Q := fun cbOut =>
        CheckerTwinPhysPost rows c0.en cbOut.1.2.en ∧ cbOut.2 = nxt0 ∧
        (∀ v, cbOut.1.1 = .Ok (some v) → v.val < termLen cbOut.1.2.en.t.scope))
      (TwinPhys.bind (Q := fun cbOut =>
          CheckerTwinPhysPost rows c0.en cbOut.2.1.en ∧ cbOut.2.2 = nxt0 ∧
          (∀ v, cbOut.1 = .Ok (some v) → v.val < termLen cbOut.2.1.en.t.scope))
        (TwinPhys.ofBody fun q cbOut rest cbRun leg => by
          obtain ⟨p2, hcl, hok, leg2⟩ := param_domains_cb_twin_phys (rows := rows)
            (ck := { c0 with en := { c0.en with t := t1 } })
            p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints0) hpar1 leg cbRun
          exact ⟨⟨p1.trans p2, hcl, hok⟩, leg2⟩)
        fun ⟨r1', c1', nxt1'⟩ hcb => TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hcb)
      fun ⟨⟨r1, c1⟩, nxt1⟩ ⟨p12, hclEq, hok1⟩ => ?_
    have hle12 : termLen c0.en.t.scope ≤ termLen c1.en.t.scope := p12.termLen_le hp0
    have hpar2 : ∀ v ∈ nxt1.2.1.val, v.val < termLen c1.en.t.scope := by
      dsimp only at hclEq; rw [hclEq]; exact fun v hv => (hpar0 v hv).trans_le hle12
    have hvals2 : ∀ v ∈ vals0.val, v.val < termLen c1.en.t.scope :=
      fun v hv => (hvals0 v hv).trans_le hle12
    have hb2 : b.val < termLen c1.en.t.scope := hb.trans_le hle12
    cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact p12
    | Ok opt =>
      cases opt with
      | none =>
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c1.en with t := r.2 })
          (TwinPhys.ofBody fun q r rest s2Run leg => by
            obtain ⟨p3, _, leg3⟩ := terms_subst_many_twin_phys (rows := rows)
              p12.term.wf p12.phys.1 p12.term.mode (hbody0.trans_le hle12)
              (by simpa [alloc.vec.Vec.deref] using hvals2) leg s2Run
            exact ⟨p12.trans p3, leg3⟩) fun ⟨_, _⟩ p123 => ?_
        refine TwinPhys.lift fun z hz => ?_
        cases Result.ok_injective hz; exact p123
      | some v =>
        refine TwinPhys.lift_bind fun vals1 hpush => ?_
        have hvals3 : ∀ x ∈ vals1.val, x.val < termLen c1.en.t.scope := fun x hx => by
          rcases vec_push_mem hpush x hx with hx' | rfl
          · exact hvals2 x hx'
          · exact hok1 x rfl
        refine TwinPhys.call fun q w mid hspec leg => ?_
        obtain ⟨pTail, legTail⟩ := hspec p12.term.wf p12.phys.1 p12.term.mode
          (p12.hints hints0) hb2 hpar2 hvals3 leg
        exact ⟨p12.trans pTail, legTail⟩
  | _ =>
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 })
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, _, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 hbody0
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨p1, leg1⟩) fun ⟨_, _⟩ p1 => ?_
    refine TwinPhys.lift fun z hz => ?_
    cases Result.ok_injective hz; exact p1

private theorem check_ctor_param_domains_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hctors : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor_param_domains ck ctors params np).eval
      (Twin.Body.Kernel.inductive.check_ctor_param_domains ck ctors params np).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains.eq_body] at run
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit0
  cases Result.ok_injective hit0
  rw [Twin.Body.Kernel.inductive.check_ctor_param_domains_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × core.slice.iter.Iter inductive.Ctor × check.Checker × Usize)
      (start : Cursor pureSignature)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.2.1.en → EngineTermsPhysOK p.2.2.1.en → HasRecMode false p.2.2.1.en →
      HintBasesUnpacked p.2.2.1.en.t.scope.hints →
      (∀ c ∈ sliceRest p.2.1, c.d.ty.val < termLen p.2.2.1.en.t.scope) →
      (∀ v ∈ p.1.val, v.val < termLen p.2.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.2.1.en o.2.en) start out finish
  refine Body.mutual_spec (spec := spec) _ ?_ () (params, ⟨ctors, 0⟩, ck, np)
    q (r, ck') rest run wf hp mode hints (by simpa [sliceRest] using hctors) hpar legal
  intro _ ⟨ps, it, c, npA⟩ calls hcalls start value finish lrun wfC hpC modeC hintsC hctC hparC
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c.en o.2.en) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hx => ?_
  obtain ⟨head, tail⟩ := slice_next_rest hx
  rcases x with ⟨_ | ctor, it1⟩
  · refine TwinPhys.lift fun z hz => ?_
    cases Result.ok_injective hz; exact .refl wfC hpC modeC
  · have hmem : ctor ∈ sliceRest it := List.mem_of_mem_head? head.symm
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en)
      (TwinPhys.ofBody fun q r rest telRun leg =>
        checker_telescope_param_domains_twin_phys (rows := rows) wfC hpC modeC hintsC (hctC ctor hmem) hparC leg telRun)
      fun ⟨r1, c1⟩ p1 => ?_
    rcases r1 with _ | _
    · refine TwinPhys.call fun q w mid hspec leg => ?_
      have hle := p1.termLen_le hpC
      obtain ⟨pTail, legTail⟩ := hspec p1.term.wf p1.phys.1 p1.term.mode (p1.hints hintsC)
        (fun x hx => (hctC x (sliceRest_tail_mem tail hx)).trans_le hle)
        (fun v hv => (hparC v hv).trans_le hle) leg
      exact ⟨p1.trans pTail, legTail⟩
    · refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact p1

private theorem check_formers_and_domains_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {np : Usize} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hctors : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params).eval
      (Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np params).entry q =
        .ok ((r, ck', params'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.check_formers_and_domains.eq_body] at run
  obtain ⟨⟨r1, c1, ps1⟩, _, tfRun, run⟩ := body_bind_ok run
  obtain ⟨p1, hpar1, leg1⟩ := check_type_formers_twin_phys (rows := rows) wf hp mode hints hpar legal tfRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, leg1⟩
  | Ok _ =>
    dsimp only at run
    obtain ⟨⟨r2, c2⟩, _, pdRun, run⟩ := body_bind_ok run
    have hct1 : ∀ c ∈ ctors.val, c.d.ty.val < termLen c1.en.t.scope :=
      fun c hc => (hctors c hc).trans_le (p1.termLen_le hp)
    obtain ⟨p2, leg2⟩ := check_ctor_param_domains_twin_phys (rows := rows)
      p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) hct1 (by simpa [alloc.vec.Vec.deref] using hpar1) leg1 pdRun
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases r2 <;> (obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret); exact ⟨p1.trans p2, leg2⟩)

/-! ### Stage 2 (`check_ctors`) -/

private theorem CheckerTwinPhysPost.of_budget {rows : U32 → Option env.Decl} {en : nbe.Engine}
    {b : limits.Budget} (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en) :
    CheckerTwinPhysPost rows en { en with budget := b } :=
  .of_terms_eq ⟨⟨hp.terms, hp.storeTerms, hp.locals, hp.frozen, hp.failureExpr⟩, TermsPrefix.refl _, rfl, rfl,
    fun hn => ⟨hn.tNames, hn.storeNames, hn.envRows, hn.envNames, hn.keys, hn.known, hn.ctxNames, hn.params, hn.failureNames⟩⟩
    (wf.of_fixed_t_env_u rfl rfl rfl) ⟨mode.1, mode.2.1, mode.2.2⟩ rfl

private theorem CheckerTermFrame.substOne {P : term.Terms → term.Terms → Prop}
    (F : CheckerTermFrame P) {t t' : term.Terms} {body arg value : U32}
    (call : term.Terms.subst t body arg = .ok (value, t')) : P t t' := by
  let singleton : Slice U32 := { leng := 1, list := .cons arg .nil, bound := by scalar_tac }
  have many : term.Terms.subst_many t body singleton = .ok (value, t') := by
    have len : Slice.len singleton = 1#usize := UScalar.eq_of_val_eq rfl
    have index : Slice.index_usize singleton 0#usize = .ok arg := rfl
    unfold term.Terms.subst_many term.scope_adapter.many
    rw [len, ite_eq_left rfl, index, bind_ok]
    exact call
  exact F.substMany many

private theorem view_node_bound {t : term.Terms} {e : U32} {nv : scope_backend.NodeView}
    (ht : TermsPhysOK t) (hview : scope_backend.Storage.view_node t.scope e = .ok nv) :
    e.val < termLen t.scope := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed at hview
  obtain ⟨idx, hcast, hview⟩ := bind_eq_ok hview
  obtain ⟨p, hp, _⟩ := bind_eq_ok hview
  have hc : arenaCell t.scope.packed e.val = some p := by
    cases Result.ok_injective hcast
    rw [← cast_usize_val e]
    exact ht.store.terms.store.packed.arenaCell_of_packed_uncached hp
  exact ht.store.terms.store.packed.some_lt hc

private theorem terms_apps_term_frame {P : term.Terms → term.Terms → Prop}
    (F : CheckerTermFrame P) {t t' : term.Terms} {f out : U32} {args : Slice U32}
    (hcall : term.Terms.apps t f args = .ok (out, t')) : P t t' := by
  unfold term.Terms.apps at hcall
  obtain ⟨it, _, hcall⟩ := bind_eq_ok hcall
  suffices h : ∀ (it : core.slice.iter.Iter U32) (t0 : term.Terms) (f0 : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop it t0 f0 = .ok res → P t0 res.2 from h it t f (out, t') hcall
  partial_induct term.Terms.apps_loop
  intro _ ih it0 t0 f0 res hloop
  obtain ⟨⟨o, it1⟩, _, hloop⟩ := bind_eq_ok hloop
  cases o with
  | none =>
    cases Result.ok_injective hloop
    exact F.sameStores rfl rfl
  | some a =>
    obtain ⟨⟨f1, t1⟩, happ, hloop⟩ := bind_eq_ok hloop
    unfold term.Terms.app at happ
    exact F.trans (F.node happ) (ih it1 t1 f1 res hloop)

private theorem expose_head_shape_and_frame {P : term.Terms → term.Terms → Prop}
    (F : CheckerTermFrame P) {ck ck' : check.Checker} {e : U32} {res : Option U32}
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ P ck.en.t ck'.en.t := by
  have noExp : (none, ck) = (res, ck') →
      ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧ P ck.en.t ck'.en.t := by
    intro h; cases (Prod.mk.inj h).2; exact ⟨rfl, F.sameStores rfl rfl⟩
  unfold inductive.expose_head at hcall
  obtain ⟨⟨head, args⟩, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨store, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨view, _, hcall⟩ := bind_eq_ok hcall
  cases view with
  | Const nm empty =>
    obtain ⟨hidden, _, hcall⟩ := bind_eq_ok hcall
    cases hidden
    case true => exact noExp (Result.ok_injective hcall)
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨o, _, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => exact noExp (Result.ok_injective hcall)
    | some val =>
      obtain ⟨d0, _, hcall⟩ := bind_eq_ok hcall
      cases hkd : d0.kind with
      | Definition _ _ =>
        rw [hkd] at hcall
        obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
        obtain ⟨d1, _, hcall⟩ := bind_eq_ok hcall
        by_cases h1 : d1.unsafe_ = true
        · simp only [h1, ↓reduceIte] at hcall; exact noExp (Result.ok_injective hcall)
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcall
          obtain ⟨d2, _, hcall⟩ := bind_eq_ok hcall
          by_cases h2 : d2.«partial» = true
          · simp only [h2, ↓reduceIte] at hcall; exact noExp (Result.ok_injective hcall)
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcall
            obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
            obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
            split at hcall
            · exact noExp (Result.ok_injective hcall)
            · obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨⟨_, mid⟩, hinst, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
              obtain ⟨⟨_, t2⟩, happs, hcall⟩ := bind_eq_ok hcall
              cases (Prod.mk.inj (Result.ok_injective hcall)).2
              exact ⟨rfl, F.trans (F.instantiate hinst) (terms_apps_term_frame F happs)⟩
      | _ => rw [hkd] at hcall; exact noExp (Result.ok_injective hcall)
  | Lam _ _ =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨first, _, hcall⟩ := bind_eq_ok hcall
    cases first with
    | none => exact noExp (Result.ok_injective hcall)
    | some _ =>
      obtain ⟨⟨_, _⟩, hsub, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨_, _⟩, happs, hcall⟩ := bind_eq_ok hcall
      cases (Prod.mk.inj (Result.ok_injective hcall)).2
      exact ⟨rfl, F.trans (F.substOne hsub) (terms_apps_term_frame F happs)⟩
  | Let _ _ _ =>
    obtain ⟨⟨_, _⟩, hsub, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨_, _⟩, happs, hcall⟩ := bind_eq_ok hcall
    cases (Prod.mk.inj (Result.ok_injective hcall)).2
    exact ⟨rfl, F.trans (F.substOne hsub) (terms_apps_term_frame F happs)⟩
  | _ => exact noExp (Result.ok_injective hcall)

private theorem inductive_expose_head_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {o : Option U32} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hh : EnvHandlesIn ck.en.t rows) (mode : HasRecMode false ck.en)
    (he : e.val < termLen ck.en.t.scope) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.expose_head ck e).eval
      (Twin.Body.Kernel.inductive.expose_head ck e).entry q = .ok ((o, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ (∀ e', o = some e' → e'.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨hsrc, wf', _, _⟩ := inductive_expose_head_flat_src ck.en.budget.cancel wf legal run
  have hwt0 : withTokenChecker ck.en.budget.cancel ck = ck := by
    rcases ck with ⟨en⟩; rcases en with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bud, _, _, _, _, _, _, _⟩
    cases bud; rfl
  have hsrc' : inductive.expose_head ck e = .ok (o, withTokenChecker ck.en.budget.cancel ck') := by
    rwa [hwt0] at hsrc
  have hbud : ck'.en.budget.cancel = ck.en.budget.cancel := by
    rw [Twin.Body.Kernel.inductive.expose_head.eq_body] at run
    obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
    obtain ⟨_, _, run⟩ := body_bind_lift_ok run
    obtain ⟨view, _, _, run⟩ := body_bind_ok run
    cases view with
    | Const _ _ =>
      obtain ⟨hidden, _, run⟩ := body_bind_lift_ok run
      cases hidden
      case true =>
        replace run := (body_dite_pos (show true = true from rfl)).symm.trans run
        obtain ⟨h, _⟩ := body_lift_ok run
        cases (Prod.mk.inj (Result.ok_injective h)).2
        rfl
      replace run := (body_dite_neg Bool.false_ne_true).symm.trans run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨o0, _, _, run⟩ := body_bind_ok run
      cases o0 with
      | none => obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
      | some _ =>
        obtain ⟨d0, _, run⟩ := body_bind_lift_ok run
        cases hkd : d0.kind with
        | Definition _ _ =>
          rw [hkd] at run
          obtain ⟨_, _, _, run⟩ := body_bind_ok run
          obtain ⟨d1, _, run⟩ := body_bind_lift_ok run
          by_cases h1 : d1.unsafe_ = true
          · replace run := (body_dite_pos h1).symm.trans run
            obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
          · replace run := (body_dite_neg h1).symm.trans run
            obtain ⟨d2, _, run⟩ := body_bind_lift_ok run
            by_cases h2 : d2.«partial» = true
            · replace run := (body_dite_pos h2).symm.trans run
              obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
            · replace run := (body_dite_neg h2).symm.trans run
              obtain ⟨d3, _, run⟩ := body_bind_lift_ok run
              obtain ⟨i1, _, run⟩ := body_bind_lift_ok run
              by_cases hne : (alloc.vec.Vec.len d3.params != i1) = true
              · replace run := (body_dite_pos hne).symm.trans run
                obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
              · replace run := (body_dite_neg hne).symm.trans run
                obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
                obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
                obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
        | _ => rw [hkd] at run; obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
    | Lam _ _ =>
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨first, _, run⟩ := body_bind_lift_ok run
      cases first with
      | none => obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
      | some _ =>
        obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
        obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
        obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
    | Let _ _ _ =>
      obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨⟨_, _⟩, _, _, run⟩ := body_bind_ok run
      obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
    | _ => obtain ⟨h, _⟩ := body_lift_ok run; cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  have hckEq : withTokenChecker ck.en.budget.cancel ck' = ck' := by
    rw [← hbud]
    rcases ck' with ⟨en⟩; rcases en with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bud, _, _, _, _, _, _, _⟩
    cases bud; rfl
  rw [hckEq] at hsrc'
  obtain ⟨hp', hpre, henv, hbound⟩ := expose_head_phys_frame hp hh he hsrc'
  obtain ⟨hshape, hback⟩ := expose_head_shape_and_frame checkerBackingFrame hsrc'
  have hflat := (expose_head_shape_and_frame checkerPackedBases hsrc').2
  have hutf8 := (expose_head_shape_and_frame checkerUtf8Frame hsrc').2
  have hsameRest : ck'.en = { ck.en with t := ck'.en.t } := congrArg check.Checker.en hshape
  have hmode' : HasRecMode false ck'.en := by
    have hnat : ck'.en.native = ck.en.native := by rw [hsameRest]
    have hwant : ck'.en.wanted = ck.en.wanted := by rw [hsameRest]
    exact ⟨hnat.trans mode.1, hwant.trans mode.2.1, fun h => nomatch h⟩
  have hctx : ck'.en.context = ck.en.context := by rw [hsameRest]
  have hphys : EnginePhysRunPost rows ck.en ck'.en :=
    ⟨hp'.terms, hpre, henv, hctx, fun _ => hp'.names⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨⟨hphys, ⟨wf', hmode', hback, hflat⟩, hutf8⟩, hbound, allReplies_suffix (cut ▸ legal)⟩

private theorem recursive_argument_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels : Slice U32}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints) (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.recursive_argument ck e inds params levels).eval
      (Twin.Body.Kernel.inductive.recursive_argument ck e inds params levels).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ fam xs, r = .Ok (some (fam, xs)) →
        fam.val < termLen ck'.en.t.scope ∧ ∀ v ∈ xs.val, v.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.recursive_argument.eq_body,
    Twin.Body.Kernel.inductive.recursive_argument_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × check.Checker × U32 ×
        alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.2.2.1.en → EngineTermsPhysOK p.2.2.2.1.en → HasRecMode false p.2.2.2.1.en →
      HintBasesUnpacked p.2.2.2.1.en.t.scope.hints →
      (∀ v ∈ p.2.2.2.2.2.1.val, v.val < termLen p.2.2.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.2.2.1.en o.2.en ∧
        ∀ fam xs, o.1 = .Ok (some (fam, xs)) →
          fam.val < termLen o.2.en.t.scope ∧ ∀ v ∈ xs.val, v.val < termLen o.2.en.t.scope)
        start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, ck, e, alloc.vec.Vec.new U32, ck.en.env, ck.en.context) q (r, ck') rest run
    wf hp mode hints (fun _ h => nomatch h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨inds0, params0, levels0, c0, e0, xs0, ev0, ctx0⟩ calls hcalls start value finish lrun
    wf0 hp0 mode0 hints0 hxs0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ fam xs, o.1 = .Ok (some (fam, xs)) →
      fam.val < termLen o.2.en.t.scope ∧ ∀ v ∈ xs.val, v.val < termLen o.2.en.t.scope) _)
    calls hcalls start value finish lrun
  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en)
    (TwinPhys.ofBody fun q r rest wRun leg =>
      checker_whnf_twin_phys (rows := rows) wf0 hp0 mode0 hints0 leg wRun)
    fun ⟨r1, ck1⟩ p1 => ?_
  have hxs1 : ∀ v ∈ xs0.val, v.val < termLen ck1.en.t.scope :=
    fun v hv => (hxs0 v hv).trans_le (p1.termLen_le hp0)
  let sPost : Sum (core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker)
      (check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context) → Prop
    | .inl (ro, co) => CheckerTwinPhysPost rows c0.en co.en ∧
        ∀ fam xs, ro = .Ok (some (fam, xs)) →
          fam.val < termLen co.en.t.scope ∧ ∀ v ∈ xs.val, v.val < termLen co.en.t.scope
    | .inr (co, _, xs1, _, _) => CheckerTwinPhysPost rows c0.en co.en ∧
        ∀ v ∈ xs1.val, v.val < termLen co.en.t.scope
  refine TwinPhys.bind (Q := sPost) ?_ fun s hs => ?_
  · cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact ⟨p1, fun _ _ h => (by cases h)⟩
    | Ok val =>
      refine TwinPhys.lift_bind fun sc hsc => ?_
      have hscEq : sc = ck1.en.t.scope := (Result.ok_injective hsc).symm
      subst hscEq
      refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node ck1.en.t.scope val = .ok nv)
        (TwinPhys.ofBody fun q nv rest vnRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
          exact ⟨scope_backend.Storage.view_node_flat_src p1.term.wf.storeWF.packed.base
            p1.term.wf.storeWF.extra.base leg vnRun, allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
      have hvalBound : val.val < termLen ck1.en.t.scope := view_node_bound p1.phys.1.terms hnv
      cases nv with
      | Pi a b =>
        have ⟨_, ha, hb⟩ := view_node_pi_bounds p1.phys.1.terms hnv
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows ck1.en r.2.en ∧ r.1.val < termLen r.2.en.t.scope)
          (TwinPhys.ofBody fun q r rest uRun leg => by
            obtain ⟨p2, hlt, leg2⟩ := inductive_unannotated_twin_phys (rows := rows)
              p1.term.wf p1.phys.1 p1.term.mode ha leg uRun
            exact ⟨⟨p2, hlt⟩, leg2⟩) fun ⟨a1, ck2⟩ ⟨p2, _⟩ => ?_
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows ck1.en r.2.en ∧
            ∀ v, r.1 = .Ok v → v.val < termLen r.2.en.t.scope)
          (TwinPhys.ofBody fun q r rest clRun leg => by
            obtain ⟨p3, hlt, leg3⟩ := checker_checked_local_twin_phys (rows := rows)
              p2.term.wf p2.phys.1 p2.term.mode (p2.hints (p1.hints hints0)) leg clRun
            exact ⟨⟨p2.trans p3, hlt⟩, leg3⟩) fun ⟨r2, ck3⟩ ⟨p23, hv2⟩ => ?_
        have p13 := p1.trans p23
        cases r2 with
        | Err _ =>
          refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz; exact ⟨p13, fun _ _ h => (by cases h)⟩
        | Ok val1 =>
          refine TwinPhys.lift_bind fun xs1 hpush => ?_
          have hb3 : b.val < termLen ck3.en.t.scope := hb.trans_le (p23.termLen_le p1.phys.1)
          refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { ck3.en with t := r.2 } ∧
              ∀ v ∈ xs1.val, v.val < termLen r.2.scope)
            (TwinPhys.ofBody fun q r rest subRun leg => by
              obtain ⟨p4, _, leg4⟩ := terms_subst_twin_phys (rows := rows)
                p13.term.wf p13.phys.1 p13.term.mode hb3 (hv2 val1 rfl) leg subRun
              have hle14 := (p13.trans p4).termLen_le hp0
              have hle34 := p4.termLen_le p13.phys.1
              refine ⟨⟨p13.trans p4, fun v hv => ?_⟩, leg4⟩
              rcases vec_push_mem hpush v hv with hv' | rfl
              · exact (hxs0 v hv').trans_le hle14
              · exact (hv2 v rfl).trans_le hle34) fun ⟨_, _⟩ ⟨p14, hxs4⟩ => ?_
          refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz; exact ⟨p14, hxs4⟩
      | _ =>
        refine TwinPhys.bind (Q := fun r => r.2 = ck1)
          (TwinPhys.ofBody fun q r rest iaRun leg => by
            obtain ⟨_, hsame⟩ := inductive_ind_app_flat_src ck1.en.budget.cancel p1.term.wf leg iaRun
            obtain ⟨_, cut⟩ := body_prefix _ _ iaRun
            exact ⟨hsame, allReplies_suffix (cut ▸ leg)⟩) fun ⟨o, ck2⟩ hsame => ?_
        subst hsame
        refine TwinPhys.lift fun z hz => ?_
        obtain ⟨o1, ho1, hz⟩ := bind_eq_ok hz
        cases Result.ok_injective hz
        refine ⟨p1, fun fam xs hok => ?_⟩
        cases hok
        unfold core.option.Option.map at ho1
        cases o with
        | none => cases Result.ok_injective ho1
        | some _ =>
          dsimp only [inductive.recursive_argument.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeVecU32PairU32VecU32,
            inductive.recursive_argument.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeVecU32PairU32VecU32.call_once] at ho1
          obtain ⟨p2, hp2, ho1⟩ := bind_eq_ok ho1
          cases Result.ok_injective hp2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective ho1))
          exact ⟨hvalBound, hxs1⟩
  · rcases s with p | ⟨c2, e2, xs2, ev2, ctx2⟩
    · refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact hs
    · refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨⟨pTail, hfam⟩, legTail⟩ := hspec hs.1.term.wf hs.1.phys.1 hs.1.term.mode
        (hs.1.hints hints0) hs.2 leg
      exact ⟨⟨hs.1.trans pTail, hfam⟩, legTail⟩

private meta def shareNonPiGoal : Lean.Elab.Tactic.TacticM Unit := do
  let goal :: pending ← Lean.Elab.Tactic.getGoals | throwError "expected a non-Pi loop goal"
  let target ← goal.getType
  let context ← goal.getDecl
  for other in pending do
    other.withContext do
      let otherContext ← other.getDecl
      unless context.lctx.getFVarIds == otherContext.lctx.getFVarIds && target == (← other.getType) do
        throwError "non-Pi loop goals differ"
      other.assign (Lean.mkMVar goal)
  Lean.Elab.Tactic.setGoals [goal]

private theorem positive_err_lift6 {own : Option InputId} {ι : Type _} {A R : ι → Type _}
    {spec : ∀ i, A i → Cursor pureSignature → R i → Cursor pureSignature → Prop}
    {ck1 : check.Checker}
    {α₁ α₂ α₃ α₄ α₅ : Type} {β : Type}
    {Q : Sum β (core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker) → Prop}
    {m1 : Result α₁} {m2 : α₁ → Result α₂} {m3 : α₁ → α₂ → Result α₃}
    {m4 : α₁ → α₂ → α₃ → Result α₄} {m5 : α₁ → α₂ → α₃ → α₄ → Result α₅}
    {m6 : α₁ → α₂ → α₃ → α₄ → α₅ → Result (error_ast.Error error.Diagnostic)}
    (hq : ∀ e1, Q (.inr (.Err e1, ck1))) :
    MBodySpec spec (TwinPhys own Q)
      (.lift (do
        let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2
        let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4
        let e1 ← m6 x1 x2 x3 x4 x5
        Result.ok (Sum.inr (core.result.Result.Err e1, ck1)))) := by
  refine TwinPhys.lift fun z hz => ?_
  obtain ⟨_, _, hz⟩ := bind_eq_ok hz
  obtain ⟨_, _, hz⟩ := bind_eq_ok hz
  obtain ⟨_, _, hz⟩ := bind_eq_ok hz
  obtain ⟨_, _, hz⟩ := bind_eq_ok hz
  obtain ⟨_, _, hz⟩ := bind_eq_ok hz
  obtain ⟨e1, _, hz⟩ := bind_eq_ok hz
  cases Result.ok_injective hz
  exact hq e1

private theorem positive_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind}
    {params levels earlier : Slice U32} {xs : alloc.vec.Vec U32} {argument : U32 × Usize}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hh : EnvHandlesIn ck.en.t rows) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (hxs : ∀ v ∈ xs.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.positive ck e inds params levels earlier xs argument).eval
      (Twin.Body.Kernel.inductive.positive ck e inds params levels earlier xs argument).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ fam xs', r = .Ok (some (fam, xs')) →
        fam.val < termLen ck'.en.t.scope ∧ ∀ v ∈ xs'.val, v.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.positive.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨names, _, run⟩ := body_bind_lift_ok run
  rw [Twin.Body.Kernel.inductive.positive_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 ×
        check.Checker × U32 × alloc.vec.Vec U32 × (U32 × Usize) × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.2.2.2.1.en → EnginePhysOK rows p.2.2.2.2.1.en →
      EnvHandlesIn p.2.2.2.2.1.en.t rows → HasRecMode false p.2.2.2.2.1.en →
      HintBasesUnpacked p.2.2.2.2.1.en.t.scope.hints →
      p.2.2.2.2.2.1.val < termLen p.2.2.2.2.1.en.t.scope →
      (∀ v ∈ p.2.2.2.2.2.2.1.val, v.val < termLen p.2.2.2.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.2.2.2.1.en o.2.en ∧
        ∀ fam xs', o.1 = .Ok (some (fam, xs')) →
          fam.val < termLen o.2.en.t.scope ∧ ∀ v ∈ xs'.val, v.val < termLen o.2.en.t.scope)
        start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, earlier, ck, e, xs, argument, names) q (r, ck') rest run
    wf hp hh mode hints he hxs legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨inds0, params0, levels0, earlier0, c0, e0, xs0, arg0, names0⟩ calls hcalls start value finish lrun
    wf0 hp0 hh0 mode0 hints0 he0 hxs0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ fam xs', o.1 = .Ok (some (fam, xs')) →
      fam.val < termLen o.2.en.t.scope ∧ ∀ v ∈ xs'.val, v.val < termLen o.2.en.t.scope) _)
    calls hcalls start value finish lrun
  refine TwinPhys.bind (Q := fun _ => True)
    (TwinPhys.ofBody fun q occurs rest hoRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ hoRun
      exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩) fun occurs _ => ?_
  let s1Post : Sum Unit (core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker) → Prop
    | .inl _ => True
    | .inr (ro, co) => co = c0 ∧ ∀ fam xs', ro ≠ .Ok (some (fam, xs'))
  refine TwinPhys.bind (Q := s1Post) ?_ fun s1 hs1 => ?_
  · refine TwinPhys.dite (fun _ => TwinPhys.lift fun z hz => by cases Result.ok_injective hz; trivial)
      (fun _ => TwinPhys.bind (Q := fun _ => True)
        (TwinPhys.ofBody fun q _ rest iRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ iRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
        fun _ _ => TwinPhys.lift fun z hz => by
          obtain ⟨b0, _, hz⟩ := bind_eq_ok hz
          cases b0 with
          | true =>
            simp only [↓reduceIte] at hz
            cases Result.ok_injective hz
            exact ⟨rfl, fun _ _ h => (by cases h)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hz
            cases Result.ok_injective hz
            trivial)
  · cases s1 with
    | inr p =>
      rcases p with ⟨ro, co⟩
      rcases hs1 with ⟨rfl, hne⟩
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz
      exact ⟨.refl wf0 hp0.terms mode0, fun fam xs' h => absurd h (hne fam xs')⟩
    | inl _ =>
      refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en ∧
          ∀ e', r.1 = some e' → e'.val < termLen r.2.en.t.scope)
        (TwinPhys.ofBody fun q r rest exRun leg => by
          obtain ⟨p1, hbd, leg1⟩ := inductive_expose_head_twin_phys (rows := rows)
            wf0 hp0 hh0 mode0 he0 leg exRun
          exact ⟨⟨p1, hbd⟩, leg1⟩) fun ⟨o, ck1⟩ ⟨p1, hoBound⟩ => ?_
      have hxs1 : ∀ v ∈ xs0.val, v.val < termLen ck1.en.t.scope :=
        fun v hv => (hxs0 v hv).trans_le (p1.termLen_le hp0.terms)
      have he1 : e0.val < termLen ck1.en.t.scope := he0.trans_le (p1.termLen_le hp0.terms)
      let s2Post : Sum (check.Checker × U32 × alloc.vec.Vec U32)
          (core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) × check.Checker) → Prop
        | .inl (co, eNext, xsNext) => CheckerTwinPhysPost rows c0.en co.en ∧
            eNext.val < termLen co.en.t.scope ∧ ∀ v ∈ xsNext.val, v.val < termLen co.en.t.scope
        | .inr (ro, co) => CheckerTwinPhysPost rows c0.en co.en ∧
            ∀ fam xs', ro = .Ok (some (fam, xs')) →
              fam.val < termLen co.en.t.scope ∧ ∀ v ∈ xs'.val, v.val < termLen co.en.t.scope
      refine TwinPhys.bind (Q := s2Post) ?_ fun s2 hs2 => ?_
      · cases o with
        | some contractum =>
          refine TwinPhys.bind (Q := fun _ => True)
            (TwinPhys.ofBody fun q _ rest bRun leg => by
              obtain ⟨_, cut⟩ := body_prefix _ _ bRun
              exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩) fun ⟨r0, b'⟩ _ => ?_
          have pb := p1.trans (.of_budget p1.term.wf p1.phys.1 p1.term.mode (b := b'))
          cases r0 with
          | Ok _ =>
            refine TwinPhys.lift fun z hz => ?_
            cases Result.ok_injective hz
            exact ⟨pb, hoBound contractum rfl, hxs1⟩
          | Err _ =>
            refine TwinPhys.lift fun z hz => ?_
            cases Result.ok_injective hz
            exact ⟨pb, fun _ _ h => (by cases h)⟩
        | none =>
          refine TwinPhys.lift_bind fun sc hsc => ?_
          have hscEq : sc = ck1.en.t.scope := (Result.ok_injective hsc).symm
          subst hscEq
          refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node ck1.en.t.scope e0 = .ok nv)
            (TwinPhys.ofBody fun q nv rest vnRun leg => by
              obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
              exact ⟨scope_backend.Storage.view_node_flat_src p1.term.wf.storeWF.packed.base
                p1.term.wf.storeWF.extra.base leg vnRun, allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
          have hErrS2 : ∀ e1, s2Post (.inr (.Err e1, ck1)) := fun _ => ⟨p1, fun _ _ h => (by cases h)⟩
          cases nv
          case' Pi a b =>
            have ⟨_, ha, hb⟩ := view_node_pi_bounds p1.phys.1.terms hnv
            refine TwinPhys.bind (Q := fun _ => True)
              (TwinPhys.ofBody fun q _ rest ho2Run leg => by
                obtain ⟨_, cut⟩ := body_prefix _ _ ho2Run
                exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩) fun b1 _ => ?_
            refine TwinPhys.dite (fun _ => ?_) (fun _ => ?_)
            · refine TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ =>
                TwinPhys.bind (Q := fun _ => True)
                  (TwinPhys.ofBody fun q _ rest ixRun leg => by
                    obtain ⟨_, cut⟩ := body_prefix _ _ ixRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
                  fun _ _ => positive_err_lift6 hErrS2
            · refine TwinPhys.bind (Q := fun _ => True)
                (TwinPhys.ofBody fun q _ rest indRun leg => by
                  obtain ⟨_, cut⟩ := body_prefix _ _ indRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
                fun r0 _ => ?_
              cases r0 with
              | Err _ =>
                refine TwinPhys.lift fun z hz => ?_
                cases Result.ok_injective hz; exact ⟨p1, fun _ _ h => (by cases h)⟩
              | Ok _ =>
                refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows ck1.en r.2.en ∧ r.1.val < termLen r.2.en.t.scope)
                  (TwinPhys.ofBody fun q r rest uRun leg => by
                    obtain ⟨p2, hlt, leg2⟩ := inductive_unannotated_twin_phys (rows := rows)
                      p1.term.wf p1.phys.1 p1.term.mode ha leg uRun
                    exact ⟨⟨p2, hlt⟩, leg2⟩) fun ⟨a1, ck2⟩ ⟨p2, _⟩ => ?_
                refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows ck1.en r.2.en ∧
                    ∀ v, r.1 = .Ok v → v.val < termLen r.2.en.t.scope)
                  (TwinPhys.ofBody fun q r rest clRun leg => by
                    obtain ⟨p3, hlt, leg3⟩ := checker_checked_local_twin_phys (rows := rows)
                      p2.term.wf p2.phys.1 p2.term.mode (p2.hints (p1.hints hints0)) leg clRun
                    exact ⟨⟨p2.trans p3, hlt⟩, leg3⟩) fun ⟨r1, ck3⟩ ⟨p23, hv1⟩ => ?_
                have p13 := p1.trans p23
                cases r1 with
                | Err _ =>
                  refine TwinPhys.lift fun z hz => ?_
                  cases Result.ok_injective hz; exact ⟨p13, fun _ _ h => (by cases h)⟩
                | Ok val =>
                  refine TwinPhys.lift_bind fun xs1 hpush => ?_
                  have hb3 : b.val < termLen ck3.en.t.scope := hb.trans_le (p23.termLen_le p1.phys.1)
                  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { ck3.en with t := r.2 } ∧
                      r.1.val < termLen r.2.scope ∧ ∀ v ∈ xs1.val, v.val < termLen r.2.scope)
                    (TwinPhys.ofBody fun q r rest subRun leg => by
                      obtain ⟨p4, heNext, leg4⟩ := terms_subst_twin_phys (rows := rows)
                        p13.term.wf p13.phys.1 p13.term.mode hb3 (hv1 val rfl) leg subRun
                      have hle14 := (p13.trans p4).termLen_le hp0.terms
                      have hle34 := p4.termLen_le p13.phys.1
                      refine ⟨⟨p13.trans p4, heNext, fun v hv => ?_⟩, leg4⟩
                      rcases vec_push_mem hpush v hv with hv' | rfl
                      · exact (hxs0 v hv').trans_le hle14
                      · exact (hv1 v rfl).trans_le hle34) fun ⟨_, _⟩ ⟨p14, heNext, hxs4⟩ => ?_
                  refine TwinPhys.lift fun z hz => ?_
                  cases Result.ok_injective hz; exact ⟨p14, heNext, hxs4⟩
          all_goals
            dsimp only
            clear * - spec own rows c0 ck1 e0 inds0 params0 levels0 earlier0 xs0 arg0 occurs p1 hxs1 he1 s2Post hErrS2
          run_tac shareNonPiGoal
          refine TwinPhys.bind (Q := fun r => r.2 = ck1)
            (TwinPhys.ofBody fun q r rest iaRun leg => by
              obtain ⟨_, hsame⟩ := inductive_ind_app_flat_src ck1.en.budget.cancel p1.term.wf leg iaRun
              obtain ⟨_, cut⟩ := body_prefix _ _ iaRun
              exact ⟨hsame, allReplies_suffix (cut ▸ leg)⟩) fun ⟨o1, ck2⟩ hsame => ?_
          subst hsame
          refine TwinPhys.dite (fun _ => ?_) (fun _ => ?_)
          · refine TwinPhys.bind (Q := fun _ => True)
              (TwinPhys.ofBody fun q _ rest indRun leg => by
                obtain ⟨_, cut⟩ := body_prefix _ _ indRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
              fun r0 _ => ?_
            cases r0 with
            | Ok _ =>
              refine TwinPhys.lift fun z hz => ?_
              cases Result.ok_injective hz
              exact ⟨p1, fun fam xs' h => by cases h; exact ⟨he1, hxs1⟩⟩
            | Err _ =>
              refine TwinPhys.lift fun z hz => ?_
              cases Result.ok_injective hz; exact ⟨p1, fun _ _ h => (by cases h)⟩
          · refine TwinPhys.bind (Q := fun _ => True)
              (TwinPhys.ofBody fun q _ rest chRun leg => by
                obtain ⟨_, cut⟩ := body_prefix _ _ chRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
              fun b1 _ => ?_
            refine TwinPhys.dite (fun _ => ?_) (fun _ => ?_)
            · refine TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ =>
                TwinPhys.bind (Q := fun _ => True)
                  (TwinPhys.ofBody fun q _ rest ixRun leg => by
                    obtain ⟨_, cut⟩ := body_prefix _ _ ixRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
                  fun _ _ => TwinPhys.lift fun z hz => by
                    iterate 7 obtain ⟨_, _, hz⟩ := bind_eq_ok hz
                    cases Result.ok_injective hz; exact hErrS2 _
            · refine TwinPhys.dite (fun _ => ?_) (fun _ => ?_)
              · refine TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ =>
                  TwinPhys.bind (Q := fun _ => True)
                    (TwinPhys.ofBody fun q _ rest ixRun leg => by
                      obtain ⟨_, cut⟩ := body_prefix _ _ ixRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
                    fun _ _ => positive_err_lift6 hErrS2
              · refine TwinPhys.bind (Q := fun _ => True)
                  (TwinPhys.ofBody fun q _ rest indRun leg => by
                    obtain ⟨_, cut⟩ := body_prefix _ _ indRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
                  fun r0 _ => ?_
                cases r0 with
                | Err _ =>
                  refine TwinPhys.lift fun z hz => ?_
                  cases Result.ok_injective hz; exact ⟨p1, fun _ _ h => (by cases h)⟩
                | Ok _ =>
                  refine TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ =>
                    TwinPhys.bind (Q := fun _ => True)
                      (TwinPhys.ofBody fun q _ rest ixRun leg => by
                        obtain ⟨_, cut⟩ := body_prefix _ _ ixRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
                      fun _ _ => positive_err_lift6 hErrS2
      · cases s2 with
        | inr p =>
          refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz; exact hs2
        | inl t =>
          rcases t with ⟨cNext, eNext, xsNext⟩
          refine TwinPhys.call fun q w mid hspec leg => ?_
          have hhNext : EnvHandlesIn cNext.en.t rows :=
            fun n d hd => declHandlesIn_of_prefix (hh0 n d hd) hp0.terms.terms hs2.1.phys.1.terms hs2.1.phys.2.1
          obtain ⟨⟨pTail, hfam⟩, legTail⟩ := hspec hs2.1.term.wf ⟨hs2.1.phys.1, hs2.1.phys.2.2.2.2 hp0.names⟩
            hhNext hs2.1.term.mode (hs2.1.hints hints0) hs2.2.1 hs2.2.2 leg
          exact ⟨⟨hs2.1.trans pTail, hfam⟩, legTail⟩

private theorem prod3_inj {α β γ δ : Type _} {a a' : α} {b b' : β} {c c' : γ} {d d' : δ}
    (h : (a, b, c, d) = (a', b', c', d')) : a = a' ∧ b = b' ∧ c = c' :=
  ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1⟩

private theorem body_lift_bind6_ok {q rest : Cursor pureSignature}
    {α₁ α₂ α₃ α₄ α₅ β γ : Type} {res : γ}
    {m1 : Result α₁} {m2 : α₁ → Result α₂} {m3 : α₁ → α₂ → Result α₃}
    {m4 : α₁ → α₂ → α₃ → Result α₄} {m5 : α₁ → α₂ → α₃ → α₄ → Result α₅}
    {m6 : α₁ → α₂ → α₃ → α₄ → α₅ → Result β} {k : β → γ}
    (run : (Body.lift (do
      let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2
      let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4
      let e1 ← m6 x1 x2 x3 x4 x5; Result.ok (k e1))).eval
      (Body.lift (do
      let x1 ← m1; let x2 ← m2 x1; let x3 ← m3 x1 x2
      let x4 ← m4 x1 x2 x3; let x5 ← m5 x1 x2 x3 x4
      let e1 ← m6 x1 x2 x3 x4 x5; Result.ok (k e1))).entry q = Result.ok (res, rest)) :
    (∃ e1, res = k e1) ∧ rest = q := by
  obtain ⟨hret, hrest⟩ := body_lift_ok run
  obtain ⟨_, _, hret⟩ := bind_eq_ok hret
  obtain ⟨_, _, hret⟩ := bind_eq_ok hret
  obtain ⟨_, _, hret⟩ := bind_eq_ok hret
  obtain ⟨_, _, hret⟩ := bind_eq_ok hret
  obtain ⟨_, _, hret⟩ := bind_eq_ok hret
  obtain ⟨e1, _, hret⟩ := bind_eq_ok hret
  exact ⟨⟨e1, (Result.ok_injective hret).symm⟩, hrest⟩

private theorem check_ctor_cb_param_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {i : Usize} {i1 : U32} {s s2 s3 : Slice U32} {s1 : Slice inductive.Ind} {c1 : inductive.Ctor}
    {v v1 : alloc.vec.Vec U32} {f : inductive.Fields} {b : Bool} {v2 : alloc.vec.Vec (Option (U32 × Usize))}
    {cl' : inductive.check_ctor.closure}
    {b0 b1 b2 b3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hlt : count < i)
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hpar : ∀ x ∈ s.val, x.val < termLen ck.en.t.scope)
    (hopen : ∀ x ∈ v.val, x.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2) (ck, count, a, binder)).eval
      (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2) (ck, count, a, binder)).entry q =
        .ok ((r, ck', cl', b0, b1, b2, b3), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ x, r = .Ok (some x) → x.val < termLen ck'.en.t.scope) ∧
      (∀ x ∈ cl'.2.1.val, x.val < termLen ck'.en.t.scope) ∧
      (∀ x ∈ cl'.2.2.2.1.val, x.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  erw [Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  dsimp only at run
  replace run := (body_dite_pos hlt).symm.trans run
  obtain ⟨p, hpRead, run⟩ := body_bind_lift_ok run
  have hpIn : p.val < termLen ck.en.t.scope := hpar p (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hpRead))
  obtain ⟨pt, _, aRun, run⟩ := body_bind_ok run
  obtain ⟨_, cutA⟩ := body_prefix _ _ aRun
  have leg1 := allReplies_suffix (cutA ▸ legal)
  obtain ⟨s4, mid2, s4Run, run⟩ := body_bind_ok run
  have hs4 : (match s4 with
      | Sum.inl ck1 => CheckerTwinPhysPost rows ck.en ck1.en
      | Sum.inr (r0, ck1, cl0, _, _, _, _) =>
          CheckerTwinPhysPost rows ck.en ck1.en ∧ (∀ x, r0 ≠ .Ok (some x)) ∧ cl0 = (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2)) ∧
      AllReplies (LegalReply pureClosures own) mid2 := by
    by_cases hne : (a != pt) = true
    · replace s4Run := (body_dite_pos hne).symm.trans s4Run
      obtain ⟨⟨r0, ck1⟩, _, isRun, s4Run⟩ := body_bind_ok s4Run
      obtain ⟨p1, leg2⟩ := checker_infer_sort_twin_phys (rows := rows) wf hp.terms mode hints leg1 isRun
      obtain ⟨hret, rfl⟩ := body_lift_ok s4Run
      cases r0 with
      | Ok _ => cases Result.ok_injective hret; exact ⟨p1, leg2⟩
      | Err _ =>
        cases Result.ok_injective hret
        exact ⟨⟨p1, fun _ h => (by cases h), rfl⟩, leg2⟩
    · replace s4Run := (body_dite_neg hne).symm.trans s4Run
      obtain ⟨hret, rfl⟩ := body_lift_ok s4Run
      cases Result.ok_injective hret
      exact ⟨.refl wf hp.terms mode, leg1⟩
  obtain ⟨hs4P, leg2⟩ := hs4
  cases s4 with
  | inr t0 =>
    rcases t0 with ⟨r0, ck1, cl0, k0, k1, k2, k3⟩
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := prod3_inj (Result.ok_injective hret)
    obtain ⟨p1, hne, rfl⟩ := hs4P
    have hle := p1.termLen_le hp.terms
    exact ⟨p1, fun x hx => absurd hx (hne x), fun x hx => (hpar x hx).trans_le hle,
      fun x hx => (hopen x hx).trans_le hle, leg2⟩
  | inl ck1 =>
    obtain ⟨⟨r2, ck2⟩, _, dfRun, run⟩ := body_bind_ok run
    obtain ⟨p2, leg3⟩ := checker_defeq_twin_phys (rows := rows) hs4P.term.wf hs4P.phys.1 hs4P.term.mode
      (hs4P.hints hints) leg2 dfRun
    have p12 := hs4P.trans p2
    have hle := p12.termLen_le hp.terms
    cases r2 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := prod3_inj (Result.ok_injective hret)
      exact ⟨p12, fun _ h => (by cases h), fun x hx => (hpar x hx).trans_le hle,
        fun x hx => (hopen x hx).trans_le hle, leg3⟩
    | Ok bval =>
      by_cases hb : bval = true
      · replace run := (body_dite_pos hb).symm.trans run
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨v3, hv3, hret⟩ := bind_eq_ok hret
        obtain ⟨rfl, rfl, rfl⟩ := prod3_inj (Result.ok_injective hret)
        refine ⟨p12, fun x hx => by cases hx; exact hpIn.trans_le hle,
          fun x hx => (hpar x hx).trans_le hle, fun x hx => ?_, leg3⟩
        rcases vec_push_mem hv3 x hx with hx' | rfl
        · exact (hopen x hx').trans_le hle
        · exact hpIn.trans_le hle
      · replace run := (body_dite_neg hb).symm.trans run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, ixRun, run⟩ := body_bind_ok run
        obtain ⟨_, cutX⟩ := body_prefix _ _ ixRun
        have leg4 := allReplies_suffix (cutX ▸ leg3)
        obtain ⟨⟨e1, heq⟩, hrest⟩ := body_lift_bind6_ok run
        obtain ⟨hr, hck, hcl⟩ := prod3_inj heq
        rw [hr, hck, hcl, hrest]
        exact ⟨p12, fun _ h => (by cases h), fun x hx => (hpar x hx).trans_le hle,
          fun x hx => (hopen x hx).trans_le hle, leg4⟩

private theorem check_ctor_cb_field_level_ok {own : Option InputId}
    {ck1 : check.Checker} {count : Usize} {i1 val : U32} {c1 : inductive.Ctor} {bEq : Bool}
    {T : Type} {P : T → Prop}
    {idxBody : verified_arena.Arena (alloc.sync.Arc Str) → Usize → Body pureSignature (alloc.sync.Arc Str)}
    {errFn : Usize → alloc.sync.Arc Str → Result (Sum Unit T)}
    {s4 : Sum Unit T}
    {body : Body pureSignature (Sum Unit T)}
    {q rest : Cursor pureSignature}
    (leg2 : AllReplies (LegalReply pureClosures own) q)
    (herr : ∀ i2 a2 res, errFn i2 a2 = .ok res → Sum.elim (fun _ => True) P res)
    (hbody : body = if bEq = true then Body.lift (Result.ok (Sum.inl ())) else
      Body.bind (Twin.Body.Kernel.universe.Terms.level_le ck1.en.t val i1) fun levelOK =>
        if levelOK = true then Body.lift (Result.ok (Sum.inl ())) else
          Body.bind (Body.lift (lift (Usize.wrapping_add count 1#usize))) fun i2 =>
          Body.bind (Body.lift (env.Environment.impl.names ck1.en.env)) fun a1 =>
          Body.bind (Body.lift (lift (UScalar.cast .Usize c1.d.name))) fun i3 =>
          Body.bind (idxBody a1 i3) fun a2 =>
          Body.lift (errFn i2 a2))
    (s4Run : body.eval body.entry q = Result.ok (s4, rest)) :
    Sum.elim (fun _ => True) P s4 ∧
      AllReplies (LegalReply pureClosures own) rest := by
  subst hbody
  by_cases hbEq : bEq = true
  · replace s4Run := (body_dite_pos hbEq).symm.trans s4Run
    obtain ⟨hret, rfl⟩ := body_lift_ok s4Run
    cases Result.ok_injective hret; exact ⟨trivial, leg2⟩
  · replace s4Run := (body_dite_neg hbEq).symm.trans s4Run
    obtain ⟨levelOK, _, leRun, s4Run⟩ := body_bind_ok s4Run
    obtain ⟨_, cutL⟩ := body_prefix _ _ leRun
    have legL := allReplies_suffix (cutL ▸ leg2)
    by_cases hb2 : levelOK = true
    · replace s4Run := (body_dite_pos hb2).symm.trans s4Run
      obtain ⟨hret, rfl⟩ := body_lift_ok s4Run
      cases Result.ok_injective hret; exact ⟨trivial, legL⟩
    · replace s4Run := (body_dite_neg hb2).symm.trans s4Run
      obtain ⟨i2, _, s4Run⟩ := body_bind_lift_ok s4Run
      obtain ⟨a1, _, s4Run⟩ := body_bind_lift_ok s4Run
      obtain ⟨i3, _, s4Run⟩ := body_bind_lift_ok s4Run
      obtain ⟨a2, _, ixRun, s4Run⟩ := body_bind_ok s4Run
      obtain ⟨_, cutX⟩ := body_prefix _ _ ixRun
      have legX := allReplies_suffix (cutX ▸ legL)
      obtain ⟨hret, hrest⟩ := body_lift_ok s4Run
      exact ⟨herr i2 a2 s4 hret, hrest ▸ legX⟩

private theorem check_ctor_cb_field_shape {own : Option InputId} {rows : U32 → Option env.Decl}
    {s s2 : Slice U32} {s1 : Slice inductive.Ind} {c1 : inductive.Ctor}
    {v1 : alloc.vec.Vec U32} {f : inductive.Fields}
    {ck ck1 : check.Checker} {count : Usize} {a : U32}
    {T : Type} {P : check.Checker → T → Prop}
    {onRes1 onRes2 : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic) ×
      check.Checker → Result (Sum (inductive.Ctor × inductive.Fields × check.Checker × Option (U32 × alloc.vec.Vec U32)) T)}
    {s5 : Sum (inductive.Ctor × inductive.Fields × check.Checker × Option (U32 × alloc.vec.Vec U32)) T}
    {q rest : Cursor pureSignature}
    (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (ha : a.val < termLen ck.en.t.scope)
    (p1 : CheckerTwinPhysPost rows ck.en ck1.en)
    (leg3 : AllReplies (LegalReply pureClosures own) q)
    {body : Body pureSignature _}
    (s5Run : body.eval body.entry q = .ok (s5, rest))
    (hbody : body = inductive.Fields.rec
      (if _ : c1.d.unsafe_ = true then
        Body.bind (Twin.Body.Kernel.inductive.recursive_argument ck1 a s1 s s2) fun x => Body.lift (onRes1 x)
      else
        Body.bind (Twin.Body.Kernel.inductive.positive ck1 a s1 s s2 v1.deref
          (alloc.vec.Vec.new U32) (c1.d.name, count)) fun x => Body.lift (onRes2 x))
      (Body.lift (Result.ok (Sum.inl (c1, inductive.Fields.Restored, ck1, none)))) f)
    (hres1 : ∀ r2 ck2 out, onRes1 (r2, ck2) = .ok out →
      Sum.elim (fun (t : inductive.Ctor × inductive.Fields × check.Checker × Option (U32 × alloc.vec.Vec U32)) =>
        t.2.2.1 = ck2 ∧ r2 = .Ok t.2.2.2) (fun t => P ck2 t) out)
    (hres2 : ∀ r2 ck2 out, onRes2 (r2, ck2) = .ok out →
      Sum.elim (fun (t : inductive.Ctor × inductive.Fields × check.Checker × Option (U32 × alloc.vec.Vec U32)) =>
        t.2.2.1 = ck2 ∧ r2 = .Ok t.2.2.2) (fun t => P ck2 t) out) :
    Sum.elim
      (fun (t : inductive.Ctor × inductive.Fields × check.Checker × Option (U32 × alloc.vec.Vec U32)) =>
        CheckerTwinPhysPost rows ck.en t.2.2.1.en ∧
        ∀ fam xs, t.2.2.2 = some (fam, xs) →
          fam.val < termLen t.2.2.1.en.t.scope ∧ ∀ x ∈ xs.val, x.val < termLen t.2.2.1.en.t.scope)
      (fun t => ∃ ck2, CheckerTwinPhysPost rows ck.en ck2.en ∧ P ck2 t)
      s5 ∧ AllReplies (LegalReply pureClosures own) rest := by
  subst hbody
  have hle1 := p1.termLen_le hp.terms
  cases f with
  | Restored =>
    obtain ⟨hret, rfl⟩ := body_lift_ok s5Run
    cases Result.ok_injective hret
    exact ⟨⟨p1, fun _ _ h => (by cases h)⟩, leg3⟩
  | Positive =>
    by_cases huns : c1.d.unsafe_ = true
    · replace s5Run := (body_dite_pos huns).symm.trans s5Run
      obtain ⟨⟨r2, ck2⟩, _, raRun, s5Run⟩ := body_bind_ok s5Run
      obtain ⟨p2, hfam, leg4⟩ := recursive_argument_twin_phys (rows := rows)
        p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg3 raRun
      obtain ⟨hret, rfl⟩ := body_lift_ok s5Run
      have hr := hres1 r2 ck2 s5 hret
      cases s5 with
      | inl t =>
        obtain ⟨hckEq, hr2⟩ := hr
        dsimp only [Sum.elim]
        rw [hckEq]
        exact ⟨⟨p1.trans p2, fun fam xs h => hfam fam xs (hr2.trans (congrArg core.result.Result.Ok h))⟩, leg4⟩
      | inr t => exact ⟨⟨ck2, p1.trans p2, hr⟩, leg4⟩
    · replace s5Run := (body_dite_neg huns).symm.trans s5Run
      obtain ⟨⟨r2, ck2⟩, _, posRun, s5Run⟩ := body_bind_ok s5Run
      have hh1 : EnvHandlesIn ck1.en.t rows :=
        fun n d hd => declHandlesIn_of_prefix (hh n d hd) hp.terms.terms p1.phys.1.terms p1.phys.2.1
      obtain ⟨p2, hfam, leg4⟩ := positive_twin_phys (rows := rows)
        p1.term.wf ⟨p1.phys.1, p1.phys.2.2.2.2 hp.names⟩ hh1 p1.term.mode (p1.hints hints)
        (ha.trans_le hle1) (fun _ h => by simp [alloc.vec.Vec.new] at h) leg3 posRun
      obtain ⟨hret, rfl⟩ := body_lift_ok s5Run
      have hr := hres2 r2 ck2 s5 hret
      cases s5 with
      | inl t =>
        obtain ⟨hckEq, hr2⟩ := hr
        dsimp only [Sum.elim]
        rw [hckEq]
        exact ⟨⟨p1.trans p2, fun fam xs h => hfam fam xs (hr2.trans (congrArg core.result.Result.Ok h))⟩, leg4⟩
      | inr t => exact ⟨⟨ck2, p1.trans p2, hr⟩, leg4⟩

private theorem check_ctor_cb_field_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {i : Usize} {i1 : U32} {s s2 s3 : Slice U32} {s1 : Slice inductive.Ind} {c1 : inductive.Ctor}
    {v v1 : alloc.vec.Vec U32} {f : inductive.Fields} {b : Bool} {v2 : alloc.vec.Vec (Option (U32 × Usize))}
    {cl' : inductive.check_ctor.closure}
    {b0 b1 b2 b3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (hlt : ¬ count < i)
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hh : EnvHandlesIn ck.en.t rows) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (ha : a.val < termLen ck.en.t.scope)
    (hpar : ∀ x ∈ s.val, x.val < termLen ck.en.t.scope)
    (hopen : ∀ x ∈ v.val, x.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2) (ck, count, a, binder)).eval
      (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2) (ck, count, a, binder)).entry q =
        .ok ((r, ck', cl', b0, b1, b2, b3), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ x, r = .Ok (some x) → x.val < termLen ck'.en.t.scope) ∧
      (∀ x ∈ cl'.2.1.val, x.val < termLen ck'.en.t.scope) ∧
      (∀ x ∈ cl'.2.2.2.1.val, x.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  erw [Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at run
  dsimp only at run
  replace run := (body_dite_neg hlt).symm.trans run
  obtain ⟨⟨r1, ck1⟩, _, isRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := checker_infer_sort_twin_phys (rows := rows) wf hp.terms mode hints legal isRun
  have hle1 := p1.termLen_le hp.terms
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := prod3_inj (Result.ok_injective hret)
    exact ⟨p1, fun _ h => (by cases h), fun x hx => (hpar x hx).trans_le hle1,
      fun x hx => (hopen x hx).trans_le hle1, leg1⟩
  | Ok val =>
    obtain ⟨bEq, _, eqRun, run⟩ := body_bind_ok run
    obtain ⟨_, cutE⟩ := body_prefix _ _ eqRun
    have leg2 := allReplies_suffix (cutE ▸ leg1)
    obtain ⟨s4, mid3, s4Run, run⟩ := body_bind_ok run
    obtain ⟨hs4P, leg3⟩ := check_ctor_cb_field_level_ok
      (P := fun t => t.2.1 = ck1 ∧ (∀ x, t.1 ≠ core.result.Result.Ok (some x)) ∧
        t.2.2.1 = (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2))
      leg2 (fun _ _ res h => by
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨_, _, h⟩ := bind_eq_ok h
        obtain ⟨e, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨rfl, fun _ h => (by cases h), rfl⟩)
      rfl s4Run
    clear leg2 leg1 eqRun isRun
    cases s4 with
    | inr t0 =>
      rcases t0 with ⟨r0, ck0, cl0, k0, k1, k2, k3⟩
      obtain ⟨hret, hrest⟩ := body_lift_ok run
      obtain ⟨hr, hck, hcl⟩ := prod3_inj (Result.ok_injective hret)
      obtain ⟨hck0, hne, hcl0⟩ := hs4P
      dsimp only at hck0 hne hcl0
      rw [← hr, ← hck, hck0, ← hcl, hcl0, hrest]
      exact ⟨p1, fun x hx => absurd hx (hne x), fun x hx => (hpar x hx).trans_le hle1,
        fun x hx => (hopen x hx).trans_le hle1, leg3⟩
    | inl _ =>
      obtain ⟨s5, mid4, s5Run, fieldTail⟩ := body_bind_ok run
      obtain ⟨hs5P, leg4⟩ := check_ctor_cb_field_shape
        (P := fun ck2 (t : core.result.Result (Option U32) (error_ast.Error error.Diagnostic) × check.Checker ×
            inductive.check_ctor.closure ×
            (inductive.check_ctor.closure → inductive.check_ctor.closure) ×
            (inductive.check_ctor.closure → inductive.check_ctor.closure) ×
            (inductive.check_ctor.closure → inductive.check_ctor.closure) ×
            (inductive.check_ctor.closure → inductive.check_ctor.closure)) =>
          t.2.1 = ck2 ∧ (∀ x, t.1 ≠ core.result.Result.Ok (some x)) ∧
          t.2.2.1 = (i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2))
        hp hh hints ha p1 leg3 s5Run rfl
        (fun r2 ck2 out h => by
          cases r2 with
          | Ok sh => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
          | Err _ => cases Result.ok_injective h; exact ⟨rfl, fun _ h => (by cases h), rfl⟩)
        (fun r2 ck2 out h => by
          cases r2 with
          | Ok sh => cases Result.ok_injective h; exact ⟨rfl, rfl⟩
          | Err _ => cases Result.ok_injective h; exact ⟨rfl, fun _ h => (by cases h), rfl⟩)
      clear s5Run run leg3
      cases s5 with
      | inr t0 =>
        rcases t0 with ⟨r0, ck2, cl0, k0, k1, k2, k3⟩
        obtain ⟨hret, hrest⟩ := body_lift_ok fieldTail
        obtain ⟨hr, hck, hcl⟩ := prod3_inj (Result.ok_injective hret)
        obtain ⟨ck2', p12, hck2, hne, hcl0⟩ := hs5P
        dsimp only at hck2 hne hcl0
        have hle12 := p12.termLen_le hp.terms
        rw [← hr, ← hck, hck2, ← hcl, hcl0, hrest]
        exact ⟨p12, fun x hx => absurd hx (hne x), fun x hx => (hpar x hx).trans_le hle12,
          fun x hx => (hopen x hx).trans_le hle12, leg4⟩
      | inl t0 =>
        rcases t0 with ⟨c3, f1, ck2, shape⟩
        obtain ⟨p12, hshape⟩ := hs5P
        obtain ⟨_, _, fieldTail⟩ := body_bind_lift_ok fieldTail
        obtain ⟨_, _, vRun, fieldTail⟩ := body_bind_ok fieldTail
        obtain ⟨_, cutV⟩ := body_prefix _ _ vRun
        have leg5 := allReplies_suffix (cutV ▸ leg4)
        obtain ⟨b2, _, fieldTail⟩ := body_bind_lift_ok fieldTail
        obtain ⟨_, _, b3Run, fieldTail⟩ := body_bind_ok fieldTail
        obtain ⟨_, cutB3⟩ := body_prefix _ _ b3Run
        have leg6 := allReplies_suffix (cutB3 ▸ leg5)
        have ha2 : a.val < termLen ck2.en.t.scope := ha.trans_le (p12.termLen_le hp.terms)
        obtain ⟨⟨a1, ck3⟩, _, uRun, fieldTail⟩ := body_bind_ok fieldTail
        obtain ⟨p3, ha3, leg7⟩ := inductive_unannotated_twin_phys (rows := rows)
          p12.term.wf p12.phys.1 p12.term.mode ha2 leg6 uRun
        have p13 := p12.trans p3
        obtain ⟨⟨x, ck4⟩, _, locRun, fieldTail⟩ := body_bind_ok fieldTail
        obtain ⟨p4, hx4, leg8⟩ := checker_local_twin_phys (rows := rows)
          p13.term.wf p13.phys.1 p13.term.mode ha3 (fun _ h => by cases h) leg7 locRun
        have p14 := p13.trans p4
        have hle14 := p14.termLen_le hp.terms
        cases shape with
        | none =>
          obtain ⟨hret, hrest⟩ := body_lift_ok fieldTail
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨v4, hv4, hret⟩ := bind_eq_ok hret
          obtain ⟨hr, hck, hcl⟩ := prod3_inj (Result.ok_injective hret)
          rw [hr.symm, hck.symm, hcl.symm, hrest]
          refine ⟨p14, fun z hz => by cases hz; exact hx4, fun z hz => (hpar z hz).trans_le hle14, fun z hz => ?_, leg8⟩
          rcases vec_push_mem hv4 z hz with hz' | rfl
          · exact (hopen z hz').trans_le hle14
          · exact hx4
        | some p =>
          rcases p with ⟨family, xs⟩
          obtain ⟨famB, xsB⟩ := hshape family xs rfl
          have hle24 : termLen ck2.en.t.scope ≤ termLen ck4.en.t.scope := (p3.trans p4).termLen_le p12.phys.1
          obtain ⟨bs, hbs, runA⟩ := body_bind_lift_ok fieldTail
          rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hbs
          cases Result.ok_injective hbs
          obtain ⟨it, hit, runB⟩ := body_bind_lift_ok runA
          unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hit
          cases Result.ok_injective hit
          obtain ⟨bs1, _, lpRun, runC⟩ := body_bind_ok runB
          obtain ⟨hlp, rfl⟩ := body_lift_ok lpRun
          have hbs1 : ∀ z ∈ (alloc.vec.Vec.deref bs1).val, z.val < termLen ck4.en.t.scope := by
            have hrest := ctor_binders_loop_ok _ _ _ hlp
            simp only [sliceRest, List.drop_zero] at hrest
            intro z hz
            have hmem : z ∈ v.val ++ xs.val := by
              have hxsEq : xs.slice.val = xs.val := rfl
              rw [← hxsEq, ← hrest]
              simpa [alloc.vec.Vec.deref] using hz
            rcases List.mem_append.mp hmem with hzv | hzx
            · exact (hopen z hzv).trans_le hle14
            · exact (xsB z hzx).trans_le hle24
          obtain ⟨⟨_, ck5⟩, _, bndRun, runD⟩ := body_bind_ok runC
          obtain ⟨p5, _, leg9⟩ := checker_bind_twin_phys (rows := rows)
            p14.term.wf p14.phys.1 p14.term.mode hbs1 (famB.trans_le hle24) leg8 bndRun
          have p15 := p14.trans p5
          have hle15 := p15.termLen_le hp.terms
          have hle45 := p5.termLen_le p14.phys.1
          obtain ⟨hret, hrest⟩ := body_lift_ok runD
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          obtain ⟨v5, hv5, hret⟩ := bind_eq_ok hret
          obtain ⟨hr, hck, hcl⟩ := prod3_inj (Result.ok_injective hret)
          rw [hr.symm, hck.symm, hcl.symm, hrest]
          refine ⟨p15, fun z hz => by cases hz; exact hx4.trans_le hle45,
            fun z hz => (hpar z hz).trans_le hle15, fun z hz => ?_, leg9⟩
          rcases vec_push_mem hv5 z hz with hz' | rfl
          · exact (hopen z hz').trans_le hle15
          · exact hx4.trans_le hle45

private theorem check_ctor_cb_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {cl cl' : inductive.check_ctor.closure}
    {b0 b1 b2 b3 : inductive.check_ctor.closure → inductive.check_ctor.closure}
    {ck ck' : check.Checker} {count : Usize} {a binder : U32}
    {r : core.result.Result (Option U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hh : EnvHandlesIn ck.en.t rows) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (ha : a.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ cl.2.1.val, v.val < termLen ck.en.t.scope)
    (hopen : ∀ v ∈ cl.2.2.2.1.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).eval
      (Twin.Body.Kernel.inductive.check_ctor.closure.Insts.CoreOpsFunctionFnMutTupleMut13CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut
      cl (ck, count, a, binder)).entry q = .ok ((r, ck', cl', b0, b1, b2, b3), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ v, r = .Ok (some v) → v.val < termLen ck'.en.t.scope) ∧
      (∀ v ∈ cl'.2.1.val, v.val < termLen ck'.en.t.scope) ∧
      (∀ v ∈ cl'.2.2.2.1.val, v.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rcases cl with ⟨i, s, c1, v, i1, f, s1, s2, v1, s3, b, v2⟩
  by_cases hlt : count < i
  · exact check_ctor_cb_param_twin_phys hlt wf hp mode hints hpar hopen legal run
  · exact check_ctor_cb_field_twin_phys hlt wf hp hh mode hints ha hpar hopen legal run

private theorem checker_telescope_check_ctor_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {cl cl1 cl2 cl3 cl4 : inductive.check_ctor.closure}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hh : EnvHandlesIn ck.en.t rows) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ cl.2.1.val, v.val < termLen ck.en.t.scope)
    (hopen : ∀ v ∈ cl.2.2.2.1.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure ck e cl).entry q =
        .ok ((r, ck', cl1, cl2, cl3, cl4), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure.eq_body] at run
  obtain ⟨⟨r0, cOut, clOut, k0, k1, k2, k3⟩, _, lpRun, run⟩ := body_bind_ok run
  obtain ⟨hfin, rfl⟩ := body_lift_ok run
  have hfinEq := Result.ok_injective hfin
  rw [Twin.Body.Kernel.check.Checker.telescope01check_ctorclosure_loop.eq_body] at lpRun
  rcases cl with ⟨i, s, c, v, i1, f, s1, s2, v1, s3, b, v2⟩
  dsimp only at hpar hopen lpRun
  let spec (_ : Unit)
      (p : (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
           (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
           (inductive.check_ctor.closure → Bool) ×
           (inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize))) ×
           check.Checker × inductive.check_ctor.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) ×
             check.Checker × inductive.check_ctor.closure ×
             (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
             (inductive.check_ctor.closure → alloc.vec.Vec U32) ×
             (inductive.check_ctor.closure → Bool) ×
             (inductive.check_ctor.closure → alloc.vec.Vec (Option (U32 × Usize))))
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.2.2.2.1.en → EnginePhysOK rows p.2.2.2.2.1.en →
      EnvHandlesIn p.2.2.2.2.1.en.t rows → HasRecMode false p.2.2.2.2.1.en →
      HintBasesUnpacked p.2.2.2.2.1.en.t.scope.hints →
      p.2.2.2.2.2.2.2.val < termLen p.2.2.2.2.1.en.t.scope →
      (∀ z ∈ p.2.2.2.2.2.1.2.1.val, z.val < termLen p.2.2.2.2.1.en.t.scope) →
      (∀ z ∈ p.2.2.2.2.2.1.2.2.2.1.val, z.val < termLen p.2.2.2.2.1.en.t.scope) →
      (∀ z ∈ p.2.2.2.2.2.2.1.val, z.val < termLen p.2.2.2.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.2.2.2.1.en o.2.1.en) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ ()
    ((fun c3 => let (_, _, _, v3, _, _, _, _, _, _, _, _) := c3; v3),
     (fun c3 => let (_, _, _, _, _, _, _, _, v3, _, _, _) := c3; v3),
     (fun c3 => let (_, _, _, _, _, _, _, _, _, _, b1, _) := c3; b1),
     (fun c3 => let (_, _, _, _, _, _, _, _, _, _, _, v3) := c3; v3),
     ck, (i, s, c, v, i1, f, s1, s2, v1, s3, b, v2), alloc.vec.Vec.new U32, e)
    q (r0, cOut, clOut, k0, k1, k2, k3) rest lpRun wf hp hh mode hints he hpar hopen (fun _ h => nomatch h) legal
  · cases hfinEq; exact hmain
  intro _ ⟨bk0, bk1, bk2, bk3, c0, nxt0, vals0, body0⟩ calls hcalls start value finish lrun
    wf0 hp0 hh0 mode0 hints0 hbody0 hpar0 hopen0 hvals0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.1.en) _)
    calls hcalls start value finish lrun
  rcases nxt0 with ⟨ni, ns, nc, nv0, ni1, nf, ns1, ns2, nv1, ns3, nb, nv2⟩
  dsimp only at hpar0 hopen0 ⊢
  refine TwinPhys.lift_bind fun sc hsc => ?_
  have hscEq : sc = c0.en.t.scope := (Result.ok_injective hsc).symm
  subst hscEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c0.en.t.scope body0 = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wf0.storeWF.packed.base wf0.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv
  case' Pi a b1 =>
    have ⟨_, ha, hb1⟩ := view_node_pi_bounds hp0.terms.terms hnv
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
        r.1.val < termLen r.2.scope)
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, hdom, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0.terms mode0 ha
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨⟨p1, hdom⟩, leg1⟩) fun ⟨dom, t1⟩ ⟨p1, hdom⟩ => ?_
    dsimp only at p1 hdom
    have hle1 := p1.termLen_le hp0.terms
    have hh1 : EnvHandlesIn t1 rows :=
      fun n d hd => declHandlesIn_of_prefix (hh0 n d hd) hp0.terms.terms p1.phys.1.terms p1.phys.2.1
    refine TwinPhys.bind (Q := fun cbOut =>
        CheckerTwinPhysPost rows c0.en cbOut.2.1.en ∧
        (∀ z, cbOut.1 = .Ok (some z) → z.val < termLen cbOut.2.1.en.t.scope) ∧
        (∀ z ∈ cbOut.2.2.1.2.1.val, z.val < termLen cbOut.2.1.en.t.scope) ∧
        (∀ z ∈ cbOut.2.2.1.2.2.2.1.val, z.val < termLen cbOut.2.1.en.t.scope))
      (TwinPhys.ofBody fun q cbOut rest cbRun leg => by
        obtain ⟨p2, hok, hpar2, hopen2, leg2⟩ := check_ctor_cb_twin_phys (rows := rows)
          (ck := { c0 with en := { c0.en with t := t1 } })
          p1.term.wf ⟨p1.phys.1, p1.phys.2.2.2.2 hp0.names⟩ hh1 p1.term.mode (p1.hints hints0)
          hdom (fun z hz => (hpar0 z hz).trans_le hle1) (fun z hz => (hopen0 z hz).trans_le hle1) leg cbRun
        exact ⟨⟨p1.trans p2, hok, hpar2, hopen2⟩, leg2⟩)
      fun ⟨r1, c1, nxt1, cb0, cb1, cb2, cb3⟩ ⟨p12, hok1, hpar1, hopen1⟩ => ?_
    have hle12 := p12.termLen_le hp0.terms
    have hvals2 : ∀ z ∈ vals0.val, z.val < termLen c1.en.t.scope :=
      fun z hz => (hvals0 z hz).trans_le hle12
    cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact p12
    | Ok opt =>
      cases opt with
      | none =>
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c1.en with t := r.2 })
          (TwinPhys.ofBody fun q r rest s2Run leg => by
            obtain ⟨p3, _, leg3⟩ := terms_subst_many_twin_phys (rows := rows)
              p12.term.wf p12.phys.1 p12.term.mode (hbody0.trans_le hle12)
              (by simpa [alloc.vec.Vec.deref] using hvals2) leg s2Run
            exact ⟨p12.trans p3, leg3⟩) fun ⟨_, _⟩ p123 => ?_
        refine TwinPhys.lift fun z hz => ?_
        cases Result.ok_injective hz; exact p123
      | some v3 =>
        refine TwinPhys.lift_bind fun vals1 hpush => ?_
        have hvals3 : ∀ z ∈ vals1.val, z.val < termLen c1.en.t.scope := fun z hz => by
          rcases vec_push_mem hpush z hz with hz' | rfl
          · exact hvals2 z hz'
          · exact hok1 z rfl
        have hh2 : EnvHandlesIn c1.en.t rows :=
          fun n d hd => declHandlesIn_of_prefix (hh0 n d hd) hp0.terms.terms p12.phys.1.terms p12.phys.2.1
        refine TwinPhys.call fun q w mid hspec leg => ?_
        obtain ⟨pTail, legTail⟩ := hspec p12.term.wf ⟨p12.phys.1, p12.phys.2.2.2.2 hp0.names⟩
          hh2 p12.term.mode (p12.hints hints0) (hb1.trans_le hle12) hpar1 hopen1 hvals3 leg
        exact ⟨p12.trans pTail, legTail⟩
  all_goals
    dsimp only
    clear * - spec own rows c0 vals0 body0 wf0 hp0 mode0 hints0 hbody0 hvals0
  run_tac shareNonPiGoal
  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 })
    (TwinPhys.ofBody fun q r rest sRun leg => by
      obtain ⟨p1, _, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0.terms mode0 hbody0
        (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
      exact ⟨p1, leg1⟩) fun ⟨_, _⟩ p1 => ?_
  refine TwinPhys.lift fun z hz => ?_
  cases Result.ok_injective hz; exact p1

private def ctorLoopOutChecker :
    Sum (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic) × check.Checker)
      (Bool × check.Checker) → check.Checker
  | .inl (_, c) => c
  | .inr (_, c) => c

private theorem check_ctor_loop_checker_eq {own : Option InputId}
    {inds : Slice inductive.Ind} {ck : check.Checker} {c : inductive.Ctor} {result : U32}
    {fields : inductive.Fields} {np : Usize} {reflexive : Bool}
    {recursive_fields opened : alloc.vec.Vec U32} {shapes : alloc.vec.Vec (Option (U32 × Usize))}
    {values : alloc.vec.Vec U32} {ty : U32} {count idx : Usize} {indices : alloc.vec.Vec U32}
    {iter : core.slice.iter.Iter U32} {i : inductive.Ind}
    {s : Slice scope_backend.PackedNode} {s1 : Slice (Array U32 2#usize)} {s2 : Slice env.DeclMeta}
    {e : env.Environment} {c1 : synthetic.Context}
    {s3 : Slice scope_backend.PackedNode} {s4 : Slice (Array U32 2#usize)} {s5 : Slice env.DeclMeta}
    {e1 : env.Environment} {c2 : synthetic.Context}
    {q rest : Cursor pureSignature}
    {w : Sum (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic) × check.Checker)
      (Bool × check.Checker)}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields
      opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).eval
      (Twin.Body.Kernel.inductive.check_ctor_loop inds ck c result fields np reflexive recursive_fields
      opened shapes values ty count idx indices iter i s s1 s2 e c1 s3 s4 s5 e1 c2).entry q = .ok (w, rest)) :
    ctorLoopOutChecker w = ck ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × check.Checker × inductive.Ctor × U32 × inductive.Fields × Usize × Bool ×
        alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize)) × alloc.vec.Vec U32 × U32 ×
        Usize × Usize × alloc.vec.Vec U32 × core.slice.iter.Iter U32 × inductive.Ind ×
        Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment ×
        synthetic.Context × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
        env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : Sum (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic) × check.Checker)
        (Bool × check.Checker))
      (finish : Cursor pureSignature) : Prop :=
    TwinPhys own (fun o => ctorLoopOutChecker o = p.2.1) start out finish
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx, indices,
     iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2) q w rest run legal
  intro _ ⟨inds, ck, c, result, fields, np, reflexive, recursive_fields, opened, shapes, values, ty, count, idx,
    indices, iter, i, s, s1, s2, e, c1, s3, s4, s5, e1, c2⟩ calls hcalls start value finish lrun
  refine (?_ : MBodySpec spec (TwinPhys own fun o => ctorLoopOutChecker o = ck) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun ⟨o, iter1⟩ _ => ?_
  let stepCheck :
      Sum (core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic))
        (Sum (check.Checker × inductive.Ctor × U32 × inductive.Fields × Usize × Bool × alloc.vec.Vec U32 ×
              alloc.vec.Vec U32 × alloc.vec.Vec (Option (U32 × Usize)) × alloc.vec.Vec U32 × U32 × Usize ×
              Usize × alloc.vec.Vec U32 × core.slice.iter.Iter U32 × inductive.Ind ×
              Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
              env.Environment × synthetic.Context × Slice scope_backend.PackedNode × Slice (Array U32 2#usize) ×
              Slice env.DeclMeta × env.Environment × synthetic.Context)
          (Bool × check.Checker)) → Prop
    | .inl _ => True
    | .inr (.inl (c0, _)) => c0 = ck
    | .inr (.inr (_, c0)) => c0 = ck
  refine TwinPhys.bind (Q := stepCheck) ?_ fun s6 hs6 => ?_
  · rcases o with _ | index
    · refine TwinPhys.lift fun z hz => ?_
      obtain ⟨i1, _, hz⟩ := bind_eq_ok hz
      obtain ⟨s7, hs7, hz⟩ := bind_eq_ok hz
      by_cases h1 : (i1.d.name != c.induct) = true
      · simp only [h1, ↓reduceIte] at hs7
        cases Result.ok_injective hs7; obtain ⟨_, _, hz⟩ := bind_eq_ok hz
        cases Result.ok_injective hz; trivial
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs7
        obtain ⟨s8, hs8, hs7⟩ := bind_eq_ok hs7
        by_cases h2 : count < np
        · simp only [h2, ↓reduceIte] at hs8
          cases Result.ok_injective hs8; cases Result.ok_injective hs7
          obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; trivial
        · simp only [h2, ↓reduceIte] at hs8
          obtain ⟨i2, _, hs8⟩ := bind_eq_ok hs8
          obtain ⟨s9, hs9, hs8⟩ := bind_eq_ok hs8
          by_cases h3 : (i2 != c.fields) = true
          · simp only [h3, ↓reduceIte] at hs9
            cases Result.ok_injective hs9; cases Result.ok_injective hs8; cases Result.ok_injective hs7
            obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; trivial
          · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hs9
            obtain ⟨_, _, hs9⟩ := bind_eq_ok hs9
            obtain ⟨_, _, hs9⟩ := bind_eq_ok hs9
            obtain ⟨b0, _, hs9⟩ := bind_eq_ok hs9
            cases b0 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hs9
              cases Result.ok_injective hs9; cases Result.ok_injective hs8; cases Result.ok_injective hs7
              cases Result.ok_injective hz; rfl
            | true =>
              simp only [↓reduceIte] at hs9
              cases Result.ok_injective hs9; cases Result.ok_injective hs8; cases Result.ok_injective hs7
              obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; trivial
    · refine TwinPhys.bind (Q := fun _ => True)
        (TwinPhys.ofBody fun q _ rest indRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ indRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
        fun r0 _ => ?_
      refine TwinPhys.bind (Q := fun _ => True) ?_ fun r1 _ => ?_
      · rcases r0 with _ | _
        · exact TwinPhys.lift fun _ _ => trivial
        · exact TwinPhys.bind (Q := fun _ => True)
            (TwinPhys.ofBody fun q _ rest clRun leg => by
              obtain ⟨_, cut⟩ := body_prefix _ _ clRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
            fun _ _ => TwinPhys.lift fun _ _ => trivial
      · refine TwinPhys.lift fun z hz => ?_
        rcases r1 with _ | _
        · cases Result.ok_injective hz; rfl
        · obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; trivial
  · rcases s6 with _ | ⟨c3, _⟩ | ⟨_, c3⟩
    · refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; rfl
    · refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨hEq, legTail⟩ := hspec leg
      exact ⟨hEq.trans hs6, legTail⟩
    · refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact hs6

private theorem check_ctor_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize))) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hh : EnvHandlesIn ck.en.t rows) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hc : c.d.ty.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctor ck c inds params levels result names fields).eval
      (Twin.Body.Kernel.inductive.check_ctor ck c inds params levels result names fields).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.check_ctor.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨r1, c1⟩, _, isRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := checker_infer_sort_twin_phys (rows := rows) wf hp.terms mode hints legal isRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective hret; exact ⟨p1, leg1⟩
  | Ok _ =>
    have hle1 := p1.termLen_le hp.terms
    have hh1 : EnvHandlesIn c1.en.t rows :=
      fun n d hd => declHandlesIn_of_prefix (hh n d hd) hp.terms.terms p1.phys.1.terms p1.phys.2.1
    obtain ⟨⟨r2, c2, cl1, cl2, cl3, cl4⟩, _, telRun, run⟩ := body_bind_ok run
    obtain ⟨p2, leg2⟩ := checker_telescope_check_ctor_twin_phys (rows := rows)
      p1.term.wf ⟨p1.phys.1, p1.phys.2.2.2.2 hp.names⟩ hh1 p1.term.mode (p1.hints hints)
      (hc.trans_le hle1) (fun v hv => (hpar v hv).trans_le hle1) (fun _ h => by simp [alloc.vec.Vec.new] at h) leg1 telRun
    have p12 := p1.trans p2
    cases r2 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      cases Result.ok_injective hret; exact ⟨p12, leg2⟩
    | Ok _ =>
      obtain ⟨⟨o, c3⟩, _, appRun, run⟩ := body_bind_ok run
      obtain ⟨_, hsame⟩ := inductive_ind_app_flat_src c2.en.budget.cancel p12.term.wf leg2 appRun
      obtain ⟨_, cutA⟩ := body_prefix _ _ appRun
      have leg3 := allReplies_suffix (cutA ▸ leg2)
      subst hsame
      cases o with
      | none =>
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨_, _, ixRun, run⟩ := body_bind_ok run
        obtain ⟨_, cutX⟩ := body_prefix _ _ ixRun
        have leg4 := allReplies_suffix (cutX ▸ leg3)
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        iterate 5 obtain ⟨_, _, hret⟩ := bind_eq_ok hret
        cases Result.ok_injective hret; exact ⟨p12, leg4⟩
      | some _ =>
        obtain ⟨_, _, run⟩ := body_bind_lift_ok run
        obtain ⟨w, _, lpRun, run⟩ := body_bind_ok run
        obtain ⟨hckEq, leg4⟩ := check_ctor_loop_checker_eq leg3 lpRun
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        rcases w with ⟨_, c4⟩ | ⟨_, c4⟩
        · cases Result.ok_injective hret; rw [show ck' = c3 from hckEq]; exact ⟨p12, leg4⟩
        · cases Result.ok_injective hret; rw [show ck' = c3 from hckEq]; exact ⟨p12, leg4⟩

private theorem check_ctors_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en)
    (hh : EnvHandlesIn ck.en.t rows) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hctors : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields).eval
      (Twin.Body.Kernel.inductive.check_ctors ck ctors inds params levels result names fields).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.check_ctors.eq_body] at run
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit0
  cases Result.ok_injective hit0
  rw [Twin.Body.Kernel.inductive.check_ctors_loop.eq_body] at run
  let spec (_ : Unit)
      (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ctor ×
        check.Checker × U32 × inductive.Fields × Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (start : Cursor pureSignature)
      (out : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
        (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.2.2.2.2.1.en → EnginePhysOK rows p.2.2.2.2.2.1.en →
      EnvHandlesIn p.2.2.2.2.2.1.en.t rows → HasRecMode false p.2.2.2.2.2.1.en →
      HintBasesUnpacked p.2.2.2.2.2.1.en.t.scope.hints →
      (∀ c ∈ sliceRest p.2.2.2.2.1, c.d.ty.val < termLen p.2.2.2.2.2.1.en.t.scope) →
      (∀ v ∈ p.2.1.val, v.val < termLen p.2.2.2.2.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.2.2.2.2.1.en o.2.en) start out finish
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, names, ⟨ctors, 0⟩, ck, result, fields, false, alloc.vec.Vec.new _)
    q (r, ck') rest run wf hp hh mode hints (by simpa [sliceRest] using hctors) hpar legal
  intro _ ⟨indsA, paramsA, levelsA, namesA, it, c, resultA, fieldsA, reflexiveA, shapesA⟩ calls hcalls
    start value finish lrun wfC hpC hhC modeC hintsC hctC hparC
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c.en o.2.en) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hx => ?_
  obtain ⟨head, tail⟩ := slice_next_rest hx
  rcases x with ⟨_ | ctor, it1⟩
  · refine TwinPhys.lift fun z hz => ?_
    cases Result.ok_injective hz; exact .refl wfC hpC.terms modeC
  · have hmem : ctor ∈ sliceRest it := List.mem_of_mem_head? head.symm
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c.en r.2.en)
      (TwinPhys.ofBody fun q r rest ccRun leg =>
        check_ctor_twin_phys (rows := rows) wfC hpC hhC modeC hintsC (hctC ctor hmem) hparC leg ccRun)
      fun ⟨r1, c1⟩ p1 => ?_
    rcases r1 with _ | _
    · refine TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ => ?_
      have hle := p1.termLen_le hpC.terms
      have hh1 : EnvHandlesIn c1.en.t rows :=
        fun n d hd => declHandlesIn_of_prefix (hhC n d hd) hpC.terms.terms p1.phys.1.terms p1.phys.2.1
      refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨pTail, legTail⟩ := hspec p1.term.wf ⟨p1.phys.1, p1.phys.2.2.2.2 hpC.names⟩ hh1
        p1.term.mode (p1.hints hintsC)
        (fun x hx => (hctC x (sliceRest_tail_mem tail hx)).trans_le hle)
        (fun v hv => (hparC v hv).trans_le hle) leg
      exact ⟨p1.trans pTail, legTail⟩
    · refine TwinPhys.bind (Q := fun _ => True)
        (TwinPhys.ofBody fun q _ rest oRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ oRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩)
        fun _ _ => TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact p1

/-! ### Stage 3 (`eliminates_only_into_prop`) -/

private theorem checker_telescope_ctor_fields_params_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.ctor_fields.closure}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ cl.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ ps ty, r = .Ok (ps, ty) → ty.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.telescope.i510824874.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i1542448158.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.ctor_fields.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → p.2.2.2.val < termLen p.1.en.t.scope →
      (∀ v ∈ p.2.1.val, v.val < termLen p.1.en.t.scope) →
      (∀ v ∈ p.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en ∧
        ∀ ps ty, o.1 = .Ok (ps, ty) → ty.val < termLen o.2.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e)
    q (r, ck') rest run wf hp mode hints he hpar (fun _ h => nomatch h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls hcalls start value finish lrun
    wf0 hp0 mode0 hints0 hbody0 hpar0 hvals0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ ps ty, o.1 = .Ok (ps, ty) → ty.val < termLen o.2.en.t.scope) _) calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun sc hsc => ?_
  have hscEq : sc = c0.en.t.scope := (Result.ok_injective hsc).symm
  subst hscEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c0.en.t.scope body0 = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wf0.storeWF.packed.base wf0.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv
  case' Pi a b =>
    have ⟨_, ha, hb⟩ := view_node_pi_bounds hp0.terms hnv
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 })
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, _, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 ha
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨p1, leg1⟩) fun ⟨_, t1⟩ p1 => ?_
    dsimp only at p1
    have hle1 := p1.termLen_le hp0
    have hvals1 : ∀ v ∈ vals0.val, v.val < termLen t1.scope := fun v hv => (hvals0 v hv).trans_le hle1
    refine TwinPhys.lift_bind fun cbOut hcb => ?_
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨x, hx, hcb⟩ := bind_eq_ok hcb
    obtain ⟨r1x, c1x, nxt1x⟩ := x
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective hcb)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    unfold inductive.ctor_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hx
    obtain ⟨o, ho, hx⟩ := bind_eq_ok hx
    obtain ⟨o1, ho1, hx⟩ := bind_eq_ok hx
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
    cases o with
    | none =>
      unfold core.option.OptionShared0T.copied at ho1; cases Result.ok_injective ho1
      refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧ r.1.val < termLen r.2.scope)
        (TwinPhys.ofBody fun q r rest s2Run leg => by
          obtain ⟨p2, hty, leg2⟩ := terms_subst_many_twin_phys (rows := rows)
            p1.term.wf p1.phys.1 p1.term.mode (hbody0.trans_le hle1)
            (by simpa [alloc.vec.Vec.deref] using hvals1) leg s2Run
          exact ⟨⟨p1.trans p2, hty⟩, leg2⟩) fun ⟨restE, t2⟩ ⟨p12, hty⟩ => ?_
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz
      exact ⟨p12, fun _ _ h => by cases h; exact hty⟩
    | some pv =>
      unfold core.option.OptionShared0T.copied at ho1; cases Result.ok_injective ho1
      have hpv : pv.val < termLen t1.scope := by
        unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice core.slice.index.Usize.get at ho
        dsimp only at ho
        exact (hpar0 pv (List.mem_of_getElem? (Result.ok_injective ho))).trans_le hle1
      refine TwinPhys.lift_bind fun vals1 hpush => ?_
      have hvals2 : ∀ z ∈ vals1.val, z.val < termLen t1.scope := fun z hz => by
        rcases vec_push_mem hpush z hz with hz' | rfl
        · exact hvals1 z hz'
        · exact hpv
      refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨⟨pTail, hty⟩, legTail⟩ := hspec p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints0)
        (hb.trans_le hle1) (fun z hz => (hpar0 z hz).trans_le hle1) hvals2 leg
      exact ⟨⟨p1.trans pTail, hty⟩, legTail⟩
  all_goals
    dsimp only
    clear * - spec own rows c0 vals0 body0 wf0 hp0 mode0 hints0 hbody0 hvals0
  run_tac shareNonPiGoal
  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧ r.1.val < termLen r.2.scope)
    (TwinPhys.ofBody fun q r rest sRun leg => by
      obtain ⟨p1, hty, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 hbody0
        (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
      exact ⟨⟨p1, hty⟩, leg1⟩) fun ⟨_, _⟩ ⟨p1, hty⟩ => ?_
  refine TwinPhys.lift fun z hz => ?_
  cases Result.ok_injective hz
  exact ⟨p1, fun _ _ h => by cases h; exact hty⟩

private theorem checker_telescope_ctor_fields_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.ctor_fields.closure_1}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ fs ret, r = .Ok (fs, ret) →
        (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧ ret.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.telescope.i317632985.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i966891757.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.ctor_fields.closure_1 × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → p.2.2.2.val < termLen p.1.en.t.scope →
      (∀ v ∈ p.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en ∧
        ∀ fs ret, o.1 = .Ok (fs, ret) →
          (∀ f ∈ fs.val, f.val < termLen o.2.en.t.scope) ∧ ret.val < termLen o.2.en.t.scope)
        start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e)
    q (r, ck') rest run wf hp mode hints he (fun _ h => nomatch h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hbody0 hvals0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ fs ret, o.1 = .Ok (fs, ret) →
      (∀ f ∈ fs.val, f.val < termLen o.2.en.t.scope) ∧ ret.val < termLen o.2.en.t.scope) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun sc hsc => ?_
  have hscEq : sc = c0.en.t.scope := (Result.ok_injective hsc).symm
  subst hscEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c0.en.t.scope body0 = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wf0.storeWF.packed.base wf0.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv
  case' Pi a b =>
    have ⟨_, ha, hb⟩ := view_node_pi_bounds hp0.terms hnv
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧ r.1.val < termLen r.2.scope)
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, hdom, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 ha
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨⟨p1, hdom⟩, leg1⟩) fun ⟨dom, t1⟩ ⟨p1, hdom⟩ => ?_
    dsimp only at p1 hdom
    refine TwinPhys.bind (Q := fun cbOut => CheckerTwinPhysPost rows c0.en cbOut.1.2.en ∧
        ∀ v, cbOut.1.1 = .Ok (some v) → v.val < termLen cbOut.1.2.en.t.scope)
      (TwinPhys.bind (Q := fun cbOut => CheckerTwinPhysPost rows c0.en cbOut.2.1.en ∧
          ∀ v, cbOut.1 = .Ok (some v) → v.val < termLen cbOut.2.1.en.t.scope)
        (TwinPhys.ofBody fun q cbOut rest cbRun leg => by
          rw [Twin.Body.Kernel.inductive.ctor_fields.closure_1.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at cbRun
          obtain ⟨⟨a1, ck1⟩, _, uRun, cbRun⟩ := body_bind_ok cbRun
          obtain ⟨p2, _, leg2⟩ := inductive_unannotated_twin_phys (rows := rows)
            (ck := { c0 with en := { c0.en with t := t1 } }) p1.term.wf p1.phys.1 p1.term.mode hdom leg uRun
          obtain ⟨⟨r1, ck2⟩, _, clRun, cbRun⟩ := body_bind_ok cbRun
          obtain ⟨p3, hok, leg3⟩ := checker_checked_local_twin_phys (rows := rows)
            p2.term.wf p2.phys.1 p2.term.mode (p2.hints (p1.hints hints0)) leg2 clRun
          obtain ⟨hret, rfl⟩ := body_lift_ok cbRun
          cases r1 with
          | Ok val =>
            cases Result.ok_injective hret
            exact ⟨⟨(p1.trans p2).trans p3, fun v hv => by cases hv; exact hok val rfl⟩, leg3⟩
          | Err _ =>
            cases Result.ok_injective hret
            exact ⟨⟨(p1.trans p2).trans p3, fun _ h => (by cases h)⟩, leg3⟩)
        fun ⟨_, _, _⟩ hcb => TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hcb)
      fun ⟨⟨r1, c1⟩, nxt1⟩ ⟨p12, hok1⟩ => ?_
    have hle12 := p12.termLen_le hp0
    have hvals2 : ∀ v ∈ vals0.val, v.val < termLen c1.en.t.scope := fun v hv => (hvals0 v hv).trans_le hle12
    cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact ⟨p12, fun _ _ h => (by cases h)⟩
    | Ok opt =>
      cases opt with
      | none =>
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c1.en with t := r.2 } ∧
            r.1.val < termLen r.2.scope)
          (TwinPhys.ofBody fun q r rest s2Run leg => by
            obtain ⟨p3, hret, leg3⟩ := terms_subst_many_twin_phys (rows := rows)
              p12.term.wf p12.phys.1 p12.term.mode (hbody0.trans_le hle12)
              (by simpa [alloc.vec.Vec.deref] using hvals2) leg s2Run
            exact ⟨⟨p12.trans p3, hret⟩, leg3⟩) fun ⟨_, _⟩ ⟨p123, hret⟩ => ?_
        refine TwinPhys.lift fun z hz => ?_
        cases Result.ok_injective hz
        have hle3 := p123.termLen_le hp0
        exact ⟨p123, fun _ _ h => by cases h; exact ⟨fun v hv => (hvals0 v hv).trans_le hle3, hret⟩⟩
      | some v =>
        refine TwinPhys.lift_bind fun vals1 hpush => ?_
        have hvals3 : ∀ z ∈ vals1.val, z.val < termLen c1.en.t.scope := fun z hz => by
          rcases vec_push_mem hpush z hz with hz' | rfl
          · exact hvals2 z hz'
          · exact hok1 z rfl
        refine TwinPhys.call fun q w mid hspec leg => ?_
        obtain ⟨⟨pTail, hret⟩, legTail⟩ := hspec p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints0)
          (hb.trans_le hle12) hvals3 leg
        exact ⟨⟨p12.trans pTail, hret⟩, legTail⟩
  all_goals
    dsimp only
    clear * - spec own rows c0 vals0 body0 wf0 hp0 mode0 hints0 hbody0 hvals0
  run_tac shareNonPiGoal
  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
      r.1.val < termLen r.2.scope)
    (TwinPhys.ofBody fun q r rest sRun leg => by
      obtain ⟨p1, hret, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 hbody0
        (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
      exact ⟨⟨p1, hret⟩, leg1⟩) fun ⟨_, _⟩ ⟨p1, hret⟩ => ?_
  refine TwinPhys.lift fun z hz => ?_
  cases Result.ok_injective hz
  have hle1 := p1.termLen_le hp0
  exact ⟨p1, fun _ _ h => by cases h; exact ⟨fun v hv => (hvals0 v hv).trans_le hle1, hret⟩⟩

private theorem ctor_fields_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {c : inductive.Ctor} {params : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hc : c.d.ty.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.ctor_fields ck c params).eval
      (Twin.Body.Kernel.inductive.ctor_fields ck c params).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ fs ret, r = .Ok (fs, ret) →
        (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧ ret.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.ctor_fields.eq_body] at run
  obtain ⟨⟨r1, c1⟩, _, t1Run, run⟩ := body_bind_ok run
  obtain ⟨p1, hty1, leg1⟩ := checker_telescope_ctor_fields_params_twin_phys (rows := rows)
    wf hp mode hints hc hpar legal t1Run
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective hret; exact ⟨p1, fun _ _ h => (by cases h), leg1⟩
  | Ok p =>
    rcases p with ⟨ps, ty⟩
    by_cases hlt : alloc.vec.Vec.len ps < Slice.len params
    · replace run := (body_dite_pos hlt).symm.trans run
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      cases Result.ok_injective hret; exact ⟨p1, fun _ _ h => (by cases h), leg1⟩
    · replace run := (body_dite_neg hlt).symm.trans run
      obtain ⟨p2, hok2, leg2⟩ := checker_telescope_ctor_fields_twin_phys (rows := rows)
        p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) (hty1 ps ty rfl) leg1 run
      exact ⟨p1.trans p2, hok2, leg2⟩

private def unfixedOutChecker :
    Sum (check.Checker × Bool) (core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker) →
    check.Checker
  | .inl (c, _) => c
  | .inr (_, c) => c

private theorem has_unfixed_data_field_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {c : inductive.Ctor} {params : Slice U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hc : c.d.ty.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.has_unfixed_data_field ck c params).eval
      (Twin.Body.Kernel.inductive.has_unfixed_data_field ck c params).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.has_unfixed_data_field.eq_body] at run
  obtain ⟨⟨r1, c1⟩, _, cfRun, run⟩ := body_bind_ok run
  obtain ⟨p1, _, leg1⟩ := ctor_fields_twin_phys (rows := rows) wf hp mode hints hc hpar legal cfRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective hret; exact ⟨p1, leg1⟩
  | Ok p =>
    rcases p with ⟨fields, ret⟩
    obtain ⟨⟨_, ra⟩, _, spRun, run⟩ := body_bind_ok run
    obtain ⟨_, cutS⟩ := body_prefix _ _ spRun
    have leg2 := allReplies_suffix (cutS ▸ leg1)
    obtain ⟨it0, _, run⟩ := body_bind_lift_ok run
    obtain ⟨s, midS, lpRun, run⟩ := body_bind_ok run
    have hlp : CheckerTwinPhysPost rows c1.en (unfixedOutChecker s).en ∧ AllReplies (LegalReply pureClosures own) midS := by
      rw [Twin.Body.Kernel.inductive.has_unfixed_data_field_loop.eq_body] at lpRun
      let spec (_ : Unit) (p : alloc.vec.into_iter.IntoIter U32 × check.Checker × small_args.Arguments × Bool)
          (start : Cursor pureSignature)
          (out : Sum (check.Checker × Bool) (core.result.Result Bool (error_ast.Error error.Diagnostic) × check.Checker))
          (finish : Cursor pureSignature) : Prop :=
        EvalTransferWF p.2.1.en → EngineTermsPhysOK p.2.1.en → HasRecMode false p.2.1.en →
          HintBasesUnpacked p.2.1.en.t.scope.hints →
          TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.1.en (unfixedOutChecker o).en) start out finish
      refine Body.mutual_spec (spec := spec) _ ?_ () (it0, c1, ra, false) _ s _ lpRun
        p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg2
      intro _ ⟨it, c0, ra0, found0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0
      refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en (unfixedOutChecker o).en) _)
        calls hcalls start value finish lrun
      refine TwinPhys.lift_bind fun x _ => ?_
      rcases x with ⟨_ | f, it1⟩
      · refine TwinPhys.lift fun z hz => ?_
        cases Result.ok_injective hz; exact .refl wf0 hp0 mode0
      · refine TwinPhys.bind (Q := fun _ => True)
          (TwinPhys.ofBody fun q _ rest aRun leg => by
            obtain ⟨_, cut⟩ := body_prefix _ _ aRun; exact ⟨trivial, allReplies_suffix (cut ▸ leg)⟩) fun _ _ => ?_
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en)
          (TwinPhys.ofBody fun q r rest pRun leg =>
            checker_is_prop_twin_phys (rows := rows) wf0 hp0 mode0 hints0 leg pRun)
          fun ⟨r2, c2⟩ p2 => ?_
        cases r2 with
        | Err _ =>
          refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz; exact p2
        | Ok val =>
          refine TwinPhys.ite (fun _ => TwinPhys.call fun q w mid hspec leg => by
              obtain ⟨pTail, legTail⟩ := hspec p2.term.wf p2.phys.1 p2.term.mode (p2.hints hints0) leg
              exact ⟨p2.trans pTail, legTail⟩)
            (fun _ => TwinPhys.lift_bind fun _ _ => TwinPhys.lift_bind fun _ _ =>
              TwinPhys.ite
                (fun _ => TwinPhys.call fun q w mid hspec leg => by
                  obtain ⟨pTail, legTail⟩ := hspec p2.term.wf p2.phys.1 p2.term.mode (p2.hints hints0) leg
                  exact ⟨p2.trans pTail, legTail⟩)
                (fun _ => TwinPhys.call fun q w mid hspec leg => by
                  obtain ⟨pTail, legTail⟩ := hspec p2.term.wf p2.phys.1 p2.term.mode (p2.hints hints0) leg
                  exact ⟨p2.trans pTail, legTail⟩))
    obtain ⟨p2, leg3⟩ := hlp
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    rcases s with ⟨_, _⟩ | ⟨_, _⟩
    · cases Result.ok_injective hret; exact ⟨p1.trans p2, leg3⟩
    · cases Result.ok_injective hret; exact ⟨p1.trans p2, leg3⟩

private theorem eliminates_only_into_prop_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {result : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hctors : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result).eval
      (Twin.Body.Kernel.inductive.eliminates_only_into_prop ck inds ctors params result).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.eliminates_only_into_prop.eq_body] at run
  obtain ⟨b, _, posRun, run⟩ := body_bind_ok run
  obtain ⟨_, cutP⟩ := body_prefix _ _ posRun
  have leg1 := allReplies_suffix (cutP ▸ legal)
  by_cases h1 : (! b) = true
  · replace run := (body_dite_pos h1).symm.trans run
    by_cases h2 : Slice.len inds = 1#usize
    · replace run := (body_dite_pos h2).symm.trans run
      by_cases h3 : Slice.len ctors = 1#usize
      · replace run := (body_dite_pos h3).symm.trans run
        obtain ⟨c, hcRead, run⟩ := body_bind_lift_ok run
        have hcIn : c.d.ty.val < termLen ck.en.t.scope :=
          hctors c (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hcRead))
        exact has_unfixed_data_field_twin_phys (rows := rows) wf hp mode hints hcIn hpar leg1 run
      · replace run := (body_dite_neg h3).symm.trans run
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        cases Result.ok_injective hret; exact ⟨.refl wf hp mode, leg1⟩
    · replace run := (body_dite_neg h2).symm.trans run
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      cases Result.ok_injective hret; exact ⟨.refl wf hp mode, leg1⟩
  · replace run := (body_dite_neg h1).symm.trans run
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective hret; exact ⟨.refl wf hp mode, leg1⟩

/-! ### Stage 4: `recursor_declarations` -/

private theorem terms_param_levels_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {en : nbe.Engine} {ps : Slice U32} {ls : alloc.vec.Vec U32} {t' : term.Terms}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF en) (hp : EngineTermsPhysOK en) (mode : HasRecMode false en)
    (hn : TermNamesIn en.t en.env.names)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen en.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.term.Terms.param_levels en.t ps).eval
      (Twin.Body.Kernel.term.Terms.param_levels en.t ps).entry q = .ok ((ls, t'), rest)) :
    CheckerTwinPhysPost rows en { en with t := t' } ∧
      (∀ l ∈ ls.val, l.val < arenaLen t'.u.levels) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have hsrc := term.Terms.param_levels_src wf.termLevelsWF wf.termLevelMapFlat legal run
  obtain ⟨ht', hn', hpre, hls⟩ := terms_param_levels_frame hp.terms hn hps hsrc
  have hback := termsParamLevelsFrame checkerBackingFrame hsrc
  have hflat := termsParamLevelsPackedBacking hsrc
  have hutf8 := termsParamLevelsFrame checkerUtf8Frame hsrc
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  exact ⟨checker_withTerms_phys wf hp mode ht' hpre hback hflat hutf8 (fun _ => hn'),
    hls, allReplies_suffix (cut ▸ legal)⟩

private theorem ind_app_twin_phys {own : Option InputId}
    {ck ck' : check.Checker} {e : U32} {inds : Slice inductive.Ind} {params levels : Slice U32}
    {o : Option (Usize × alloc.vec.Vec U32)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en)
    (he : e.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.ind_app ck e inds params levels).eval
      (Twin.Body.Kernel.inductive.ind_app ck e inds params levels).entry q = .ok ((o, ck'), rest)) :
    ck' = ck ∧
      (∀ i idxs, o = some (i, idxs) →
        i.val < inds.val.length ∧ ∀ x ∈ idxs.val, x.val < termLen ck.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  obtain ⟨hsrc, hck⟩ := inductive_ind_app_flat_src ck.en.budget.cancel wf legal run
  obtain ⟨_, cut⟩ := body_prefix _ _ run
  refine ⟨hck, ?_, allReplies_suffix (cut ▸ legal)⟩
  intro i idxs ho
  subst ho
  have hckSelf : withTokenChecker ck.en.budget.cancel ck = ck := by
    cases ck with | mk en g => cases en with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ _ _ =>
      cases b; rfl
  rw [hck, hckSelf] at hsrc
  obtain ⟨raw, hraw⟩ := hp.terms.store.terms.decodes e he
  obtain ⟨_, ind, hind, _, _, _, hidxs, _⟩ := Layered.Check.ind_app_some hp.terms.store.terms.store hraw hsrc
  refine ⟨(List.getElem?_eq_some_iff.mp hind).1, ?_⟩
  intro x hx
  have hden : ∀ {xs : List U32} {rs : List RawTerm},
      List.Forall₂ (RawTermDenotes (termCell ck.en.t.scope)) xs rs →
      ∀ y ∈ xs, y.val < termLen ck.en.t.scope := by
    intro xs rs hfor
    induction hfor with
    | nil => intro _ h; cases h
    | cons hhd _ ih =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · obtain ⟨_, hc⟩ := rawTermDenotes_cell hhd
        exact termCell_some_lt hp.terms.store.terms.store.packed hc
      · exact ih y hy'
  exact hden hidxs x hx

private theorem instantiate_pis_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty : U32} {values : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hty : ty.val < termLen ck.en.t.scope)
    (hvals : ∀ v ∈ values.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.instantiate_pis ck ty values).eval
      (Twin.Body.Kernel.inductive.instantiate_pis ck ty values).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ val, r = .Ok val → val.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.instantiate_pis.eq_body] at run
  obtain ⟨iter0, hiter0, run⟩ := body_bind_lift_ok run
  have hrest0 : ∀ v ∈ sliceRest iter0, v.val < termLen ck.en.t.scope := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter0
    cases Result.ok_injective hiter0
    simpa [sliceRest] using hvals
  rw [Twin.Body.Kernel.inductive.instantiate_pis_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter U32 × check.Checker × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.1.en → EngineTermsPhysOK p.2.1.en → HasRecMode false p.2.1.en →
      HintBasesUnpacked p.2.1.en.t.scope.hints → p.2.2.val < termLen p.2.1.en.t.scope →
      (∀ v ∈ sliceRest p.1, v.val < termLen p.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.1.en o.2.en ∧
        ∀ val, o.1 = .Ok val → val.val < termLen o.2.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (iter0, ck, ty) q (r, ck') rest run
    wf hp mode hints hty hrest0 legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨it, c0, ty0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hty0 hrem0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ val, o.1 = .Ok val → val.val < termLen o.2.en.t.scope) _) calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hx => ?_
  rcases x with ⟨o, it1⟩
  obtain ⟨ho, hrest1⟩ := slice_next_rest hx
  cases o with
  | none =>
    refine TwinPhys.lift fun z hz => ?_
    cases Result.ok_injective hz
    exact ⟨.refl wf0 hp0 mode0, fun _ h => by cases h; exact hty0⟩
  | some val =>
    have hval : val.val < termLen c0.en.t.scope := by
      cases hr : sliceRest it with
      | nil => rw [hr] at ho; simp at ho
      | cons y ys =>
        rw [hr] at ho; simp at ho; subst ho
        exact hrem0 val (by rw [hr]; exact List.mem_cons_self ..)
    have hrem1 : ∀ v ∈ sliceRest it1, v.val < termLen c0.en.t.scope :=
      fun v hv => hrem0 v (sliceRest_tail_mem hrest1 hv)
    refine TwinPhys.bind (Q := fun r1 => CheckerTwinPhysPost rows c0.en r1.2.en ∧
        ∀ bd a b, r1.1 = .Ok (bd, a, b) → a.val < termLen r1.2.en.t.scope ∧ b.val < termLen r1.2.en.t.scope)
      (TwinPhys.ofBody fun q r1 rest piRun leg => by
        obtain ⟨p1, hpi, leg1⟩ := checker_pi_twin_phys (rows := rows) wf0 hp0 mode0 hints0 leg piRun
        exact ⟨⟨p1, fun bd a b h => ⟨(hpi bd a b h).2.1, (hpi bd a b h).2.2⟩⟩, leg1⟩) fun ⟨r1, c1⟩ ⟨p1, hpi⟩ => ?_
    have hle1 := p1.termLen_le hp0
    cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz
      exact ⟨p1, fun _ h => (by cases h)⟩
    | Ok p =>
      rcases p with ⟨bd, a, b⟩
      obtain ⟨_, hb⟩ := hpi bd a b rfl
      refine TwinPhys.bind (Q := fun r2 => CheckerTwinPhysPost rows c0.en { c1.en with t := r2.2 } ∧
          r2.1.val < termLen r2.2.scope)
        (TwinPhys.ofBody fun q r2 rest sRun leg => by
          obtain ⟨p2, hty2, leg2⟩ := terms_subst_twin_phys (rows := rows)
            p1.term.wf p1.phys.1 p1.term.mode hb (hval.trans_le hle1) leg sRun
          exact ⟨⟨p1.trans p2, hty2⟩, leg2⟩) fun ⟨ty2, t2⟩ ⟨p12, hty2⟩ => ?_
      have hle2 := p12.termLen_le hp0
      refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨⟨pTail, hok⟩, legTail⟩ := hspec p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints0)
        hty2 (fun v hv => (hrem1 v hv).trans_le hle2) leg
      exact ⟨⟨p12.trans pTail, hok⟩, legTail⟩

private theorem binder_locals_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty : U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.binder_locals ck ty n).eval
      (Twin.Body.Kernel.inductive.binder_locals ck ty n).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ vs, r = .Ok vs → ∀ v ∈ vs.val, v.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.binder_locals.eq_body] at run
  rw [Twin.Body.Kernel.inductive.binder_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × check.Checker × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.1.en → EngineTermsPhysOK p.2.1.en → HasRecMode false p.2.1.en →
      HintBasesUnpacked p.2.1.en.t.scope.hints →
      (∀ v ∈ p.2.2.2.val, v.val < termLen p.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.1.en o.2.en ∧
        ∀ vs, o.1 = .Ok vs → ∀ v ∈ vs.val, v.val < termLen o.2.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ ()
    ({ start := 0#usize, «end» := n }, ck, ty, alloc.vec.Vec.with_capacity U32 n)
    q (r, ck') rest run wf hp mode hints (fun _ h => by simp [alloc.vec.Vec.with_capacity] at h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨it, c0, ty0, ls0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hls0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ vs, o.1 = .Ok vs → ∀ v ∈ vs.val, v.val < termLen o.2.en.t.scope) _) calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x _ => ?_
  rcases x with ⟨o, it1⟩
  cases o with
  | none =>
    refine TwinPhys.lift fun z hz => ?_
    cases Result.ok_injective hz
    exact ⟨.refl wf0 hp0 mode0, fun _ h => by cases h; exact hls0⟩
  | some _ =>
    refine TwinPhys.bind (Q := fun r1 => CheckerTwinPhysPost rows c0.en r1.2.en ∧
        ∀ bd a b, r1.1 = .Ok (bd, a, b) → a.val < termLen r1.2.en.t.scope ∧ b.val < termLen r1.2.en.t.scope)
      (TwinPhys.ofBody fun q r1 rest piRun leg => by
        obtain ⟨p1, hpi, leg1⟩ := checker_pi_twin_phys (rows := rows) wf0 hp0 mode0 hints0 leg piRun
        exact ⟨⟨p1, fun bd a b h => ⟨(hpi bd a b h).2.1, (hpi bd a b h).2.2⟩⟩, leg1⟩) fun ⟨r1, c1⟩ ⟨p1, hpi⟩ => ?_
    cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz
      exact ⟨p1, fun _ h => (by cases h)⟩
    | Ok p =>
      rcases p with ⟨bd, a, b⟩
      obtain ⟨ha, hb⟩ := hpi bd a b rfl
      refine TwinPhys.bind (Q := fun r2 => CheckerTwinPhysPost rows c1.en r2.2.en ∧
          r2.1.val < termLen r2.2.en.t.scope)
        (TwinPhys.ofBody fun q r2 rest uRun leg => by
          obtain ⟨p2, ha2, leg2⟩ := inductive_unannotated_twin_phys (rows := rows)
            p1.term.wf p1.phys.1 p1.term.mode ha leg uRun
          exact ⟨⟨p2, ha2⟩, leg2⟩) fun ⟨a1, c2⟩ ⟨p2, _⟩ => ?_
      have p12 := p1.trans p2
      refine TwinPhys.bind (Q := fun r3 => CheckerTwinPhysPost rows c2.en r3.2.en ∧
          ∀ v, r3.1 = .Ok v → v.val < termLen r3.2.en.t.scope)
        (TwinPhys.ofBody fun q r3 rest clRun leg => by
          obtain ⟨p3, hok, leg3⟩ := checker_checked_local_twin_phys (rows := rows)
            p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints0) leg clRun
          exact ⟨⟨p3, hok⟩, leg3⟩) fun ⟨r3, c3⟩ ⟨p3, hok3⟩ => ?_
      have p13 := p12.trans p3
      cases r3 with
      | Err _ =>
        refine TwinPhys.lift fun z hz => ?_
        cases Result.ok_injective hz
        exact ⟨p13, fun _ h => (by cases h)⟩
      | Ok v =>
        have hv := hok3 v rfl
        have hb3 : b.val < termLen c3.en.t.scope := hb.trans_le ((p2.trans p3).termLen_le p1.phys.1)
        refine TwinPhys.lift_bind fun ls1 hpush => ?_
        have hls1 : ∀ z ∈ ls1.val, z.val < termLen c3.en.t.scope := fun z hz => by
          rcases vec_push_mem hpush z hz with hz' | rfl
          · exact (hls0 z hz').trans_le (p13.termLen_le hp0)
          · exact hv
        refine TwinPhys.bind (Q := fun r4 => CheckerTwinPhysPost rows c3.en { c3.en with t := r4.2 })
          (TwinPhys.ofBody fun q r4 rest sRun leg => by
            obtain ⟨p4, _, leg4⟩ := terms_subst_twin_phys (rows := rows)
              p13.term.wf p13.phys.1 p13.term.mode hb3 hv leg sRun
            exact ⟨p4, leg4⟩) fun ⟨ty2, t2⟩ p4 => ?_
        have p14 := p13.trans p4
        have hle34 := p4.termLen_le p13.phys.1
        refine TwinPhys.call fun q w mid hspec leg => ?_
        obtain ⟨⟨pTail, hok⟩, legTail⟩ := hspec p14.term.wf p14.phys.1 p14.term.mode (p14.hints hints0)
          (fun z hz => (hls1 z hz).trans_le hle34) leg
        exact ⟨⟨p14.trans pTail, hok⟩, legTail⟩

private abbrev IndexStepTwin :=
  Sum (core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)

private theorem index_locals_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty : U32}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.index_locals ck ty).eval
      (Twin.Body.Kernel.inductive.index_locals ck ty).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ vs, r = .Ok vs → ∀ v ∈ vs.val, v.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.index_locals.eq_body] at run
  rw [Twin.Body.Kernel.inductive.index_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints →
      (∀ v ∈ p.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en ∧
        ∀ vs, o.1 = .Ok vs → ∀ v ∈ vs.val, v.val < termLen o.2.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ ()
    (ck, ty, alloc.vec.Vec.new U32, ck.en.env, ck.en.context) q (r, ck') rest run
    wf hp mode hints (fun _ h => by simp [alloc.vec.Vec.new] at h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨c0, ty0, is0, ev0, cx0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 his0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ vs, o.1 = .Ok vs → ∀ v ∈ vs.val, v.val < termLen o.2.en.t.scope) _) calls hcalls start value finish lrun
  refine TwinPhys.bind (Q := fun r1 => CheckerTwinPhysPost rows c0.en r1.2.en)
    (TwinPhys.ofBody fun q r1 rest wRun leg =>
      checker_whnf_twin_phys (rows := rows) wf0 hp0 mode0 hints0 leg wRun) fun ⟨r1, c1⟩ p1 => ?_
  let sPost : IndexStepTwin → Prop
    | .inl (ro, co) => CheckerTwinPhysPost rows c0.en co.en ∧
        ∀ vs, ro = .Ok vs → ∀ v ∈ vs.val, v.val < termLen co.en.t.scope
    | .inr (co, _, is1, _, _) => CheckerTwinPhysPost rows c0.en co.en ∧
        ∀ v ∈ is1.val, v.val < termLen co.en.t.scope
  refine TwinPhys.bind (Q := sPost) ?_ fun s hs => ?_
  · cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz
      exact ⟨p1, fun _ h => (by cases h)⟩
    | Ok val =>
      refine TwinPhys.lift_bind fun sc hsc => ?_
      have hscEq : sc = c1.en.t.scope := (Result.ok_injective hsc).symm
      subst hscEq
      refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c1.en.t.scope val = .ok nv)
        (TwinPhys.ofBody fun q nv rest vnRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
          exact ⟨scope_backend.Storage.view_node_flat_src p1.term.wf.storeWF.packed.base
            p1.term.wf.storeWF.extra.base leg vnRun, allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
      cases nv
      case' Pi a b =>
        have ⟨_, ha, hb⟩ := view_node_pi_bounds p1.phys.1.terms hnv
        refine TwinPhys.bind (Q := fun r2 => CheckerTwinPhysPost rows c1.en r2.2.en ∧
            r2.1.val < termLen r2.2.en.t.scope)
          (TwinPhys.ofBody fun q r2 rest uRun leg => by
            obtain ⟨p2, ha2, leg2⟩ := inductive_unannotated_twin_phys (rows := rows)
              p1.term.wf p1.phys.1 p1.term.mode ha leg uRun
            exact ⟨⟨p2, ha2⟩, leg2⟩) fun ⟨a1, c2⟩ ⟨p2, _⟩ => ?_
        have p12 := p1.trans p2
        refine TwinPhys.bind (Q := fun r3 => CheckerTwinPhysPost rows c2.en r3.2.en ∧
            ∀ v, r3.1 = .Ok v → v.val < termLen r3.2.en.t.scope)
          (TwinPhys.ofBody fun q r3 rest clRun leg => by
            obtain ⟨p3, hok, leg3⟩ := checker_checked_local_twin_phys (rows := rows)
              p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints0) leg clRun
            exact ⟨⟨p3, hok⟩, leg3⟩) fun ⟨r3, c3⟩ ⟨p3, hok3⟩ => ?_
        have p13 := p12.trans p3
        cases r3 with
        | Err _ =>
          refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz
          exact ⟨p13, fun _ h => (by cases h)⟩
        | Ok v =>
          have hv := hok3 v rfl
          have hb3 : b.val < termLen c3.en.t.scope := hb.trans_le ((p2.trans p3).termLen_le p1.phys.1)
          refine TwinPhys.lift_bind fun is1 hpush => ?_
          have his1 : ∀ z ∈ is1.val, z.val < termLen c3.en.t.scope := fun z hz => by
            rcases vec_push_mem hpush z hz with hz' | rfl
            · exact (his0 z hz').trans_le (p13.termLen_le hp0)
            · exact hv
          refine TwinPhys.bind (Q := fun r4 => CheckerTwinPhysPost rows c3.en { c3.en with t := r4.2 })
            (TwinPhys.ofBody fun q r4 rest sRun leg => by
              obtain ⟨p4, _, leg4⟩ := terms_subst_twin_phys (rows := rows)
                p13.term.wf p13.phys.1 p13.term.mode hb3 hv leg sRun
              exact ⟨p4, leg4⟩) fun ⟨ty2, t2⟩ p4 => ?_
          have p14 := p13.trans p4
          have hle34 := p4.termLen_le p13.phys.1
          refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz
          exact ⟨p14, fun z hz => (his1 z hz).trans_le hle34⟩
      all_goals
        dsimp only
        clear * - spec own rows c0 c1 is0 hp0 p1 his0 sPost
      run_tac shareNonPiGoal
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz
      exact ⟨p1, fun _ h => by cases h; exact fun z hz => (his0 z hz).trans_le (p1.termLen_le hp0)⟩
  · cases s with
    | inl p =>
      rcases p with ⟨ro, co⟩
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact hs
    | inr t =>
      rcases t with ⟨co, ty1, is1, ev1, cx1⟩
      obtain ⟨p2, his1⟩ := hs
      refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨⟨pTail, hok⟩, legTail⟩ := hspec p2.term.wf p2.phys.1 p2.term.mode (p2.hints hints0) his1 leg
      exact ⟨⟨p2.trans pTail, hok⟩, legTail⟩

private theorem motive_info_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ind : inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result inductive.Info (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hind : ind.d.ty.val < termLen ck.en.t.scope ∧ ind.d.name.val < arenaLen ck.en.env.names)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.motive_info ck ind params levels elim).eval
      (Twin.Body.Kernel.inductive.motive_info ck ind params levels elim).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ info, r = .Ok info → info.motive.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.motive_info.eq_body] at run
  obtain ⟨⟨r1, c1⟩, _, ipRun, run⟩ := body_bind_ok run
  obtain ⟨p1, hok1, leg1⟩ := instantiate_pis_twin_phys (rows := rows) wf hp mode hints hind.1 hpar legal ipRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective hret; exact ⟨p1, fun _ h => (by cases h), leg1⟩
  | Ok ty1 =>
    obtain ⟨⟨r2, c2⟩, _, ilRun, run⟩ := body_bind_ok run
    obtain ⟨p2, hok2, leg2⟩ := index_locals_twin_phys (rows := rows)
      p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg1 ilRun
    have p12 := p1.trans p2
    cases r2 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      cases Result.ok_injective hret; exact ⟨p12, fun _ h => (by cases h), leg2⟩
    | Ok is1 =>
      have his1 := hok2 is1 rfl
      by_cases hne : alloc.vec.Vec.len is1 != ind.indices
      · replace run := (body_dite_pos hne).symm.trans run
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨_, _, hret⟩ := bind_eq_ok hret
        cases Result.ok_injective hret; exact ⟨p12, fun _ h => (by cases h), leg2⟩
      · replace run := (body_dite_neg hne).symm.trans run
        have hnm2 : ind.d.name.val < arenaLen c2.en.env.names := by rw [p12.phys.2.2.1]; exact hind.2
        obtain ⟨⟨cf, t0⟩, _, cRun, run⟩ := body_bind_ok run
        obtain ⟨p3, hcf, leg3⟩ := terms_constant_twin_phys (rows := rows)
          p12.term.wf p12.phys.1 p12.term.mode hnm2 leg2 cRun
        have p13 := p12.trans p3
        obtain ⟨⟨it0, t1⟩, _, a1Run, run⟩ := body_bind_ok run
        obtain ⟨p4, hit0, leg4⟩ := terms_apps_twin_phys (rows := rows)
          p13.term.wf p13.phys.1 p13.term.mode hcf leg3 a1Run
        have p14 := p13.trans p4
        obtain ⟨⟨it1, t2⟩, _, a2Run, run⟩ := body_bind_ok run
        obtain ⟨p5, _, leg5⟩ := terms_apps_twin_phys (rows := rows)
          p14.term.wf p14.phys.1 p14.term.mode hit0 leg4 a2Run
        have p15 := p14.trans p5
        obtain ⟨⟨r3, c3⟩, _, cl1Run, run⟩ := body_bind_ok run
        obtain ⟨p6, hok3, leg6⟩ := checker_checked_local_twin_phys (rows := rows)
          (ck := { c2 with en := { c2.en with t := t2 } }) p15.term.wf p15.phys.1 p15.term.mode (p15.hints hints) leg5 cl1Run
        have p16 := p15.trans p6
        cases r3 with
        | Err _ =>
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          cases Result.ok_injective hret; exact ⟨p16, fun _ h => (by cases h), leg6⟩
        | Ok major =>
          have hmaj := hok3 major rfl
          obtain ⟨⟨sort, t3⟩, _, ndRun, run⟩ := body_bind_ok run
          obtain ⟨p7, hsort, leg7⟩ := terms_node_twin_phys (rows := rows) (nd := .Sort elim)
            p16.term.wf p16.phys.1 p16.term.mode trivial leg6 ndRun
          have p17 := p16.trans p7
          obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
          have hs1In : ∀ v ∈ s1.val, v.val < termLen t3.scope := by
            unfold lift at hs1
            cases Result.ok_injective hs1
            intro v hv
            have hv' : v = major := by simpa [Array.to_slice] using hv
            subst hv'
            exact hmaj.trans_le (p7.termLen_le p16.phys.1)
          obtain ⟨⟨mt0, c4⟩, _, b1Run, run⟩ := body_bind_ok run
          obtain ⟨p8, hmt0, leg8⟩ := checker_bind_twin_phys (rows := rows)
            (ck := { c3 with en := { c3.en with t := t3 } }) p17.term.wf p17.phys.1 p17.term.mode hs1In hsort leg7 b1Run
          have p18 := p17.trans p8
          have his4 : ∀ v ∈ (alloc.vec.Vec.deref is1).val, v.val < termLen c4.en.t.scope := by
            have hle24 : termLen c2.en.t.scope ≤ termLen c4.en.t.scope :=
              (((((p3.trans p4).trans p5).trans p6).trans p7).trans p8).termLen_le p12.phys.1
            intro v hv; exact (his1 v (by simpa [alloc.vec.Vec.deref] using hv)).trans_le hle24
          obtain ⟨⟨mt1, c5⟩, _, b2Run, run⟩ := body_bind_ok run
          obtain ⟨p9, _, leg9⟩ := checker_bind_twin_phys (rows := rows)
            p18.term.wf p18.phys.1 p18.term.mode his4 hmt0 leg8 b2Run
          have p19 := p18.trans p9
          obtain ⟨⟨r4, c6⟩, _, cl2Run, run⟩ := body_bind_ok run
          obtain ⟨p10, hok4, leg10⟩ := checker_checked_local_twin_phys (rows := rows)
            p19.term.wf p19.phys.1 p19.term.mode (p19.hints hints) leg9 cl2Run
          have p110 := p19.trans p10
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          cases r4 with
          | Err _ => cases Result.ok_injective hret; exact ⟨p110, fun _ h => (by cases h), leg10⟩
          | Ok mot => cases Result.ok_injective hret; exact ⟨p110, fun _ h => by cases h; exact hok4 mot rfl, leg10⟩

private theorem motive_infos_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hinds : ∀ ind ∈ inds.val, ind.d.ty.val < termLen ck.en.t.scope ∧ ind.d.name.val < arenaLen ck.en.env.names)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.motive_infos ck inds params levels elim).eval
      (Twin.Body.Kernel.inductive.motive_infos ck inds params levels elim).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ infos, r = .Ok infos → ∀ info ∈ infos.val, info.motive.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.motive_infos.eq_body] at run
  obtain ⟨iter0, hiter0, run⟩ := body_bind_lift_ok run
  have hrest0 : ∀ ind ∈ sliceRest iter0, ind.d.ty.val < termLen ck.en.t.scope ∧ ind.d.name.val < arenaLen ck.en.env.names := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter0
    cases Result.ok_injective hiter0
    simpa [sliceRest] using hinds
  rw [Twin.Body.Kernel.inductive.motive_infos_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice U32 × Slice U32 × core.slice.iter.Iter inductive.Ind × check.Checker × U32 ×
        alloc.vec.Vec inductive.Info)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.2.2.1.en → EngineTermsPhysOK p.2.2.2.1.en → HasRecMode false p.2.2.2.1.en →
      HintBasesUnpacked p.2.2.2.1.en.t.scope.hints →
      (∀ ind ∈ sliceRest p.2.2.1, ind.d.ty.val < termLen p.2.2.2.1.en.t.scope ∧
        ind.d.name.val < arenaLen p.2.2.2.1.en.env.names) →
      (∀ v ∈ p.1.val, v.val < termLen p.2.2.2.1.en.t.scope) →
      (∀ info ∈ p.2.2.2.2.2.val, info.motive.val < termLen p.2.2.2.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.2.2.1.en o.2.en ∧
        ∀ infos, o.1 = .Ok infos → ∀ info ∈ infos.val, info.motive.val < termLen o.2.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ ()
    (params, levels, iter0, ck, elim, alloc.vec.Vec.with_capacity inductive.Info (Slice.len inds))
    q (r, ck') rest run wf hp mode hints hrest0 hpar (fun _ h => by simp [alloc.vec.Vec.with_capacity] at h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨ps0, ls0, it, c0, el0, acc0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hrem0 hpar0 hacc0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ infos, o.1 = .Ok infos → ∀ info ∈ infos.val, info.motive.val < termLen o.2.en.t.scope) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hx => ?_
  rcases x with ⟨o, it1⟩
  obtain ⟨ho, hrest1⟩ := slice_next_rest hx
  cases o with
  | none =>
    refine TwinPhys.lift fun z hz => ?_
    cases Result.ok_injective hz
    exact ⟨.refl wf0 hp0 mode0, fun _ h => by cases h; exact hacc0⟩
  | some ind =>
    have hind : ind.d.ty.val < termLen c0.en.t.scope ∧ ind.d.name.val < arenaLen c0.en.env.names := by
      cases hr : sliceRest it with
      | nil => rw [hr] at ho; simp at ho
      | cons y ys =>
        rw [hr] at ho; simp at ho; subst ho
        exact hrem0 ind (by rw [hr]; exact List.mem_cons_self ..)
    have hrem1 : ∀ j ∈ sliceRest it1, j.d.ty.val < termLen c0.en.t.scope ∧ j.d.name.val < arenaLen c0.en.env.names :=
      fun j hj => hrem0 j (sliceRest_tail_mem hrest1 hj)
    refine TwinPhys.bind (Q := fun r1 => CheckerTwinPhysPost rows c0.en r1.2.en ∧
        ∀ info, r1.1 = .Ok info → info.motive.val < termLen r1.2.en.t.scope)
      (TwinPhys.ofBody fun q r1 rest mRun leg => by
        obtain ⟨p1, hok, leg1⟩ := motive_info_twin_phys (rows := rows) wf0 hp0 mode0 hints0 hind hpar0 leg mRun
        exact ⟨⟨p1, hok⟩, leg1⟩) fun ⟨r1, c1⟩ ⟨p1, hok1⟩ => ?_
    have hle1 := p1.termLen_le hp0
    cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact ⟨p1, fun _ h => (by cases h)⟩
    | Ok info0 =>
      have hinfo0 := hok1 info0 rfl
      refine TwinPhys.lift_bind fun acc1 hpush => ?_
      have hacc1 : ∀ z ∈ acc1.val, z.motive.val < termLen c1.en.t.scope := fun z hz => by
        rcases vec_push_mem hpush z hz with hz' | rfl
        · exact (hacc0 z hz').trans_le hle1
        · exact hinfo0
      refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨⟨pTail, hok⟩, legTail⟩ := hspec p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints0)
        (fun j hj => ⟨(hrem1 j hj).1.trans_le hle1, by rw [p1.phys.2.2.1]; exact (hrem1 j hj).2⟩)
        (fun v hv => (hpar0 v hv).trans_le hle1) hacc1 leg
      exact ⟨⟨p1.trans pTail, hok⟩, legTail⟩

private theorem checker_telescope_minor_premise_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.minor_premise.closure}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (hcl : ∀ v ∈ cl.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ vals ret, r = .Ok (vals, ret) →
        (∀ v ∈ vals.val, v.val < termLen ck'.en.t.scope) ∧ ret.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.telescope.i345717661.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i2093396745.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.minor_premise.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → p.2.2.2.val < termLen p.1.en.t.scope →
      (∀ v ∈ p.2.1.val, v.val < termLen p.1.en.t.scope) →
      (∀ v ∈ p.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en ∧
        ∀ vals ret, o.1 = .Ok (vals, ret) →
          (∀ v ∈ vals.val, v.val < termLen o.2.en.t.scope) ∧ ret.val < termLen o.2.en.t.scope)
        start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e)
    q (r, ck') rest run wf hp mode hints he hcl (fun _ h => nomatch h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hbody0 hcl0 hvals0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ vals ret, o.1 = .Ok (vals, ret) →
      (∀ v ∈ vals.val, v.val < termLen o.2.en.t.scope) ∧ ret.val < termLen o.2.en.t.scope) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun sc hsc => ?_
  have hscEq : sc = c0.en.t.scope := (Result.ok_injective hsc).symm
  subst hscEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c0.en.t.scope body0 = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wf0.storeWF.packed.base wf0.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv
  case' Pi a b =>
    have ⟨_, ha, hb⟩ := view_node_pi_bounds hp0.terms hnv
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
        r.1.val < termLen r.2.scope)
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, hdom, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 ha
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨⟨p1, hdom⟩, leg1⟩) fun ⟨dom, t1⟩ ⟨p1, hdom⟩ => ?_
    dsimp only at p1 hdom
    have hle1 := p1.termLen_le hp0
    refine TwinPhys.bind (Q := fun cbOut => CheckerTwinPhysPost rows c0.en cbOut.1.2.en ∧
        cbOut.2 = nxt0 ∧ ∀ v, cbOut.1.1 = .Ok (some v) → v.val < termLen cbOut.1.2.en.t.scope)
      (TwinPhys.bind (Q := fun cbOut => CheckerTwinPhysPost rows c0.en cbOut.2.1.en ∧
          cbOut.2.2 = nxt0 ∧ ∀ v, cbOut.1 = .Ok (some v) → v.val < termLen cbOut.2.1.en.t.scope)
        (TwinPhys.ofBody fun q cbOut rest cbRun leg => by
          rw [Twin.Body.Kernel.inductive.minor_premise.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at cbRun
          by_cases hlt : alloc.vec.Vec.len vals0 < alloc.vec.Vec.len nxt0
          · replace cbRun := (body_dite_pos hlt).symm.trans cbRun
            obtain ⟨hret, rfl⟩ := body_lift_ok cbRun
            obtain ⟨v, hvRead, hret⟩ := bind_eq_ok hret
            cases Result.ok_injective hret
            have hvIn : v.val < termLen t1.scope := (hcl0 v (vec_index_mem hvRead)).trans_le hle1
            exact ⟨⟨p1, rfl, fun w hw => by cases hw; exact hvIn⟩, leg⟩
          · replace cbRun := (body_dite_neg hlt).symm.trans cbRun
            obtain ⟨⟨a1, ck1⟩, _, uRun, cbRun⟩ := body_bind_ok cbRun
            obtain ⟨p2, _, leg2⟩ := inductive_unannotated_twin_phys (rows := rows)
              (ck := { c0 with en := { c0.en with t := t1 } }) p1.term.wf p1.phys.1 p1.term.mode hdom leg uRun
            obtain ⟨⟨r1, ck2⟩, _, clRun, cbRun⟩ := body_bind_ok cbRun
            obtain ⟨p3, hok, leg3⟩ := checker_checked_local_twin_phys (rows := rows)
              p2.term.wf p2.phys.1 p2.term.mode (p2.hints (p1.hints hints0)) leg2 clRun
            obtain ⟨hret, rfl⟩ := body_lift_ok cbRun
            cases r1 with
            | Ok val =>
              cases Result.ok_injective hret
              exact ⟨⟨(p1.trans p2).trans p3, rfl, fun v hv => by cases hv; exact hok val rfl⟩, leg3⟩
            | Err _ =>
              cases Result.ok_injective hret
              exact ⟨⟨(p1.trans p2).trans p3, rfl, fun _ h => (by cases h)⟩, leg3⟩)
        fun ⟨_, _, _⟩ hcb => TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hcb)
      fun ⟨⟨r1, c1⟩, nxt1⟩ ⟨p12, hnxtEq, hok1⟩ => ?_
    dsimp only at hnxtEq; subst hnxtEq
    have hle12 := p12.termLen_le hp0
    have hvals2 : ∀ v ∈ vals0.val, v.val < termLen c1.en.t.scope := fun v hv => (hvals0 v hv).trans_le hle12
    cases r1 with
    | Err _ =>
      refine TwinPhys.lift fun z hz => ?_
      cases Result.ok_injective hz; exact ⟨p12, fun _ _ h => (by cases h)⟩
    | Ok opt =>
      cases opt with
      | none =>
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c1.en with t := r.2 } ∧
            r.1.val < termLen r.2.scope)
          (TwinPhys.ofBody fun q r rest s2Run leg => by
            obtain ⟨p3, hret, leg3⟩ := terms_subst_many_twin_phys (rows := rows)
              p12.term.wf p12.phys.1 p12.term.mode (hbody0.trans_le hle12)
              (by simpa [alloc.vec.Vec.deref] using hvals2) leg s2Run
            exact ⟨⟨p12.trans p3, hret⟩, leg3⟩) fun ⟨_, _⟩ ⟨p123, hret⟩ => ?_
        refine TwinPhys.lift fun z hz => ?_
        cases Result.ok_injective hz
        have hle3 := p123.termLen_le hp0
        exact ⟨p123, fun _ _ h => by cases h; exact ⟨fun v hv => (hvals0 v hv).trans_le hle3, hret⟩⟩
      | some v =>
        refine TwinPhys.lift_bind fun vals1 hpush => ?_
        have hvals3 : ∀ z ∈ vals1.val, z.val < termLen c1.en.t.scope := fun z hz => by
          rcases vec_push_mem hpush z hz with hz' | rfl
          · exact hvals2 z hz'
          · exact hok1 z rfl
        refine TwinPhys.call fun q w mid hspec leg => ?_
        obtain ⟨⟨pTail, hret⟩, legTail⟩ := hspec p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints0)
          (hb.trans_le hle12) (fun z hz => (hcl0 z hz).trans_le hle12) hvals3 leg
        exact ⟨⟨p12.trans pTail, hret⟩, legTail⟩
  all_goals
    dsimp only
    clear * - spec own rows c0 vals0 body0 wf0 hp0 mode0 hints0 hbody0 hvals0
  run_tac shareNonPiGoal
  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
      r.1.val < termLen r.2.scope)
    (TwinPhys.ofBody fun q r rest sRun leg => by
      obtain ⟨p1, hret, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 hbody0
        (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
      exact ⟨⟨p1, hret⟩, leg1⟩) fun ⟨_, _⟩ ⟨p1, hret⟩ => ?_
  refine TwinPhys.lift fun z hz => ?_
  cases Result.ok_injective hz
  have hle1 := p1.termLen_le hp0
  exact ⟨p1, fun _ _ h => by cases h; exact ⟨fun v hv => (hvals0 v hv).trans_le hle1, hret⟩⟩

private abbrev RecFieldTwin := U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32

private abbrev MinorZipTwin :=
  core.iter.adapters.zip.Zip (core.slice.iter.Iter U32) (core.slice.iter.Iter (Option (U32 × Usize)))

private abbrev MinorOutTwin :=
  Sum (core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin)
    (error_ast.Error error.Diagnostic) × check.Checker) (U32 × alloc.vec.Vec RecFieldTwin × check.Checker)

private def minorOutChecker : MinorOutTwin → check.Checker := Sum.elim Prod.snd fun p => p.2.2

private abbrev MinorNextTwin := check.Checker × alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin × MinorZipTwin × U32

private abbrev MinorFailTwin :=
  core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin) (error_ast.Error error.Diagnostic) ×
    check.Checker

private theorem slice_to_vec_u32_val {s : Slice U32} {out : alloc.vec.Vec U32}
    (h : alloc.slice.Slice.to_vec core.clone.CloneU32 s = .ok out) : out.val = s.val := by
  unfold alloc.slice.Slice.to_vec core.clone.CloneU32 at h
  obtain ⟨ys, hys, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold Slice.clone at hys
  obtain ⟨zs, hzs, hys⟩ := bind_eq_ok hys
  cases Result.ok_injective hys
  have hcl : ∀ (xs : List U32) (zs : { l : List U32 // l.length = xs.length }),
      List.clone (liftFun1 core.clone.impls.CloneU32.clone) xs = .ok zs → zs.val = xs := by
    intro xs; induction xs with
    | nil => intro zs h; cases Result.ok_injective h; rfl
    | cons a tl ih =>
      intro zs h
      unfold List.clone at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      obtain ⟨bs, hbs, h⟩ := bind_eq_ok h
      unfold liftFun1 core.clone.impls.CloneU32.clone at hbs
      cases Result.ok_injective hbs
      cases Result.ok_injective h
      exact congrArg (a :: ·) (ih b hb)
  have hfl : ∀ l : List U32, (Data.ListN.ListN.fromList l).toList = l := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]
  have hz := hcl s.val zs hzs
  change (Data.ListN.ListN.fromList zs.val).toList = s.val
  rw [hfl, hz]

private theorem vec_index_from_to_vec_mem {v : alloc.vec.Vec U32} {k : Usize} {s : Slice U32} {out : alloc.vec.Vec U32}
    (h1 : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32) v { start := k } = .ok s)
    (h2 : alloc.slice.Slice.to_vec core.clone.CloneU32 s = .ok out) :
    ∀ x ∈ out.val, x ∈ v.val := by
  unfold alloc.vec.Vec.index core.slice.index.SliceIndexRangeFromUsizeSlice at h1
  dsimp only at h1
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at h1
  split at h1
  · cases Result.ok_injective h1
    intro x hx
    rw [slice_to_vec_u32_val h2] at hx
    have hvs : v.slice.val = v.val := rfl
    rw [← hvs]
    exact List.mem_of_mem_drop (by simpa [Slice.drop] using hx)
  · simp at h1

private theorem slice_zip_iter_ok {α β : Type} {a : Slice α} {b : Slice β}
    {it1 : core.slice.iter.Iter α}
    {z : core.iter.adapters.zip.Zip (core.slice.iter.Iter α) (core.slice.iter.Iter β)}
    (h1 : core.slice.Slice.iter a = .ok it1)
    (h2 : core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorSliceIter α)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter β) it1 b = .ok z) :
    sliceRest z.fst = a.val ∧ sliceRest z.snd = b.val := by
  unfold core.slice.Slice.iter at h1; cases Result.ok_injective h1
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at h2
  cases Result.ok_injective h2
  exact ⟨by simp [sliceRest], by simp [sliceRest]⟩

private theorem minor_premise_rec_field_step {ι : Type} {α β : ι → Type}
    {spec : ∀ i, α i → Cursor pureSignature → β i → Cursor pureSignature → Prop}
    {own : Option InputId} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {c0 k1 : check.Checker}
    {ihs0 op0 : alloc.vec.Vec U32} {rec0 : alloc.vec.Vec RecFieldTwin} {iter1 : MinorZipTwin}
    {f : U32} {nargs : Usize} {values : alloc.vec.Vec U32} {family : U32}
    (hp0 : EngineTermsPhysOK c0.en) (hints0 : HintBasesUnpacked c0.en.t.scope.hints)
    (hmot0 : ∀ m ∈ motives.val, m.val < termLen c0.en.t.scope)
    (hihs0 : ∀ x ∈ ihs0.val, x.val < termLen c0.en.t.scope)
    (hf : f.val < termLen c0.en.t.scope)
    (pT : CheckerTwinPhysPost rows c0.en k1.en)
    (hvalsT : ∀ v ∈ values.val, v.val < termLen k1.en.t.scope)
    (hfamT : family.val < termLen k1.en.t.scope) :
    MBodySpec spec
      (TwinPhys own (Sum.elim
        (fun (p : MinorFailTwin) => CheckerTwinPhysPost rows c0.en p.2.en)
        (fun (t : MinorNextTwin) => CheckerTwinPhysPost rows c0.en t.1.en ∧ t.2.2.2.1 = iter1 ∧ t.2.2.2.2 = f ∧
          ∀ x ∈ t.2.1.val, x.val < termLen t.1.en.t.scope)))
      (MBody.bind (MBody.lift (lift (Usize.wrapping_add op0.len nargs))) fun i3 =>
        MBody.bind (if _ : (values.len != i3) = true then
            MBody.lift (do
              let e2 ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                (toStr "recursive field's argument count differs from its constructor check's")
              Result.ok (Sum.inl (core.result.Result.Err e2, k1)))
          else
            MBody.bind (MBody.lift (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice U32)
              values { start := op0.len })) fun s12 =>
            MBody.bind (MBody.lift (alloc.slice.Slice.to_vec core.clone.CloneU32 s12)) fun xs =>
            MBody.bind (MBody.ofBody (Twin.Body.Kernel.inductive.ind_app k1 family inds params levels)) fun x =>
            MBody.bind (MBody.lift (core.option.Option.ok_or x.1 (toStr "invalid recursive field"))) fun r1 =>
            MBody.bind (core.result.Result.casesOn r1
              (fun val1 =>
                MBody.bind (MBody.lift (Slice.index_usize motives val1.1)) fun i5 =>
                MBody.bind (MBody.ofBody (Twin.Body.Kernel.term.Terms.apps x.2.en.t i5 val1.2.deref)) fun a =>
                MBody.bind (MBody.ofBody (Twin.Body.Kernel.term.Terms.apps a.2 f xs.deref)) fun b =>
                MBody.bind (MBody.ofBody (Twin.Body.Kernel.term.Terms.app b.2 a.1 b.1)) fun c =>
                MBody.bind (MBody.ofBody (Twin.Body.Kernel.check.Checker.bind
                  { x.2 with en := { x.2.en with t := c.2 } } xs.deref c.1 false)) fun d =>
                MBody.bind (MBody.ofBody (Twin.Body.Kernel.check.Checker.checked_local d.2 d.1 none)) fun e =>
                MBody.lift (match e.1 with
                  | core.result.Result.Ok val2 => do
                      let ihs1 ← ihs0.push val2
                      let rec1 ← rec0.push (f, val1.1, val1.2, xs)
                      Result.ok (Sum.inr (e.2, ihs1, rec1, iter1, f))
                  | core.result.Result.Err e2 => Result.ok (Sum.inl (core.result.Result.Err e2, e.2))))
              (fun e2 =>
                MBody.lift (do
                  let e3 ← error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.«from» e2
                  Result.ok (Sum.inl (core.result.Result.Err e3, x.2)))))
              (fun s13 => MBody.lift (match s13 with
                | Sum.inl _ => Result.ok s13
                | Sum.inr _ => Result.ok s13)))
          (fun s11 => MBody.lift (match s11 with
            | Sum.inl _ => Result.ok s11
            | Sum.inr _ => Result.ok s11))) := by
  have hleT := pT.termLen_le hp0
  let sPost : Sum MinorFailTwin MinorNextTwin → Prop :=
    Sum.elim
      (fun (p : MinorFailTwin) => CheckerTwinPhysPost rows c0.en p.2.en)
      (fun (t : MinorNextTwin) => CheckerTwinPhysPost rows c0.en t.1.en ∧ t.2.2.2.1 = iter1 ∧ t.2.2.2.2 = f ∧
        ∀ x ∈ t.2.1.val, x.val < termLen t.1.en.t.scope)
  refine TwinPhys.lift_bind fun i3 _ => ?_
  refine TwinPhys.bind (Q := sPost) ?_ fun sMid hsMid => ?_
  · refine TwinPhys.dite
      (fun _ => TwinPhys.lift fun z hz => by
        obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; exact pT)
      (fun _ => ?_)
    refine TwinPhys.lift_bind fun s12 hs12 => ?_
    refine TwinPhys.lift_bind fun xs hxs => ?_
    have hxsIn : ∀ x ∈ xs.val, x.val < termLen k1.en.t.scope :=
      fun x hx => hvalsT x (vec_index_from_to_vec_mem hs12 hxs x hx)
    refine TwinPhys.bind (Q := fun r => r.2 = k1)
      (TwinPhys.ofBody fun q r rest iaRun leg => by
        obtain ⟨hkEq, _, legI⟩ := ind_app_twin_phys pT.term.wf pT.phys.1 hfamT leg iaRun
        exact ⟨hkEq, legI⟩) fun ⟨o1, k1'⟩ hkEq => ?_
    dsimp only at hkEq; subst k1'
    refine TwinPhys.lift_bind fun r1 _ => ?_
    refine TwinPhys.bind (Q := sPost) ?_ fun s13 hs13 => ?_
    · cases r1 with
      | Err _ =>
        refine TwinPhys.lift fun z hz => ?_
        obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz; exact pT
      | Ok val1 =>
        refine TwinPhys.lift_bind fun i5 hi5 => ?_
        have hi5In : i5.val < termLen k1.en.t.scope :=
          (hmot0 i5 (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hi5))).trans_le hleT
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows k1.en { k1.en with t := r.2 })
          (TwinPhys.ofBody fun q r rest aRun leg => by
            obtain ⟨p1, _, leg1⟩ := terms_apps_twin_phys (rows := rows)
              pT.term.wf pT.phys.1 pT.term.mode hi5In leg aRun
            exact ⟨p1, leg1⟩) fun ⟨m0, t0⟩ p1 => ?_
        have pT1 := pT.trans p1
        have hf1 : f.val < termLen t0.scope := hf.trans_le (pT1.termLen_le hp0)
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows { k1.en with t := t0 } { k1.en with t := r.2 })
          (TwinPhys.ofBody fun q r rest aRun leg => by
            obtain ⟨p2, _, leg2⟩ := terms_apps_twin_phys (rows := rows)
              pT1.term.wf pT1.phys.1 pT1.term.mode hf1 leg aRun
            exact ⟨p2, leg2⟩) fun ⟨fx0, t1⟩ p2 => ?_
        have pT2 := pT1.trans p2
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows { k1.en with t := t1 } { k1.en with t := r.2 } ∧
            r.1.val < termLen r.2.scope)
          (TwinPhys.ofBody fun q r rest appRun leg => by
            obtain ⟨p3, hit, leg3⟩ := terms_app_twin_phys (rows := rows)
              pT2.term.wf pT2.phys.1 pT2.term.mode leg appRun
            exact ⟨⟨p3, hit⟩, leg3⟩) fun ⟨itA, t2⟩ ⟨p3, hitA⟩ => ?_
        have pT3 := pT2.trans p3
        have hle13 : termLen k1.en.t.scope ≤ termLen t2.scope :=
          ((p1.trans p2).trans p3).termLen_le pT.phys.1
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en)
          (TwinPhys.ofBody fun q r rest bRun leg => by
            obtain ⟨p4, _, leg4⟩ := checker_bind_twin_phys (rows := rows)
              (ck := { k1 with en := { k1.en with t := t2 } }) pT3.term.wf pT3.phys.1 pT3.term.mode
              (fun x hx => (hxsIn x (by simpa [alloc.vec.Vec.deref] using hx)).trans_le hle13) hitA leg bRun
            exact ⟨pT3.trans p4, leg4⟩) fun ⟨it1, k2⟩ pT4 => ?_
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en ∧
            ∀ v, r.1 = .Ok v → v.val < termLen r.2.en.t.scope)
          (TwinPhys.ofBody fun q r rest clRun leg => by
            obtain ⟨p5, hok, leg5⟩ := checker_checked_local_twin_phys (rows := rows)
              pT4.term.wf pT4.phys.1 pT4.term.mode (pT4.hints hints0) leg clRun
            exact ⟨⟨pT4.trans p5, hok⟩, leg5⟩) fun ⟨r2, k3⟩ ⟨pT5, hok5⟩ => ?_
        cases r2 with
        | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact pT5
        | Ok v2 =>
          have hv2 := hok5 v2 rfl
          refine TwinPhys.lift fun z hz => ?_
          obtain ⟨ihs1, hihs1, hz⟩ := bind_eq_ok hz
          obtain ⟨rec1, _, hz⟩ := bind_eq_ok hz
          cases Result.ok_injective hz
          refine ⟨pT5, rfl, rfl, fun x hx => ?_⟩
          rcases vec_push_mem hihs1 x hx with hx' | rfl
          · exact (hihs0 x hx').trans_le (pT5.termLen_le hp0)
          · exact hv2
    · cases s13 with
      | inl _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs13
      | inr _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs13
  · cases sMid with
    | inl _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hsMid
    | inr _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hsMid

private abbrev MinorLoopRestTwin :=
  check.Checker × inductive.Ctor × alloc.vec.Vec U32 × U32 × Usize × alloc.vec.Vec U32 ×
  U32 × U32 × U32 × U32 × U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin ×
  alloc.vec.Vec U32 × Slice U32 × MinorZipTwin × U32 × Str ×
  Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
  env.Environment × synthetic.Context × Slice scope_backend.PackedNode ×
  Slice (Array U32 2#usize) × Slice env.DeclMeta × env.Environment × synthetic.Context

private theorem minor_premise_loop_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32} {ck : check.Checker}
    {c1 : inductive.Ctor} {fields : alloc.vec.Vec U32} {ret : U32} {idx : Usize} {is : alloc.vec.Vec U32}
    {cf cv cv1 mt mt1 : U32} {ihs : alloc.vec.Vec U32} {recursive : alloc.vec.Vec RecFieldTwin}
    {opened : alloc.vec.Vec U32} {s : Slice U32} {iter : MinorZipTwin} {i : U32} {s1 : Str}
    {s2 : Slice scope_backend.PackedNode} {s3 : Slice (Array U32 2#usize)} {s4 : Slice env.DeclMeta}
    {e : env.Environment} {c2 : synthetic.Context} {s5 : Slice scope_backend.PackedNode}
    {s6 : Slice (Array U32 2#usize)} {s7 : Slice env.DeclMeta} {e1 : env.Environment} {c3 : synthetic.Context}
    {w : MinorOutTwin} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (hmt1 : mt1.val < termLen ck.en.t.scope)
    (hihs : ∀ x ∈ ihs.val, x.val < termLen ck.en.t.scope)
    (hfields : ∀ x ∈ fields.val, x.val < termLen ck.en.t.scope)
    (hopen : ∀ x ∈ opened.val, x.val < termLen ck.en.t.scope)
    (hfst : ∀ f ∈ sliceRest iter.fst, f.val < termLen ck.en.t.scope)
    (hsnd : ∀ o ∈ sliceRest iter.snd, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (lpRun : (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is
      cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).eval
      (Twin.Body.Kernel.inductive.minor_premise_loop inds params levels motives ck c1 fields ret idx is
      cf cv cv1 mt mt1 ihs recursive opened s iter i s1 s2 s3 s4 e c2 s5 s6 s7 e1 c3).entry q = .ok (w, rest)) :
    CheckerTwinPhysPost rows ck.en (minorOutChecker w).en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.minor_premise_loop.eq_body] at lpRun
  let spec (_ : Unit) (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × MinorLoopRestTwin)
      (start : Cursor pureSignature) (out : MinorOutTwin) (finish : Cursor pureSignature) : Prop :=
    let c0 := p.2.2.2.2.1
    let fields0 := p.2.2.2.2.2.2.1
    let mt10 := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let ihs0 := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let openedA := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let iterA := p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    EvalTransferWF c0.en → EngineTermsPhysOK c0.en → HasRecMode false c0.en →
      HintBasesUnpacked c0.en.t.scope.hints →
      (∀ m ∈ p.2.2.2.1.val, m.val < termLen c0.en.t.scope) →
      mt10.val < termLen c0.en.t.scope →
      (∀ x ∈ ihs0.val, x.val < termLen c0.en.t.scope) →
      (∀ x ∈ fields0.val, x.val < termLen c0.en.t.scope) →
      (∀ x ∈ openedA.val, x.val < termLen c0.en.t.scope) →
      (∀ f ∈ sliceRest iterA.fst, f.val < termLen c0.en.t.scope) →
      (∀ o ∈ sliceRest iterA.snd, ∀ e n, o = some (e, n) → e.val < termLen c0.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows c0.en (minorOutChecker o).en) start out finish
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, motives, ck, c1, fields, ret, idx, is, cf, cv, cv1, mt, mt1, ihs, recursive,
      opened, s, iter, i, s1, s2, s3, s4, e, c2, s5, s6, s7, e1, c3)
    q w rest lpRun wf hp mode hints hmot hmt1 hihs hfields hopen hfst hsnd legal
  intro _ ⟨inds0, params0, levels0, motives0, c0, cA, fields0, ret0, idx0, is0, cf0, cv0, cv10, mt0, mt10,
    ihs0, rec0, op0, sA, iter0, i0, s1A, s2A, s3A, s4A, eA, c2A, s5A, s6A, s7A, e1A, c3A⟩
    calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hmot0 hmt10 hihs0 hfields0 hopA hfstA hsndA
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en (minorOutChecker o).en) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hnext => ?_
  rcases x with ⟨o, iter1⟩
  rcases Layered.Check.zip_slice_next hnext with ⟨rfl, -⟩ | ⟨f, shape, rfl, hfst1, hsnd1⟩
  · let s8Post : Sum MinorFailTwin (Sum MinorLoopRestTwin (U32 × alloc.vec.Vec RecFieldTwin × check.Checker)) → Prop
      | .inl p => CheckerTwinPhysPost rows c0.en p.2.en
      | .inr (.inl _) => False
      | .inr (.inr p) => CheckerTwinPhysPost rows c0.en p.2.2.en
    refine TwinPhys.bind (Q := s8Post) ?_ fun s8 hs8 => ?_
    · refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en ∧
          r.1.val < termLen r.2.en.t.scope)
        (TwinPhys.ofBody fun q r rest b1Run leg => by
          obtain ⟨pB1, hmt2, legB1⟩ := checker_bind_twin_phys (rows := rows) wf0 hp0 mode0
            (by simpa [alloc.vec.Vec.deref] using hihs0) hmt10 leg b1Run
          exact ⟨⟨pB1, hmt2⟩, legB1⟩) fun ⟨mt2, k1⟩ ⟨pB1, hmt2⟩ => ?_
      have hleB1 := pB1.termLen_le hp0
      refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en ∧
          r.1.val < termLen r.2.en.t.scope)
        (TwinPhys.ofBody fun q r rest b2Run leg => by
          obtain ⟨pB2, hmt3, legB2⟩ := checker_bind_twin_phys (rows := rows)
            pB1.term.wf pB1.phys.1 pB1.term.mode
            (fun v hv => (hfields0 v (by simpa [alloc.vec.Vec.deref] using hv)).trans_le hleB1)
            hmt2 leg b2Run
          exact ⟨⟨pB1.trans pB2, hmt3⟩, legB2⟩) fun ⟨mt3, k2⟩ ⟨pB2, _⟩ => ?_
      refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en)
        (TwinPhys.ofBody fun q r rest clRun leg => by
          obtain ⟨pCL, _, legCL⟩ := checker_checked_local_twin_phys (rows := rows)
            pB2.term.wf pB2.phys.1 pB2.term.mode (pB2.hints hints0) leg clRun
          exact ⟨pB2.trans pCL, legCL⟩) fun ⟨rCL, k3⟩ pB3 => ?_
      refine TwinPhys.lift fun z hz => ?_
      cases rCL with
      | Ok _ => cases Result.ok_injective hz; exact pB3
      | Err _ => cases Result.ok_injective hz; exact pB3
    · cases s8 with
      | inl p => refine TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs8
      | inr s9 =>
        cases s9 with
        | inl _ => exact absurd hs8 id
        | inr t => refine TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs8
  · have hf : f.val < termLen c0.en.t.scope := hfstA f (by rw [hfst1]; exact List.mem_cons_self ..)
    have hfst' : ∀ f' ∈ sliceRest iter1.fst, f'.val < termLen c0.en.t.scope :=
      fun f' hf' => hfstA f' (by rw [hfst1]; exact List.mem_cons_of_mem _ hf')
    have hshape : ∀ e n, shape = some (e, n) → e.val < termLen c0.en.t.scope :=
      hsndA shape (by rw [hsnd1]; exact List.mem_cons_self ..)
    have hsnd' : ∀ o ∈ sliceRest iter1.snd, ∀ e n, o = some (e, n) → e.val < termLen c0.en.t.scope :=
      fun o ho => hsndA o (by rw [hsnd1]; exact List.mem_cons_of_mem _ ho)
    let s9Post : Sum MinorNextTwin MinorFailTwin → Prop
      | .inl (k', ihs', _, it', f') => CheckerTwinPhysPost rows c0.en k'.en ∧ it' = iter1 ∧ f' = f ∧
          ∀ x ∈ ihs'.val, x.val < termLen k'.en.t.scope
      | .inr p => CheckerTwinPhysPost rows c0.en p.2.en
    let s8Post : Sum MinorFailTwin (Sum MinorLoopRestTwin (U32 × alloc.vec.Vec RecFieldTwin × check.Checker)) → Prop
      | .inl p => CheckerTwinPhysPost rows c0.en p.2.en
      | .inr (.inl t) => CheckerTwinPhysPost rows c0.en t.1.en ∧
          t.2.2.1 = fields0 ∧ t.2.2.2.2.2.2.2.2.2.2.1 = mt10 ∧
          (∀ x ∈ t.2.2.2.2.2.2.2.2.2.2.2.1.val, x.val < termLen t.1.en.t.scope) ∧
          (∀ x ∈ t.2.2.2.2.2.2.2.2.2.2.2.2.2.1.val, x.val < termLen t.1.en.t.scope) ∧
          t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = iter1
      | .inr (.inr _) => False
    refine TwinPhys.bind (Q := s8Post) ?_ fun s8 hs8 => ?_
    · refine TwinPhys.bind (Q := s9Post) ?_ fun s9 hs9 => ?_
      · cases shape with
        | none =>
          refine TwinPhys.lift fun z hz => ?_
          cases Result.ok_injective hz
          exact ⟨.refl wf0 hp0 mode0, rfl, rfl, hihs0⟩
        | some sh =>
          rcases sh with ⟨shape1, nargs⟩
          have hsh1 := hshape shape1 nargs rfl
          refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en ∧
              ∀ vals fam, r.1 = .Ok (vals, fam) →
                (∀ v ∈ vals.val, v.val < termLen r.2.en.t.scope) ∧ fam.val < termLen r.2.en.t.scope)
            (TwinPhys.ofBody fun q r rest telRun leg => by
              obtain ⟨pT, hok, legT⟩ := checker_telescope_minor_premise_twin_phys (rows := rows)
                wf0 hp0 mode0 hints0 hsh1 hopA leg telRun
              exact ⟨⟨pT, hok⟩, legT⟩) fun ⟨rT, k1⟩ ⟨pT, hokT⟩ => ?_
          let s10Post : Sum MinorFailTwin MinorNextTwin → Prop :=
            Sum.elim
              (fun (p : MinorFailTwin) => CheckerTwinPhysPost rows c0.en p.2.en)
              (fun (t : MinorNextTwin) => CheckerTwinPhysPost rows c0.en t.1.en ∧ t.2.2.2.1 = iter1 ∧ t.2.2.2.2 = f ∧
                ∀ x ∈ t.2.1.val, x.val < termLen t.1.en.t.scope)
          refine TwinPhys.bind (Q := s10Post) ?_ fun s10 hs10 => ?_
          · cases rT with
            | Err _ =>
              refine TwinPhys.lift fun z hz => ?_
              cases Result.ok_injective hz; exact pT
            | Ok p =>
              rcases p with ⟨values, family⟩
              obtain ⟨hvalsT, hfamT⟩ := hokT values family rfl
              dsimp only
              exact minor_premise_rec_field_step (inds := inds0) (params := params0) (levels := levels0)
                (op0 := op0) (rec0 := rec0) (iter1 := iter1) (nargs := nargs)
                hp0 hints0 hmot0 hihs0 hf pT hvalsT hfamT
          · cases s10 with
            | inl _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs10
            | inr _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs10
      · cases s9 with
        | inr p => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs9
        | inl t =>
          rcases t with ⟨k', ihs', rec', it', f'⟩
          obtain ⟨pk', hit', hf', hihs'⟩ := hs9
          subst hit'; subst hf'
          refine TwinPhys.lift fun z hz => ?_
          obtain ⟨op1, hop1, hz⟩ := bind_eq_ok hz
          cases Result.ok_injective hz
          have hlek' := pk'.termLen_le hp0
          refine ⟨pk', rfl, rfl, hihs', fun x hx => ?_, rfl⟩
          rcases vec_push_mem hop1 x hx with hx' | rfl
          · exact (hopA x hx').trans_le hlek'
          · exact hf.trans_le hlek'
    · cases s8 with
      | inl p => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs8
      | inr s9 =>
        cases s9 with
        | inr _ => exact absurd hs8 id
        | inl t =>
          rcases t with ⟨c4, c5, v, i1, i2, v1, i3, i4, i5, i6, i7, v2, v3, v4, s10, z, i8,
            s11, s12, s13, s14, e2, c6, s15, s16, s17, e3, c7⟩
          obtain ⟨pc4, hfeq, hmeq, hv2, hv4, hzeq⟩ := hs8
          dsimp only at hfeq hmeq hv2 hv4 hzeq
          subst hfeq; subst hmeq; subst hzeq
          have hlec4 := pc4.termLen_le hp0
          refine TwinPhys.call fun q w mid hspec leg => ?_
          obtain ⟨pTail, legTail⟩ := hspec pc4.term.wf pc4.phys.1 pc4.term.mode (pc4.hints hints0)
            (fun m hm => (hmot0 m hm).trans_le hlec4) (hmt10.trans_le hlec4) hv2
            (fun x hx => (hfields0 x hx).trans_le hlec4) hv4
            (fun f' hf' => (hfst' f' hf').trans_le hlec4)
            (fun o ho e n hon => (hsnd' o ho e n hon).trans_le hlec4) leg
          exact ⟨pc4.trans pTail, legTail⟩

private theorem minor_premise_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {c : inductive.Ctor} {shapes : Slice (Option (U32 × Usize))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hc : c.d.ty.val < termLen ck.en.t.scope ∧ c.d.name.val < arenaLen ck.en.env.names)
    (hsh : ∀ o ∈ shapes.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.minor_premise ck c shapes inds params levels motives).eval
      (Twin.Body.Kernel.inductive.minor_premise ck c shapes inds params levels motives).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.minor_premise.eq_body] at run
  obtain ⟨⟨r1, c1⟩, _, cfRun, run⟩ := body_bind_ok run
  obtain ⟨p1, hok1, leg1⟩ := ctor_fields_twin_phys (rows := rows) wf hp mode hints hc.1 hpar legal cfRun
  have hle1 := p1.termLen_le hp
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective hret; exact ⟨p1, leg1⟩
  | Ok p =>
    rcases p with ⟨fields, ret⟩
    obtain ⟨hfields1, hret1⟩ := hok1 fields ret rfl
    by_cases hne : Slice.len shapes != alloc.vec.Vec.len fields
    · replace run := (body_dite_pos hne).symm.trans run
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      cases Result.ok_injective hret; exact ⟨p1, leg1⟩
    · replace run := (body_dite_neg hne).symm.trans run
      obtain ⟨⟨o, c2⟩, _, iaRun, run⟩ := body_bind_ok run
      obtain ⟨hc2Eq, hia, leg2⟩ := ind_app_twin_phys p1.term.wf p1.phys.1 hret1 leg1 iaRun
      subst c2
      obtain ⟨r2, hr2, run⟩ := body_bind_lift_ok run
      cases r2 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨_, _, hret⟩ := bind_eq_ok hret
        cases Result.ok_injective hret; exact ⟨p1, leg2⟩
      | Ok p2 =>
        rcases p2 with ⟨idx, is⟩
        have hnm1 : c.d.name.val < arenaLen c1.en.env.names := by rw [p1.phys.2.2.1]; exact hc.2
        obtain ⟨⟨cf, t0⟩, _, cRun, run⟩ := body_bind_ok run
        obtain ⟨pC, hcf, leg3⟩ := terms_constant_twin_phys (rows := rows)
          p1.term.wf p1.phys.1 p1.term.mode hnm1 leg2 cRun
        have p1C := p1.trans pC
        obtain ⟨⟨cv, t1⟩, _, a1Run, run⟩ := body_bind_ok run
        obtain ⟨pA1, hcv, leg4⟩ := terms_apps_twin_phys (rows := rows)
          p1C.term.wf p1C.phys.1 p1C.term.mode hcf leg3 a1Run
        have p1A1 := p1C.trans pA1
        obtain ⟨⟨cv1, t2⟩, _, a2Run, run⟩ := body_bind_ok run
        obtain ⟨pA2, _, leg5⟩ := terms_apps_twin_phys (rows := rows)
          p1A1.term.wf p1A1.phys.1 p1A1.term.mode hcv leg4 a2Run
        have p1A2 := p1A1.trans pA2
        obtain ⟨i2, hi2, run⟩ := body_bind_lift_ok run
        have hi2In : i2.val < termLen t2.scope :=
          (hmot i2 (List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hi2))).trans_le (p1A2.termLen_le hp)
        obtain ⟨⟨mt, t3⟩, _, a3Run, run⟩ := body_bind_ok run
        obtain ⟨pA3, hmt, leg6⟩ := terms_apps_twin_phys (rows := rows)
          p1A2.term.wf p1A2.phys.1 p1A2.term.mode hi2In leg5 a3Run
        have p1A3 := p1A2.trans pA3
        obtain ⟨⟨mt1, t4⟩, _, appRun, run⟩ := body_bind_ok run
        obtain ⟨pA4, hmt1, leg7⟩ := terms_app_twin_phys (rows := rows)
          p1A3.term.wf p1A3.phys.1 p1A3.term.mode leg6 appRun
        have p14 := p1A3.trans pA4
        have hle04 := p14.termLen_le hp
        have hle14 : termLen c1.en.t.scope ≤ termLen t4.scope :=
          ((((pC.trans pA1).trans pA2).trans pA3).trans pA4).termLen_le p1.phys.1
        obtain ⟨opened0, hop0, run⟩ := body_bind_lift_ok run
        have hop0In : ∀ x ∈ opened0.val, x.val < termLen t4.scope := by
          rw [slice_to_vec_u32_val hop0]
          exact fun x hx => (hpar x hx).trans_le hle04
        obtain ⟨i3, hi3, run⟩ := body_bind_lift_ok run
        obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
        obtain ⟨hzip1, hzip2⟩ := slice_zip_iter_ok hi3 hit0
        have hfst0 : ∀ f ∈ sliceRest it0.fst, f.val < termLen t4.scope := by
          rw [hzip1]; intro f hf; exact (hfields1 f (by simpa [alloc.vec.Vec.deref] using hf)).trans_le hle14
        have hsnd0 : ∀ o ∈ sliceRest it0.snd, ∀ e n, o = some (e, n) → e.val < termLen t4.scope := by
          rw [hzip2]; intro o ho e n hon; exact (hsh o ho e n hon).trans_le hle04
        obtain ⟨s3, mid3, lpRun, run⟩ := body_bind_ok run
        obtain ⟨p5, leg8⟩ := minor_premise_loop_twin_phys (rows := rows)
          (ck := { c1 with en := { c1.en with t := t4 } })
          p14.term.wf p14.phys.1 p14.term.mode (p14.hints hints)
          (fun m hm => (hmot m hm).trans_le hle04) hmt1
          (fun _ h => by simp [alloc.vec.Vec.new] at h)
          (fun x hx => (hfields1 x hx).trans_le hle14) hop0In hfst0 hsnd0 leg7 lpRun
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        cases s3 with
        | inl _ => cases Result.ok_injective hret; exact ⟨p14.trans p5, leg8⟩
        | inr _ => cases Result.ok_injective hret; exact ⟨p14.trans p5, leg8⟩

private abbrev MinorsZipTwin :=
  core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ctor)
    (core.slice.iter.Iter (alloc.vec.Vec (Option (U32 × Usize))))

private theorem minor_premises_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ctors : Slice inductive.Ctor} {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin))
      (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hctors : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope ∧ c.d.name.val < arenaLen ck.en.env.names)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hpar : ∀ v ∈ params.val, v.val < termLen ck.en.t.scope)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.minor_premises ck ctors shapes inds params levels motives).eval
      (Twin.Body.Kernel.inductive.minor_premises ck ctors shapes inds params levels motives).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.minor_premises.eq_body] at run
  obtain ⟨i0, hi0, run⟩ := body_bind_lift_ok run
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  obtain ⟨hzip1, hzip2⟩ := slice_zip_iter_ok hi0 hit0
  have hfst0 : ∀ c ∈ sliceRest it0.fst, c.d.ty.val < termLen ck.en.t.scope ∧ c.d.name.val < arenaLen ck.en.env.names := by
    rw [hzip1]; exact hctors
  have hsnd0 : ∀ sh ∈ sliceRest it0.snd, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope := by
    rw [hzip2]; exact hsh
  rw [Twin.Body.Kernel.inductive.minor_premises_loop.eq_body] at run
  let spec (_ : Unit) (p : Slice inductive.Ind × Slice U32 × Slice U32 × Slice U32 × MinorsZipTwin × check.Checker ×
        alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin))
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin))
        (error_ast.Error error.Diagnostic) × check.Checker) (finish : Cursor pureSignature) : Prop :=
    let c0 := p.2.2.2.2.2.1
    EvalTransferWF c0.en → EngineTermsPhysOK c0.en → HasRecMode false c0.en →
      HintBasesUnpacked c0.en.t.scope.hints →
      (∀ c ∈ sliceRest p.2.2.2.2.1.fst, c.d.ty.val < termLen c0.en.t.scope ∧
        c.d.name.val < arenaLen c0.en.env.names) →
      (∀ sh ∈ sliceRest p.2.2.2.2.1.snd, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen c0.en.t.scope) →
      (∀ v ∈ p.2.1.val, v.val < termLen c0.en.t.scope) →
      (∀ m ∈ p.2.2.2.1.val, m.val < termLen c0.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows c0.en o.2.en) start out finish
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (inds, params, levels, motives, it0, ck,
      alloc.vec.Vec.with_capacity U32 (Slice.len ctors),
      alloc.vec.Vec.with_capacity (alloc.vec.Vec U32 × alloc.vec.Vec RecFieldTwin) (Slice.len ctors))
    q (r, ck') rest run wf hp mode hints hfst0 hsnd0 hpar hmot legal
  intro _ ⟨inds0, ps0, ls0, ms0, it, c0, mins0, cas0⟩ calls hcalls start value finish lrun
    wf0 hp0 mode0 hints0 hfstA hsndA hpar0 hmot0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hnext => ?_
  rcases x with ⟨o, it1⟩
  rcases Layered.Check.zip_slice_next hnext with ⟨rfl, -⟩ | ⟨ctor, sh, rfl, hfst1, hsnd1⟩
  · refine TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact .refl wf0 hp0 mode0
  · have hctor := hfstA ctor (by rw [hfst1]; exact List.mem_cons_self ..)
    have hfst' := fun c hc => hfstA c (by rw [hfst1]; exact List.mem_cons_of_mem _ hc)
    have hsh1 := hsndA sh (by rw [hsnd1]; exact List.mem_cons_self ..)
    have hsnd' := fun s hs => hsndA s (by rw [hsnd1]; exact List.mem_cons_of_mem _ hs)
    refine TwinPhys.bind (Q := fun r1 => CheckerTwinPhysPost rows c0.en r1.2.en)
      (TwinPhys.ofBody fun q r1 rest mpRun leg =>
        minor_premise_twin_phys (rows := rows) wf0 hp0 mode0 hints0 hctor
          (fun o ho => hsh1 o (by simpa [alloc.vec.Vec.deref] using ho)) hpar0 hmot0 leg mpRun)
      fun ⟨r1, c1⟩ p1 => ?_
    have hle1 := p1.termLen_le hp0
    cases r1 with
    | Err _ => refine TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact p1
    | Ok p =>
      rcases p with ⟨minor, fields, recursive⟩
      refine TwinPhys.lift_bind fun _ _ => ?_
      refine TwinPhys.lift_bind fun _ _ => ?_
      refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨pTail, legTail⟩ := hspec p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints0)
        (fun c hc => ⟨(hfst' c hc).1.trans_le hle1, by rw [p1.phys.2.2.1]; exact (hfst' c hc).2⟩)
        (fun s hs o ho e n hon => (hsnd' s hs o ho e n hon).trans_le hle1)
        (fun v hv => (hpar0 v hv).trans_le hle1) (fun m hm => (hmot0 m hm).trans_le hle1) leg
      exact ⟨p1.trans pTail, legTail⟩

private theorem recursor_declarations_err_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))} {recnames recps levels : Slice U32}
    {k : Bool} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hinds : ∀ ind ∈ inds.val, ind.d.ty.val < termLen ck.en.t.scope ∧ ind.d.name.val < arenaLen ck.en.env.names)
    (hctors : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck.en.t.scope ∧ c.d.name.val < arenaLen ck.en.env.names)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hrecp : ∀ p ∈ recps.val, p.val < arenaLen ck.en.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim).eval
      (Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes recnames recps levels k elim).entry q =
        .ok ((r, ck'), rest)) :
    (∀ err, r = .Err err → CheckerTwinPhysPost rows ck.en ck'.en) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.recursor_declarations.eq_body] at run
  obtain ⟨⟨reclevels, t0⟩, _, plRun, run⟩ := body_bind_ok run
  obtain ⟨p0, _, leg0⟩ := terms_param_levels_twin_phys (rows := rows) wf hp.terms mode hp.names.tNames hrecp legal plRun
  have hle0 := p0.termLen_le hp.terms
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨r1, c1⟩, _, blRun, run⟩ := body_bind_ok run
  obtain ⟨p1, hok1, leg1⟩ := binder_locals_twin_phys (rows := rows)
    (ck := { ck with en := { ck.en with t := t0 } }) p0.term.wf p0.phys.1 p0.term.mode (p0.hints hints) leg0 blRun
  have p01 := p0.trans p1
  have hle01 := p01.termLen_le hp.terms
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective hret; exact ⟨fun _ _ => p01, leg1⟩
  | Ok pars =>
    have hpars1 := hok1 pars rfl
    obtain ⟨⟨r2, c2⟩, _, miRun, run⟩ := body_bind_ok run
    obtain ⟨p2, hok2, leg2⟩ := motive_infos_twin_phys (rows := rows)
      p01.term.wf p01.phys.1 p01.term.mode (p01.hints hints)
      (fun ind hind => ⟨(hinds ind hind).1.trans_le hle01, by rw [p01.phys.2.2.1]; exact (hinds ind hind).2⟩)
      (by simpa [alloc.vec.Vec.deref] using hpars1) leg1 miRun
    have p02 := p01.trans p2
    have hle02 := p02.termLen_le hp.terms
    have hle12 := p2.termLen_le p01.phys.1
    cases r2 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      cases Result.ok_injective hret; exact ⟨fun _ _ => p02, leg2⟩
    | Ok infos =>
      have hinfos2 := hok2 infos rfl
      obtain ⟨i2, hi2, run⟩ := body_bind_lift_ok run
      obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
      obtain ⟨motives, hmot, run⟩ := body_bind_lift_ok run
      have hmot2 : ∀ x ∈ (alloc.vec.Vec.deref motives).val, x.val < termLen c2.en.t.scope := by
        have hmotv : motives.val = (sliceRest i2).map (·.motive) := by
          simp only [core.iter.traits.iterator.Iterator.map.default] at hm
          cases Result.ok_injective hm
          exact Layered.Check.collect_map_slice (g := fun info : inductive.Info => info.motive)
            (fun c x => ⟨c, rfl⟩) hmot
        have hi2r : sliceRest i2 = infos.val := by
          unfold core.slice.Slice.iter at hi2
          cases Result.ok_injective hi2
          simp [sliceRest, alloc.vec.Vec.deref]
        intro x hx
        have hx' : x ∈ motives.val := by simpa [alloc.vec.Vec.deref] using hx
        rw [hmotv, hi2r, List.mem_map] at hx'
        obtain ⟨info, hinfo, rfl⟩ := hx'
        exact hinfos2 info hinfo
      obtain ⟨⟨r3, c3⟩, _, mpRun, run⟩ := body_bind_ok run
      obtain ⟨p3, leg3⟩ := minor_premises_twin_phys (rows := rows)
        p02.term.wf p02.phys.1 p02.term.mode (p02.hints hints)
        (fun c hc => ⟨(hctors c hc).1.trans_le hle02, by rw [p02.phys.2.2.1]; exact (hctors c hc).2⟩)
        (fun sh hsh' o ho e n hon => (hsh sh hsh' o ho e n hon).trans_le hle02)
        (fun v hv => (hpars1 v (by simpa [alloc.vec.Vec.deref] using hv)).trans_le hle12)
        hmot2 leg2 mpRun
      have p03 := p02.trans p3
      cases r3 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        cases Result.ok_injective hret; exact ⟨fun _ _ => p03, leg3⟩
      | Ok _ =>
        obtain ⟨⟨_, _⟩, _, dRun, run⟩ := body_bind_ok run
        obtain ⟨_, cutD⟩ := body_prefix _ _ dRun
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        cases Result.ok_injective hret
        exact ⟨fun _ h => (by cases h), allReplies_suffix (cutD ▸ leg3)⟩

/-! ### Stage 5: `recursor_rules_preserve_types` -/

private theorem checker_telescope_whnf_fields_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.whnf_fields.closure}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0 ck e cl).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ fs ret, r = .Ok (fs, ret) → ret.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.telescope.i2205706723.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i444183.LeapRefinement.Host.Twin.Bodies.L026_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.whnf_fields.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → p.2.2.2.val < termLen p.1.en.t.scope →
      (∀ v ∈ p.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en ∧
        ∀ fs ret, o.1 = .Ok (fs, ret) → ret.val < termLen o.2.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e)
    q (r, ck') rest run wf hp mode hints he (fun _ h => nomatch h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hbody0 hvals0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ fs ret, o.1 = .Ok (fs, ret) → ret.val < termLen o.2.en.t.scope) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun sc hsc => ?_
  have hscEq : sc = c0.en.t.scope := (Result.ok_injective hsc).symm
  subst hscEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c0.en.t.scope body0 = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wf0.storeWF.packed.base wf0.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv
  case' Pi a b =>
    have ⟨_, ha, hb⟩ := view_node_pi_bounds hp0.terms hnv
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
        r.1.val < termLen r.2.scope)
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, hdom, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 ha
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨⟨p1, hdom⟩, leg1⟩) fun ⟨dom, t1⟩ ⟨p1, hdom⟩ => ?_
    dsimp only at p1 hdom
    refine TwinPhys.bind (Q := fun cbOut => CheckerTwinPhysPost rows c0.en cbOut.1.2.en ∧
        ∀ v, cbOut.1.1 = .Ok (some v) → v.val < termLen cbOut.1.2.en.t.scope)
      (TwinPhys.bind (Q := fun cbOut => CheckerTwinPhysPost rows c0.en cbOut.2.1.en ∧
          ∀ v, cbOut.1 = .Ok (some v) → v.val < termLen cbOut.2.1.en.t.scope)
        (TwinPhys.ofBody fun q cbOut rest cbRun leg => by
          rw [Twin.Body.Kernel.inductive.whnf_fields.closure.Insts.CoreOpsFunctionFnMutTupleMut1CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at cbRun
          obtain ⟨⟨a1, ck1⟩, _, uRun, cbRun⟩ := body_bind_ok cbRun
          obtain ⟨p2, ha2, leg2⟩ := inductive_unannotated_twin_phys (rows := rows)
            (ck := { c0 with en := { c0.en with t := t1 } }) p1.term.wf p1.phys.1 p1.term.mode hdom leg uRun
          obtain ⟨⟨x, ck2⟩, _, locRun, cbRun⟩ := body_bind_ok cbRun
          obtain ⟨p3, hx, leg3⟩ := checker_local_twin_phys (rows := rows)
            p2.term.wf p2.phys.1 p2.term.mode ha2 (fun _ h => by cases h) leg2 locRun
          obtain ⟨hret, rfl⟩ := body_lift_ok cbRun
          cases Result.ok_injective hret
          exact ⟨⟨(p1.trans p2).trans p3, fun v hv => by cases hv; exact hx⟩, leg3⟩)
        fun ⟨_, _, _⟩ hcb => TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hcb)
      fun ⟨⟨r1, c1⟩, nxt1⟩ ⟨p12, hok1⟩ => ?_
    have hle12 := p12.termLen_le hp0
    have hvals2 : ∀ v ∈ vals0.val, v.val < termLen c1.en.t.scope := fun v hv => (hvals0 v hv).trans_le hle12
    cases r1 with
    | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨p12, fun _ _ h => (by cases h)⟩
    | Ok opt =>
      cases opt with
      | none =>
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c1.en with t := r.2 } ∧
            r.1.val < termLen r.2.scope)
          (TwinPhys.ofBody fun q r rest s2Run leg => by
            obtain ⟨p3, hret, leg3⟩ := terms_subst_many_twin_phys (rows := rows)
              p12.term.wf p12.phys.1 p12.term.mode (hbody0.trans_le hle12)
              (by simpa [alloc.vec.Vec.deref] using hvals2) leg s2Run
            exact ⟨⟨p12.trans p3, hret⟩, leg3⟩) fun ⟨_, _⟩ ⟨p123, hret⟩ => ?_
        exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨p123, fun _ _ h => by cases h; exact hret⟩
      | some v =>
        refine TwinPhys.lift_bind fun vals1 hpush => ?_
        have hvals3 : ∀ z ∈ vals1.val, z.val < termLen c1.en.t.scope := fun z hz => by
          rcases vec_push_mem hpush z hz with hz' | rfl
          · exact hvals2 z hz'
          · exact hok1 z rfl
        refine TwinPhys.call fun q w mid hspec leg => ?_
        obtain ⟨⟨pTail, hret⟩, legTail⟩ := hspec p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints0)
          (hb.trans_le hle12) hvals3 leg
        exact ⟨⟨p12.trans pTail, hret⟩, legTail⟩
  all_goals
    dsimp only
    clear * - spec own rows c0 vals0 body0 wf0 hp0 mode0 hints0 hbody0 hvals0
  run_tac shareNonPiGoal
  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
      r.1.val < termLen r.2.scope)
    (TwinPhys.ofBody fun q r rest sRun leg => by
      obtain ⟨p1, hret, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 hbody0
        (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
      exact ⟨⟨p1, hret⟩, leg1⟩) fun ⟨_, _⟩ ⟨p1, hret⟩ => ?_
  exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨p1, fun _ _ h => by cases h; exact hret⟩

private abbrev FieldsStepTwin :=
  Sum (core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
    (check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)

private theorem whnf_fields_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {cty : U32}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hcty : cty.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.whnf_fields ck cty).eval
      (Twin.Body.Kernel.inductive.whnf_fields ck cty).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.whnf_fields.eq_body] at run
  rw [Twin.Body.Kernel.inductive.whnf_fields_loop.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × U32 × alloc.vec.Vec U32 × env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → p.2.1.val < termLen p.1.en.t.scope →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en) start out finish
  refine Body.mutual_spec (spec := spec) _ ?_ ()
    (ck, cty, alloc.vec.Vec.new U32, ck.en.env, ck.en.context) q (r, ck') rest run wf hp mode hints hcty legal
  intro _ ⟨c0, cty0, fs0, ev0, cx0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hcty0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en) _)
    calls hcalls start value finish lrun
  refine TwinPhys.bind (Q := fun r1 => CheckerTwinPhysPost rows c0.en r1.2.en ∧
      ∀ fs rst, r1.1 = .Ok (fs, rst) → rst.val < termLen r1.2.en.t.scope)
    (TwinPhys.ofBody fun q r1 rest telRun leg => by
      obtain ⟨p1, hrst, leg1⟩ := checker_telescope_whnf_fields_twin_phys (rows := rows)
        wf0 hp0 mode0 hints0 hcty0 leg telRun
      exact ⟨⟨p1, hrst⟩, leg1⟩) fun ⟨r1, c1⟩ ⟨p1, hrst1⟩ => ?_
  let sPost : FieldsStepTwin → Prop
    | .inl (_, co) => CheckerTwinPhysPost rows c0.en co.en
    | .inr (co, nxt, _, _, _) => CheckerTwinPhysPost rows c0.en co.en ∧ nxt.val < termLen co.en.t.scope
  refine TwinPhys.bind (Q := sPost) ?_ fun s hs => ?_
  · cases r1 with
    | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact p1
    | Ok p =>
      rcases p with ⟨fs1, rst⟩
      refine TwinPhys.lift_bind fun _ _ => ?_
      refine TwinPhys.bind (Q := fun r2 => CheckerTwinPhysPost rows c0.en r2.2.en)
        (TwinPhys.ofBody fun q r2 rest wRun leg => by
          obtain ⟨p2, leg2⟩ := checker_whnf_twin_phys (rows := rows)
            p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints0) leg wRun
          exact ⟨p1.trans p2, leg2⟩) fun ⟨r2, c2⟩ p12 => ?_
      refine TwinPhys.bind (Q := sPost) ?_ fun s1 hs1 => ?_
      · cases r2 with
        | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact p12
        | Ok val1 =>
          refine TwinPhys.lift_bind fun sc hsc => ?_
          have hscEq : sc = c2.en.t.scope := (Result.ok_injective hsc).symm
          subst hscEq
          refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c2.en.t.scope val1 = .ok nv)
            (TwinPhys.ofBody fun q nv rest vnRun leg => by
              obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
              exact ⟨scope_backend.Storage.view_node_flat_src p12.term.wf.storeWF.packed.base
                p12.term.wf.storeWF.extra.base leg vnRun, allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
          refine TwinPhys.lift fun z hz => ?_
          have hval1 : val1.val < termLen c2.en.t.scope := view_node_bound p12.phys.1.terms hnv
          cases nv
          all_goals
            dsimp only at hz
            rw [bind_ok] at hz
            simp only [↓reduceIte, Bool.false_eq_true] at hz
            cases Result.ok_injective hz
            first | exact ⟨p12, hval1⟩ | exact p12
      · cases s1 with
        | inl _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs1
        | inr _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs1
  · cases s with
    | inl _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hs
    | inr t =>
      rcases t with ⟨co, nxt, _, _, _⟩
      obtain ⟨p2, hnxt⟩ := hs
      refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨pTail, legTail⟩ := hspec p2.term.wf p2.phys.1 p2.term.mode (p2.hints hints0) hnxt leg
      exact ⟨p2.trans pTail, legTail⟩

private theorem checker_telescope_check_rule_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.RecursorApp.check_rule.closure}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (hcl : ∀ v ∈ cl.1.val, v.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0 ck e cl).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ ps ret, r = .Ok (ps, ret) → ret.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.telescope.i3487728966.LeapRefinement.Host.Twin.Bodies.L028_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i2911446506.LeapRefinement.Host.Twin.Bodies.L028_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.RecursorApp.check_rule.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → p.2.2.2.val < termLen p.1.en.t.scope →
      (∀ v ∈ p.2.1.1.val, v.val < termLen p.1.en.t.scope) →
      (∀ v ∈ p.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en ∧
        ∀ ps ret, o.1 = .Ok (ps, ret) → ret.val < termLen o.2.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e)
    q (r, ck') rest run wf hp mode hints he hcl (fun _ h => nomatch h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hbody0 hcl0 hvals0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ ps ret, o.1 = .Ok (ps, ret) → ret.val < termLen o.2.en.t.scope) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun sc hsc => ?_
  have hscEq : sc = c0.en.t.scope := (Result.ok_injective hsc).symm
  subst hscEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c0.en.t.scope body0 = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wf0.storeWF.packed.base wf0.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv
  case' Pi a b =>
    have ⟨_, ha, hb⟩ := view_node_pi_bounds hp0.terms hnv
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
        r.1.val < termLen r.2.scope)
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, hdom, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 ha
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨⟨p1, hdom⟩, leg1⟩) fun ⟨dom, t1⟩ ⟨p1, _⟩ => ?_
    dsimp only at p1
    have hle1 := p1.termLen_le hp0
    have hvals1 : ∀ v ∈ vals0.val, v.val < termLen t1.scope := fun v hv => (hvals0 v hv).trans_le hle1
    refine TwinPhys.lift_bind fun cbOut hcb => ?_
    rcases cbOut with ⟨⟨r1, c1⟩, nxt1⟩
    obtain ⟨x, hx, hcb⟩ := bind_eq_ok hcb
    rcases x with ⟨rx, cx, nxtx⟩
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective hcb)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rcases nxt0 with ⟨args0, lim0⟩
    unfold inductive.RecursorApp.check_rule.closure.Insts.CoreOpsFunctionFnMutTupleMut5CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut at hx
    obtain ⟨short, hcut, hx⟩ := bind_eq_ok hx
    obtain ⟨o, ho, hx⟩ := bind_eq_ok hx
    obtain ⟨o1, ho1, hx⟩ := bind_eq_ok hx
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
    cases o with
    | none =>
      unfold core.option.OptionShared0T.copied at ho1; cases Result.ok_injective ho1
      refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
          r.1.val < termLen r.2.scope)
        (TwinPhys.ofBody fun q r rest s2Run leg => by
          obtain ⟨p2, hty, leg2⟩ := terms_subst_many_twin_phys (rows := rows)
            p1.term.wf p1.phys.1 p1.term.mode (hbody0.trans_le hle1)
            (by simpa [alloc.vec.Vec.deref] using hvals1) leg s2Run
          exact ⟨⟨p1.trans p2, hty⟩, leg2⟩) fun ⟨_, _⟩ ⟨p12, hty⟩ => ?_
      exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨p12, fun _ _ h => by cases h; exact hty⟩
    | some pv =>
      unfold core.option.OptionShared0T.copied at ho1; cases Result.ok_injective ho1
      have hpv : pv.val < termLen t1.scope := by
        have hget : short.val[vals0.len.val]? = some pv := (Layered.Check.core_slice_get_eq ho).symm
        have hmemShort : pv ∈ short.val := List.mem_of_getElem? hget
        have hmemArgs : pv ∈ args0.val := by
          unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice at hcut
          dsimp only at hcut
          unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hcut
          split at hcut
          · cases Result.ok_injective hcut
            rw [Slice.from_val] at hmemShort
            exact List.mem_of_mem_take hmemShort
          · simp at hcut
        exact (hcl0 pv hmemArgs).trans_le hle1
      refine TwinPhys.lift_bind fun vals1 hpush => ?_
      have hvals2 : ∀ z ∈ vals1.val, z.val < termLen t1.scope := fun z hz => by
        rcases vec_push_mem hpush z hz with hz' | rfl
        · exact hvals1 z hz'
        · exact hpv
      refine TwinPhys.call fun q w mid hspec leg => ?_
      obtain ⟨⟨pTail, hty⟩, legTail⟩ := hspec p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints0)
        (hb.trans_le hle1) (fun z hz => (hcl0 z hz).trans_le hle1) hvals2 leg
      exact ⟨⟨p1.trans pTail, hty⟩, legTail⟩
  all_goals
    dsimp only
    clear * - spec own rows c0 vals0 body0 wf0 hp0 mode0 hints0 hbody0 hvals0
  run_tac shareNonPiGoal
  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
      r.1.val < termLen r.2.scope)
    (TwinPhys.ofBody fun q r rest sRun leg => by
      obtain ⟨p1, hty, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 hbody0
        (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
      exact ⟨⟨p1, hty⟩, leg1⟩) fun ⟨_, _⟩ ⟨p1, hty⟩ => ?_
  exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨p1, fun _ _ h => by cases h; exact hty⟩

private theorem check_rule_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {self : inductive.RecursorApp} {ck ck' : check.Checker} {rule : env.Rule}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows)
    (mode : HasRecMode false ck.en) (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hrec : self.name.val < arenaLen ck.en.env.names)
    (hils : ∀ l ∈ self.induct_levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hiargs : ∀ a ∈ self.induct_args.val, a.val < termLen ck.en.t.scope)
    (hrhs : rule.rhs.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.RecursorApp.check_rule self ck rule).eval
      (Twin.Body.Kernel.inductive.RecursorApp.check_rule self ck rule).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.RecursorApp.check_rule.eq_body] at run
  obtain ⟨rGet, _, getRun, run⟩ := body_bind_ok run
  have hget := env.Environment.get_src wf.declsFlat wf.namesWF legal getRun
  obtain ⟨_, cutG⟩ := body_prefix _ _ getRun
  have leg0 := allReplies_suffix (cutG ▸ legal)
  cases rGet with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    cases Result.ok_injective hret; exact ⟨.refl wf hp.terms mode, leg0⟩
  | Ok d =>
    have hfound := (env_get_rows hp.names.envRows rule.ctor d).mp hget
    have hdIn := hh rule.ctor d hfound
    have hdNm := (hp.names.envNames rule.ctor d hfound).1
    dsimp only at run
    generalize hkd : d.kind = kd at run
    cases kd
    case' Constructor induct ctorParams _ =>
      dsimp only at run
      by_cases h1 : induct != self.induct
      · replace run := (body_dite_pos h1).symm.trans run
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨_, _, hret⟩ := bind_eq_ok hret
        cases Result.ok_injective hret; exact ⟨.refl wf hp.terms mode, leg0⟩
      · replace run := (body_dite_neg h1).symm.trans run
        by_cases h2 : Slice.len self.induct_args < ctorParams
        · replace run := (body_dite_pos h2).symm.trans run
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          cases Result.ok_injective hret; exact ⟨.refl wf hp.terms mode, leg0⟩
        · replace run := (body_dite_neg h2).symm.trans run
          obtain ⟨⟨cty, t0⟩, _, instRun, run⟩ := body_bind_ok run
          obtain ⟨p0, hcty, leg1⟩ := terms_instantiate_levels_twin_phys (rows := rows)
            wf hp.terms mode hdIn.1 hils leg0 instRun
          have hle0 := p0.termLen_le hp.terms
          obtain ⟨⟨r1, c1⟩, _, telRun, run⟩ := body_bind_ok run
          obtain ⟨p1, hok1, leg2⟩ := checker_telescope_check_rule_twin_phys (rows := rows)
            (ck := { ck with en := { ck.en with t := t0 } }) p0.term.wf p0.phys.1 p0.term.mode (p0.hints hints)
            hcty (fun a ha => (hiargs a ha).trans_le hle0) leg1 telRun
          have p01 := p0.trans p1
          cases r1 with
          | Err _ =>
            obtain ⟨hret, rfl⟩ := body_lift_ok run
            cases Result.ok_injective hret; exact ⟨p01, leg2⟩
          | Ok p =>
            rcases p with ⟨ps, cty1⟩
            by_cases h3 : alloc.vec.Vec.len ps < ctorParams
            · replace run := (body_dite_pos h3).symm.trans run
              obtain ⟨hret, rfl⟩ := body_lift_ok run
              obtain ⟨_, _, hret⟩ := bind_eq_ok hret
              cases Result.ok_injective hret; exact ⟨p01, leg2⟩
            · replace run := (body_dite_neg h3).symm.trans run
              obtain ⟨⟨r2, c2⟩, _, wfRun, run⟩ := body_bind_ok run
              obtain ⟨p2, leg3⟩ := whnf_fields_twin_phys (rows := rows)
                p01.term.wf p01.phys.1 p01.term.mode (p01.hints hints) (hok1 ps cty1 rfl) leg2 wfRun
              have p02 := p01.trans p2
              cases r2 with
              | Err _ =>
                obtain ⟨hret, rfl⟩ := body_lift_ok run
                cases Result.ok_injective hret; exact ⟨p02, leg3⟩
              | Ok p =>
                rcases p with ⟨fields, cty2⟩
                obtain ⟨⟨_, retargs⟩, _, spRun, run⟩ := body_bind_ok run
                obtain ⟨_, cutS⟩ := body_prefix _ _ spRun
                have leg4 := allReplies_suffix (cutS ▸ leg3)
                obtain ⟨s1, _, run⟩ := body_bind_lift_ok run
                by_cases h4 : Slice.len s1 < ctorParams
                · replace run := (body_dite_pos h4).symm.trans run
                  obtain ⟨hret, rfl⟩ := body_lift_ok run
                  obtain ⟨_, _, hret⟩ := bind_eq_ok hret
                  cases Result.ok_injective hret; exact ⟨p02, leg4⟩
                · replace run := (body_dite_neg h4).symm.trans run
                  have hdNm2 : d.name.val < arenaLen c2.en.env.names := by rw [p02.phys.2.2.1]; exact hdNm
                  obtain ⟨⟨cf, t1⟩, _, c1Run, run⟩ := body_bind_ok run
                  obtain ⟨pC1, hcf, leg5⟩ := terms_constant_twin_phys (rows := rows)
                    p02.term.wf p02.phys.1 p02.term.mode hdNm2 leg4 c1Run
                  have p3 := p02.trans pC1
                  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                  obtain ⟨⟨cv, t2⟩, _, a1Run, run⟩ := body_bind_ok run
                  obtain ⟨pA1, hcv, leg6⟩ := terms_apps_twin_phys (rows := rows)
                    p3.term.wf p3.phys.1 p3.term.mode hcf leg5 a1Run
                  have p4 := p3.trans pA1
                  obtain ⟨⟨cv1, t3⟩, _, a2Run, run⟩ := body_bind_ok run
                  obtain ⟨pA2, _, leg7⟩ := terms_apps_twin_phys (rows := rows)
                    p4.term.wf p4.phys.1 p4.term.mode hcv leg6 a2Run
                  have p5 := p4.trans pA2
                  obtain ⟨⟨rf, t4⟩, _, c2Run, run⟩ := body_bind_ok run
                  obtain ⟨pC2, hrf, leg8⟩ := terms_constant_twin_phys (rows := rows)
                    p5.term.wf p5.phys.1 p5.term.mode (by rw [p5.phys.2.2.1]; exact hrec) leg7 c2Run
                  have p6 := p5.trans pC2
                  obtain ⟨⟨lhs0, t5⟩, _, a3Run, run⟩ := body_bind_ok run
                  obtain ⟨pA3, hlhs0, leg9⟩ := terms_apps_twin_phys (rows := rows)
                    p6.term.wf p6.phys.1 p6.term.mode hrf leg8 a3Run
                  have p7 := p6.trans pA3
                  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                  obtain ⟨⟨lhs1, t6⟩, _, a4Run, run⟩ := body_bind_ok run
                  obtain ⟨pA4, _, leg10⟩ := terms_apps_twin_phys (rows := rows)
                    p7.term.wf p7.phys.1 p7.term.mode hlhs0 leg9 a4Run
                  have p8 := p7.trans pA4
                  obtain ⟨⟨lhs2, t7⟩, _, appRun, run⟩ := body_bind_ok run
                  obtain ⟨pA5, _, leg11⟩ := terms_app_twin_phys (rows := rows)
                    p8.term.wf p8.phys.1 p8.term.mode leg10 appRun
                  have p9 := p8.trans pA5
                  obtain ⟨⟨r3, c3⟩, _, i1Run, run⟩ := body_bind_ok run
                  obtain ⟨pI1, leg12⟩ := checker_infer_twin_phys (rows := rows)
                    (ck := { c2 with en := { c2.en with t := t7 } })
                    p9.term.wf p9.phys.1 p9.term.mode (p9.hints hints) leg11 i1Run
                  have p10 := p9.trans pI1
                  cases r3 with
                  | Err _ =>
                    obtain ⟨hret, rfl⟩ := body_lift_ok run
                    cases Result.ok_injective hret; exact ⟨p10, leg12⟩
                  | Ok _ =>
                    have hrhs10 : rule.rhs.val < termLen c3.en.t.scope := hrhs.trans_le (p10.termLen_le hp.terms)
                    obtain ⟨⟨rhs0, t8⟩, _, a5Run, run⟩ := body_bind_ok run
                    obtain ⟨pR1, hrhs0, leg13⟩ := terms_apps_twin_phys (rows := rows)
                      p10.term.wf p10.phys.1 p10.term.mode hrhs10 leg12 a5Run
                    have p11 := p10.trans pR1
                    obtain ⟨⟨rhs1, t9⟩, _, a6Run, run⟩ := body_bind_ok run
                    obtain ⟨pR2, _, leg14⟩ := terms_apps_twin_phys (rows := rows)
                      p11.term.wf p11.phys.1 p11.term.mode hrhs0 leg13 a6Run
                    have p12 := p11.trans pR2
                    obtain ⟨⟨r4, c4⟩, _, i2Run, run⟩ := body_bind_ok run
                    obtain ⟨pI2, leg15⟩ := checker_infer_twin_phys (rows := rows)
                      (ck := { c3 with en := { c3.en with t := t9 } })
                      p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints) leg14 i2Run
                    have p13 := p12.trans pI2
                    cases r4 with
                    | Err _ =>
                      obtain ⟨hret, rfl⟩ := body_lift_ok run
                      cases Result.ok_injective hret; exact ⟨p13, leg15⟩
                    | Ok _ =>
                      obtain ⟨⟨r5, c5⟩, _, defRun, run⟩ := body_bind_ok run
                      obtain ⟨pD, leg16⟩ := checker_defeq_twin_phys (rows := rows)
                        p13.term.wf p13.phys.1 p13.term.mode (p13.hints hints) leg15 defRun
                      have p14 := p13.trans pD
                      cases r5 with
                      | Err _ =>
                        obtain ⟨hret, rfl⟩ := body_lift_ok run
                        cases Result.ok_injective hret; exact ⟨p14, leg16⟩
                      | Ok okB =>
                        by_cases hokB : okB = true
                        · replace run := (body_dite_pos hokB).symm.trans run
                          obtain ⟨hret, rfl⟩ := body_lift_ok run
                          cases Result.ok_injective hret; exact ⟨p14, leg16⟩
                        · replace run := (body_dite_neg hokB).symm.trans run
                          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
                          obtain ⟨_, _, ixRun, run⟩ := body_bind_ok run
                          obtain ⟨_, cutX⟩ := body_prefix _ _ ixRun
                          obtain ⟨hret, rfl⟩ := body_lift_ok run
                          iterate 5 obtain ⟨_, _, hret⟩ := bind_eq_ok hret
                          cases Result.ok_injective hret
                          exact ⟨p14, allReplies_suffix (cutX ▸ leg16)⟩
    all_goals
      dsimp only at run
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨_, _, hret⟩ := bind_eq_ok hret
      cases Result.ok_injective hret
      exact ⟨.refl wf hp.terms mode, leg0⟩

private theorem checker_telescope_recursor_rules_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e : U32} {cl : inductive.recursor_rules_preserve_types.closure}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (he : e.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0 ck e cl).eval
      (Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0 ck e cl).entry q =
        .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧
      (∀ pre ret, r = .Ok (pre, ret) → ret.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.check.Checker.telescope.i1542469857.LeapRefinement.Host.Twin.Bodies.L030_0.eq_body] at run
  rw [Twin.Body.Kernel.check.Checker.telescope_loop.i1964314269.LeapRefinement.Host.Twin.Bodies.L030_0.eq_body] at run
  let spec (_ : Unit) (p : check.Checker × inductive.recursor_rules_preserve_types.closure × alloc.vec.Vec U32 × U32)
      (start : Cursor pureSignature)
      (out : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.1.en → EngineTermsPhysOK p.1.en → HasRecMode false p.1.en →
      HintBasesUnpacked p.1.en.t.scope.hints → p.2.2.2.val < termLen p.1.en.t.scope →
      (∀ v ∈ p.2.2.1.val, v.val < termLen p.1.en.t.scope) →
      TwinPhys own (fun o => CheckerTwinPhysPost rows p.1.en o.2.en ∧
        ∀ pre ret, o.1 = .Ok (pre, ret) → ret.val < termLen o.2.en.t.scope) start out finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ () (ck, cl, alloc.vec.Vec.new U32, e)
    q (r, ck') rest run wf hp mode hints he (fun _ h => nomatch h) legal
  · exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩
  intro _ ⟨c0, nxt0, vals0, body0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hbody0 hvals0
  refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en o.2.en ∧
    ∀ pre ret, o.1 = .Ok (pre, ret) → ret.val < termLen o.2.en.t.scope) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun sc hsc => ?_
  have hscEq : sc = c0.en.t.scope := (Result.ok_injective hsc).symm
  subst hscEq
  refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c0.en.t.scope body0 = .ok nv)
    (TwinPhys.ofBody fun q nv rest vnRun leg => by
      obtain ⟨_, cut⟩ := body_prefix _ _ vnRun
      exact ⟨scope_backend.Storage.view_node_flat_src wf0.storeWF.packed.base wf0.storeWF.extra.base leg vnRun,
        allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
  cases nv
  case' Pi a b =>
    have ⟨_, ha, hb⟩ := view_node_pi_bounds hp0.terms hnv
    refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
        r.1.val < termLen r.2.scope)
      (TwinPhys.ofBody fun q r rest sRun leg => by
        obtain ⟨p1, hdom, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 ha
          (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
        exact ⟨⟨p1, hdom⟩, leg1⟩) fun ⟨dom, t1⟩ ⟨p1, hdom⟩ => ?_
    dsimp only at p1 hdom
    refine TwinPhys.bind (Q := fun cbOut => CheckerTwinPhysPost rows c0.en cbOut.1.2.en ∧
        ∀ v, cbOut.1.1 = .Ok (some v) → v.val < termLen cbOut.1.2.en.t.scope)
      (TwinPhys.bind (Q := fun cbOut => CheckerTwinPhysPost rows c0.en cbOut.2.1.en ∧
          ∀ v, cbOut.1 = .Ok (some v) → v.val < termLen cbOut.2.1.en.t.scope)
        (TwinPhys.ofBody fun q cbOut rest cbRun leg => by
          rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types.closure.Insts.CoreOpsFunctionFnMutTupleMut2CheckerUsizeU32U32ResultOptionU32ErrorDiagnostic.call_mut.eq_body] at cbRun
          dsimp only at cbRun
          by_cases hlt : vals0.len < nxt0
          · replace cbRun := (body_dite_pos hlt).symm.trans cbRun
            obtain ⟨⟨x, ck1⟩, _, locRun, cbRun⟩ := body_bind_ok cbRun
            obtain ⟨p2, hx, leg2⟩ := checker_local_twin_phys (rows := rows)
              (ck := { c0 with en := { c0.en with t := t1 } }) p1.term.wf p1.phys.1 p1.term.mode hdom (fun _ h => by cases h) leg locRun
            obtain ⟨hret, rfl⟩ := body_lift_ok cbRun
            cases Result.ok_injective hret
            exact ⟨⟨p1.trans p2, fun v hv => by cases hv; exact hx⟩, leg2⟩
          · replace cbRun := (body_dite_neg hlt).symm.trans cbRun
            obtain ⟨hret, rfl⟩ := body_lift_ok cbRun
            cases Result.ok_injective hret
            exact ⟨⟨p1, fun _ h => (by cases h)⟩, leg⟩)
        fun ⟨_, _, _⟩ hcb => TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact hcb)
      fun ⟨⟨r1, c1⟩, nxt1⟩ ⟨p12, hok1⟩ => ?_
    have hle12 := p12.termLen_le hp0
    have hvals2 : ∀ v ∈ vals0.val, v.val < termLen c1.en.t.scope := fun v hv => (hvals0 v hv).trans_le hle12
    cases r1 with
    | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨p12, fun _ _ h => (by cases h)⟩
    | Ok opt =>
      cases opt with
      | none =>
        refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c1.en with t := r.2 } ∧
            r.1.val < termLen r.2.scope)
          (TwinPhys.ofBody fun q r rest s2Run leg => by
            obtain ⟨p3, hret, leg3⟩ := terms_subst_many_twin_phys (rows := rows)
              p12.term.wf p12.phys.1 p12.term.mode (hbody0.trans_le hle12)
              (by simpa [alloc.vec.Vec.deref] using hvals2) leg s2Run
            exact ⟨⟨p12.trans p3, hret⟩, leg3⟩) fun ⟨_, _⟩ ⟨p123, hret⟩ => ?_
        exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨p123, fun _ _ h => by cases h; exact hret⟩
      | some v =>
        refine TwinPhys.lift_bind fun vals1 hpush => ?_
        have hvals3 : ∀ z ∈ vals1.val, z.val < termLen c1.en.t.scope := fun z hz => by
          rcases vec_push_mem hpush z hz with hz' | rfl
          · exact hvals2 z hz'
          · exact hok1 z rfl
        refine TwinPhys.call fun q w mid hspec leg => ?_
        obtain ⟨⟨pTail, hret⟩, legTail⟩ := hspec p12.term.wf p12.phys.1 p12.term.mode (p12.hints hints0)
          (hb.trans_le hle12) hvals3 leg
        exact ⟨⟨p12.trans pTail, hret⟩, legTail⟩
  all_goals
    dsimp only
    clear * - spec own rows c0 vals0 body0 wf0 hp0 mode0 hints0 hbody0 hvals0
  run_tac shareNonPiGoal
  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en { c0.en with t := r.2 } ∧
      r.1.val < termLen r.2.scope)
    (TwinPhys.ofBody fun q r rest sRun leg => by
      obtain ⟨p1, hret, leg1⟩ := terms_subst_many_twin_phys (rows := rows) wf0 hp0 mode0 hbody0
        (by simpa [alloc.vec.Vec.deref] using hvals0) leg sRun
      exact ⟨⟨p1, hret⟩, leg1⟩) fun ⟨_, _⟩ ⟨p1, hret⟩ => ?_
  exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨p1, fun _ _ h => by cases h; exact hret⟩

private def rulesOutChecker :
    Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker) → check.Checker :=
  Sum.elim id Prod.snd

private theorem recursor_rules_preserve_types_twin_phys {own : Option InputId} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EnginePhysOK rows ck.en) (hh : EnvHandlesIn ck.en.t rows)
    (mode : HasRecMode false ck.en) (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hd : DeclHandlesIn ck.en.t d ∧ DeclNamesIn (arenaLen ck.en.env.names) d)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.recursor_rules_preserve_types ck d).eval
      (Twin.Body.Kernel.inductive.recursor_rules_preserve_types ck d).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rows ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types.eq_body] at run
  generalize hkd : d.kind = kd at run
  cases kd
  case' Recursor params indices motives minors rules k elim =>
    dsimp only at run
    have hps : ∀ p ∈ (alloc.vec.Vec.deref d.params).val, p.val < arenaLen ck.en.env.names :=
      fun p hp' => hd.2.2.1 p (by simpa [alloc.vec.Vec.deref] using hp')
    obtain ⟨⟨us, t0⟩, _, plRun, run⟩ := body_bind_ok run
    obtain ⟨p0, _, leg0⟩ := terms_param_levels_twin_phys (rows := rows) wf hp.terms mode hp.names.tNames hps legal plRun
    obtain ⟨⟨r1, c1⟩, _, isRun, run⟩ := body_bind_ok run
    obtain ⟨p1, leg1⟩ := checker_infer_sort_twin_phys (rows := rows)
      (ck := { ck with en := { ck.en with t := t0 } }) p0.term.wf p0.phys.1 p0.term.mode (p0.hints hints) leg0 isRun
    have p01 := p0.trans p1
    cases r1 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      cases Result.ok_injective hret; exact ⟨p01, leg1⟩
    | Ok _ =>
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨_, _, run⟩ := body_bind_lift_ok run
      obtain ⟨ld, _, run⟩ := body_bind_lift_ok run
      obtain ⟨⟨r2, c2⟩, _, telRun, run⟩ := body_bind_ok run
      obtain ⟨p2, hok2, leg2⟩ := checker_telescope_recursor_rules_twin_phys (rows := rows)
        p01.term.wf p01.phys.1 p01.term.mode (p01.hints hints) (hd.1.1.trans_le (p01.termLen_le hp.terms)) leg1 telRun
      have p02 := p01.trans p2
      cases r2 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        cases Result.ok_injective hret; exact ⟨p02, leg2⟩
      | Ok p =>
        rcases p with ⟨pre, rst⟩
        by_cases hlt : pre.len < ld
        · replace run := (body_dite_pos hlt).symm.trans run
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          cases Result.ok_injective hret; exact ⟨p02, leg2⟩
        · replace run := (body_dite_neg hlt).symm.trans run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨_, _, run⟩ := body_bind_lift_ok run
          obtain ⟨trimmed, _, run⟩ := body_bind_lift_ok run
          obtain ⟨⟨r3, c3⟩, _, piRun, run⟩ := body_bind_ok run
          obtain ⟨p3, hok3, leg3⟩ := checker_pi_twin_phys (rows := rows)
            p02.term.wf p02.phys.1 p02.term.mode (p02.hints hints) leg2 piRun
          have p03 := p02.trans p3
          cases r3 with
          | Err _ =>
            obtain ⟨hret, rfl⟩ := body_lift_ok run
            cases Result.ok_injective hret; exact ⟨p03, leg3⟩
          | Ok tri =>
            rcases tri with ⟨bd, majorTy, body⟩
            have hmajTy := (hok3 bd majorTy body rfl).2.1
            obtain ⟨⟨majorFn, majorArgs⟩, _, spRun, run⟩ := body_bind_ok run
            have hsp := term.Terms.spine_src p03.term.wf.storeWF.packed.base p03.term.wf.storeWF.extra.base leg3 spRun
            obtain ⟨_, cutS⟩ := body_prefix _ _ spRun
            have leg4 := allReplies_suffix (cutS ▸ leg3)
            obtain ⟨sc, hsc, run⟩ := body_bind_lift_ok run
            change Result.ok c3.en.t.scope = Result.ok sc at hsc; cases Result.ok_injective hsc
            obtain ⟨nv, _, vnRun, run⟩ := body_bind_ok run
            have hvn := scope_backend.Storage.view_node_flat_src p03.term.wf.storeWF.packed.base
              p03.term.wf.storeWF.extra.base leg4 vnRun
            obtain ⟨_, cutV⟩ := body_prefix _ _ vnRun
            have leg5 := allReplies_suffix (cutV ▸ leg4)
            cases nv
            case' Const majorName empty =>
              obtain ⟨raw, hraw⟩ := p03.phys.1.terms.store.terms.decodes majorTy hmajTy
              obtain ⟨argsOK, headRead, argsRead⟩ :=
                terms_spine_spec p03.phys.1.terms.store.terms.store.packed p03.phys.1.terms.store.terms.store.extra hraw hsp
              obtain ⟨node, atHead⟩ := rawTermDenotes_cell headRead
              obtain ⟨packed, ls, levels, packedAt, readLevels, someLevels, hnode, isEmpty⟩ :=
                view_node_cell p03.phys.1.terms.store.terms.store.packed p03.phys.1.terms.store.terms.store.extra hvn atHead
              obtain ⟨cls, midC, clsRun, run⟩ := body_bind_ok run
              have ⟨hclsEq, leg6⟩ : cls.data.val = ls ∧ AllReplies (LegalReply pureClosures own) midC := by
                by_cases hemp : empty = true
                · replace clsRun := (body_dite_pos hemp).symm.trans clsRun
                  obtain ⟨hret, rfl⟩ := body_lift_ok clsRun
                  unfold smallvec.SmallVec.new at hret; cases Result.ok_injective hret
                  exact ⟨by rw [isEmpty hemp]; rfl, leg5⟩
                · replace clsRun := (body_dite_neg hemp).symm.trans clsRun
                  obtain ⟨sc1, hsc1, clsRun⟩ := body_bind_lift_ok clsRun
                  change Result.ok c3.en.t.scope = Result.ok sc1 at hsc1; cases Result.ok_injective hsc1
                  have hca := scope_backend.Storage.const_universe_args_src p03.term.wf.storeWF.packed
                    p03.term.wf.storeWF.level_args leg5 clsRun
                  obtain ⟨_, cutC⟩ := body_prefix _ _ clsRun
                  unfold scope_backend.Storage.const_universe_args at hca
                  simp only [lift, bind_ok] at hca
                  obtain ⟨packed', load, hca⟩ := bind_eq_ok hca
                  have hat := p03.phys.1.terms.store.terms.store.packed.arenaCell_of_packed_uncached load
                  rw [cast_usize_val, packedAt] at hat; cases hat
                  exact ⟨const_universe_args_spec p03.phys.1.terms.store.terms.store.level_args
                    p03.phys.1.terms.store.terms.store.levelArgsBound readLevels hca, allReplies_suffix (cutC ▸ leg5)⟩
              obtain ⟨clsSlice, hclsD, run⟩ := body_bind_lift_ok run
              obtain ⟨argSlice, hargD, run⟩ := body_bind_lift_ok run
              obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
              have hclsSliceEq : clsSlice.val = UniverseArgs.toList levels := by
                unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hclsD
                cases Result.ok_injective hclsD
                exact hclsEq.trans (universeArgsOfList_toList someLevels).symm
              have hargSliceEq := args_deref argsOK hargD
              have hils3 : ∀ l ∈ clsSlice.val, l.val < arenaLen c3.en.t.u.levels := fun l hl => by
                have h := p03.phys.1.terms.store.terms.levelsIn _ _ atHead
                rw [hnode] at h
                exact h l (by rwa [← hclsSliceEq])
              have hiargs3 : ∀ a ∈ argSlice.val, a.val < termLen c3.en.t.scope := fun a ha => by
                rw [hargSliceEq] at ha
                obtain ⟨_, _, den⟩ := List.Forall₂.mem_left argsRead ha
                exact rawTermDenotes_lt p03.phys.1.terms.store.terms.store den
              have hrules0 : ∀ rule ∈ sliceRest it0, rule.rhs.val < termLen c3.en.t.scope := by
                unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
                  core.slice.Slice.iter at hit0
                cases Result.ok_injective hit0
                intro rule hrule
                have hrule' : rule ∈ rules.val := by
                  have hrEq : rules.slice.val = rules.val := rfl
                  simpa [sliceRest, hrEq] using hrule
                have hdRules : ∀ r ∈ rules.val, r.rhs.val < termLen ck.en.t.scope := by
                  have h := hd.1.2; rw [hkd] at h; exact h
                exact (hdRules rule hrule').trans_le (p03.termLen_le hp.terms)
              obtain ⟨sOut, midL, lpRun, run⟩ := body_bind_ok run
              have hlp : CheckerTwinPhysPost rows c3.en (rulesOutChecker sOut).en ∧
                  AllReplies (LegalReply pureClosures own) midL := by
                rw [Twin.Body.Kernel.inductive.recursor_rules_preserve_types_loop.eq_body] at lpRun
                let spec (_ : Unit) (p : core.slice.iter.Iter env.Rule × check.Checker × inductive.RecursorApp)
                    (start : Cursor pureSignature)
                    (out : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker))
                    (finish : Cursor pureSignature) : Prop :=
                  EvalTransferWF p.2.1.en → EnginePhysOK rows p.2.1.en → EnvHandlesIn p.2.1.en.t rows →
                    HasRecMode false p.2.1.en → HintBasesUnpacked p.2.1.en.t.scope.hints →
                    p.2.2.name.val < arenaLen p.2.1.en.env.names →
                    (∀ l ∈ p.2.2.induct_levels.val, l.val < arenaLen p.2.1.en.t.u.levels) →
                    (∀ a ∈ p.2.2.induct_args.val, a.val < termLen p.2.1.en.t.scope) →
                    (∀ rule ∈ sliceRest p.1, rule.rhs.val < termLen p.2.1.en.t.scope) →
                    TwinPhys own (fun o => CheckerTwinPhysPost rows p.2.1.en (rulesOutChecker o).en) start out finish
                have hh3 : EnvHandlesIn c3.en.t rows :=
                  fun n d0 hd0 => declHandlesIn_of_prefix (hh n d0 hd0) hp.terms.terms p03.phys.1.terms p03.phys.2.1
                refine Body.mutual_spec (spec := spec) _ ?_ () (it0, c3, _)
                  _ sOut _ lpRun p03.term.wf ⟨p03.phys.1, p03.phys.2.2.2.2 hp.names⟩ hh3 p03.term.mode
                  (p03.hints hints) (by rw [p03.phys.2.2.1]; exact hd.2.1) hils3 hiargs3 hrules0 leg6
                intro _ ⟨it, c0, ra0⟩ calls hcalls start value finish lrun wf0 hp0 hh0 mode0 hints0 hrec0 hils0 hiargs0 hrem0
                refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rows c0.en (rulesOutChecker o).en) _)
                  calls hcalls start value finish lrun
                refine TwinPhys.lift_bind fun x hx => ?_
                rcases x with ⟨o, it1⟩
                obtain ⟨ho, hrest1⟩ := slice_next_rest hx
                cases o with
                | none => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact .refl wf0 hp0.terms mode0
                | some rule =>
                  have hrhs0 : rule.rhs.val < termLen c0.en.t.scope := by
                    cases hr : sliceRest it with
                    | nil => rw [hr] at ho; simp at ho
                    | cons y ys =>
                      rw [hr] at ho; simp at ho; subst ho
                      exact hrem0 rule (by rw [hr]; exact List.mem_cons_self ..)
                  have hrem1 : ∀ rl ∈ sliceRest it1, rl.rhs.val < termLen c0.en.t.scope :=
                    fun rl hrl => hrem0 rl (sliceRest_tail_mem hrest1 hrl)
                  refine TwinPhys.bind (Q := fun r => CheckerTwinPhysPost rows c0.en r.2.en)
                    (TwinPhys.ofBody fun q r rest crRun leg =>
                      check_rule_twin_phys wf0 hp0 hh0 mode0 hints0 hrec0 hils0 hiargs0 hrhs0 leg crRun)
                    fun ⟨rC, cNext⟩ pC => ?_
                  cases rC with
                  | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact pC
                  | Ok _ =>
                    have hleC := pC.termLen_le hp0.terms
                    have hlelC := (terms_prefix_lens hp0.terms.terms pC.phys.1.terms pC.phys.2.1).2
                    have hhN : EnvHandlesIn cNext.en.t rows :=
                      fun n d0 hd0 => declHandlesIn_of_prefix (hh0 n d0 hd0) hp0.terms.terms pC.phys.1.terms pC.phys.2.1
                    refine TwinPhys.call fun q w mid hspec leg => ?_
                    obtain ⟨pTail, legTail⟩ := hspec pC.term.wf ⟨pC.phys.1, pC.phys.2.2.2.2 hp0.names⟩ hhN
                      pC.term.mode (pC.hints hints0) (by rw [pC.phys.2.2.1]; exact hrec0)
                      (fun l hl => (hils0 l hl).trans_le hlelC) (fun a ha => (hiargs0 a ha).trans_le hleC)
                      (fun rl hrl => (hrem1 rl hrl).trans_le hleC) leg
                    exact ⟨pC.trans pTail, legTail⟩
              obtain ⟨pL, leg7⟩ := hlp
              obtain ⟨hret, rfl⟩ := body_lift_ok run
              cases sOut with
              | inl _ => cases Result.ok_injective hret; exact ⟨p03.trans pL, leg7⟩
              | inr _ => cases Result.ok_injective hret; exact ⟨p03.trans pL, leg7⟩
            all_goals
              dsimp only at run
              obtain ⟨hret, rfl⟩ := body_lift_ok run
              obtain ⟨_, _, hret⟩ := bind_eq_ok hret
              cases Result.ok_injective hret
              exact ⟨p03, leg5⟩
  all_goals
    dsimp only at run
    exact absurd (body_lift_ok run).1 (by simp)

/-! ### During-save physical state and non-polling transitions for `generate_auxiliary` -/

section SaveGen

open Layered.Session Layered.Sim

private structure SaveGenState (s₀ s : parse.Input) (saved : env.SavedDecls) (g : RepGhost)
    (s₁ : parse.Input) (rowsIn rowsMid : U32 → Option env.Decl) (cur : parse.Input) (checks : nbe.Store) : Prop where
  arenas₀ : ArenasExtend s₀ cur
  arenas₁ : ArenasExtend s₁ cur
  store : RepStoreCoreDuringSave s saved cur rowsMid
  forward : ∀ n d, rowsIn n = some d → rowsMid n = some d
  packed : BlockPackedFrame s₀ cur
  caches : RepCachesFailed cur
  frame : BlockFrame s₀ cur
  outer : OuterMarksUntouched s₁ cur
  journal : EnvJournaledDuringSave s saved g cur.env
  views : BlockViewReads cur
  nameMapTotal : NameMapTotal cur.env
  spellingRoute : SpellingRouteTotal cur
  context : ContextWellFormed cur
  ctxNames : ContextNamesIn cur.context cur.env.names
  checksPhys : StorePhysOK checks cur.t.scope cur.env.names
  storeLevels : ArenaWF checks.u.levels
  storeMap : Layered.Nbe.LevelMapFlatOK checks.u

private theorem SaveGenState.toStageCore {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks) :
    BlockStageCoreDuringSave s₀ s saved g s₁ rowsMid cur checks :=
  ⟨h.arenas₀, h.arenas₁, repStoreCoreDuringSave_iff_in.mp h.store, h.packed, h.caches, h.frame,
   h.outer, h.journal, h.views, h.nameMapTotal, h.spellingRoute, h.context, h.ctxNames, h.checksPhys⟩

private theorem SaveGenState.toFail {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks) :
    NeutralFailCoreDuringSave s₀ s saved g s₁ cur ∧
      StorePhysOK checks cur.t.scope cur.env.names ∧
      (∀ n d, rowsIn n = some d → lookupDeclInMap cur.env.decls n = .ok (some d)) :=
  ⟨⟨h.arenas₀, h.arenas₁, ⟨rowsMid, repStoreCoreDuringSave_iff_in.mp h.store⟩,
    h.packed, h.caches, h.frame, h.outer, h.journal⟩,
   h.checksPhys,
   fun n d hd => (h.store.envRows.map n).trans (congrArg Result.ok (h.forward n d hd))⟩

private theorem SaveGenState.termsFlat {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks) :
    TermsFlatWF cur.t :=
  ⟨h.store.terms.store.terms.store, h.store.terms.levels.mem⟩

private theorem SaveGenState.of_open_save {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {ds : List env.Decl} {checks : nbe.Store} {reply : DeclMapReply}
    {saved : env.SavedDecls} {ev : env.Environment}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (hreply : ArcReplyOK s.env.decls reply)
    (hsave : saveDeclsReply s.env reply = .ok (saved, ev))
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u) :
    let entry := { s with env := ev, transaction_failed := true }
    SavedDeclsActive s saved entry ∧
      SaveGenState s₀ s saved g entry (rowsAfter g.rows ds) (rowsAfter g.rows ds) entry checks := by
  obtain ⟨hact, hcore, -⟩ := hstage.open_save hreply hsave
  exact ⟨hact, ⟨hcore.arenas₀, hcore.arenas₁, repStoreCoreDuringSave_iff_in.mpr hcore.store,
    fun _ _ h => h, hcore.packed, hcore.caches, hcore.frame, hcore.outer, hcore.journal,
    hcore.views, hcore.nameMapTotal, hcore.spellingRoute, hcore.context, hcore.contextNames,
    hcore.checksPhys, storeLevels, storeMap⟩⟩

private theorem SaveGenState.of_terms_growth {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {t : term.Terms}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (terms : TermsPhysOK t) (names : TermNamesIn t cur.env.names)
    (pre : TermsPrefix cur.t t) (backing : TermsBackingKept cur.t t)
    (bases : Layered.Session.TermsFlatBasesKept cur.t t) (utf8 : StrsUtf8 cur.t → StrsUtf8 t)
    (checksPhys' : StorePhysOK checks' t.scope cur.env.names)
    (storeLevels' : ArenaWF checks'.u.levels) (storeMap' : Layered.Nbe.LevelMapFlatOK checks'.u) :
    SaveGenState s₀ s saved g s₁ rowsIn rowsMid { cur with t } checks' ∧
      ArenasExtend cur { cur with t } := by
  have grow := arenasExtend_terms_of_prefix (s := cur) h.store.terms terms pre
  have packed := BlockPackedFrame.of_terms_growth (s := cur) h.store.terms terms pre backing bases utf8
  have baseHolder' : HolderOK t cur.env cur.base_verdicts.1 cur.base_verdicts.2 :=
    h.caches.baseHolder.grow grow.2.2.1 grow.2.2.2.1
      (IndexExtends.of_extends grow.2.2.2.2.2) (IndexExtends.of_extends grow.2.2.2.2.1)
      (fun _ _ hr => ⟨_, hr, .refl _⟩)
  exact ⟨⟨h.arenas₀.trans grow, h.arenas₁.trans grow,
    h.store.of_terms_growth terms names pre backing bases.2.2.2.2.2.2.2.2,
    h.forward, h.packed.trans packed, ⟨baseHolder', h.caches.constant⟩, h.frame, h.outer,
    h.journal, ⟨h.views.closures⟩, h.nameMapTotal, h.spellingRoute, h.context,
    h.ctxNames, checksPhys', storeLevels', storeMap'⟩, grow⟩

private theorem SaveGenState.of_param_levels {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    {ps : Slice U32} {ls : alloc.vec.Vec U32} {t' : term.Terms}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hpl : term.Terms.param_levels cur.t ps = .ok (ls, t')) :
    SaveGenState s₀ s saved g s₁ rowsIn rowsMid { cur with t := t' } checks ∧
      ArenasExtend cur { cur with t := t' } ∧
      ∀ l ∈ ls.val, l.val < arenaLen t'.u.levels := by
  obtain ⟨ht', htn', hpre, hls⟩ := terms_param_levels_frame h.store.terms h.store.termNames hps hpl
  have hback := termsParamLevelsFrame checkerBackingFrame hpl
  have hbases : Layered.Session.TermsFlatBasesKept cur.t t' := termsParamLevelsPackedBacking hpl
  have hscope : t'.scope = cur.t.scope := by
    unfold term.Terms.param_levels at hpl
    obtain ⟨⟨_, _⟩, _, hpl⟩ := bind_eq_ok hpl
    cases Result.ok_injective hpl; rfl
  have hutf8 : StrsUtf8 cur.t → StrsUtf8 t' := fun old i v r => old i v (by rwa [hscope] at r)
  have hchk' : StorePhysOK checks t'.scope cur.env.names := by rw [hscope]; exact h.checksPhys
  obtain ⟨h', hgrow⟩ := h.of_terms_growth ht' htn' hpre hback hbases hutf8 hchk' h.storeLevels h.storeMap
  exact ⟨h', hgrow, hls⟩

private theorem SaveGenState.of_checker_twin_phys {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {ck ck' : check.Checker} {t' : term.Terms}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (ht : ck.en.t = cur.t) (hev : ck.en.env = cur.env)
    (hnames0 : EngineNamesOK rowsMid ck.en)
    (hpost : CheckerTwinPhysPost rowsMid ck.en ck'.en)
    (hinto : ck'.into_parts = .ok (t', checks')) :
    SaveGenState s₀ s saved g s₁ rowsIn rowsMid { cur with t := t' } checks' ∧
      ArenasExtend cur { cur with t := t' } ∧
      t' = ck'.en.t ∧ checks' = ck'.en.s := by
  unfold check.Checker.into_parts at hinto
  cases Result.ok_injective hinto
  have hev' : ck'.en.env = cur.env := hpost.phys.2.2.1.trans hev
  have hnames := hpost.phys.2.2.2.2 hnames0
  have htn : TermNamesIn ck'.en.t cur.env.names := by rw [← hev']; exact hnames.tNames
  have hchk' : StorePhysOK ck'.en.s ck'.en.t.scope cur.env.names :=
    ⟨hpost.phys.1.storeTerms, by rw [← hev']; exact hnames.storeNames⟩
  obtain ⟨h', hgrow⟩ := h.of_terms_growth hpost.phys.1.terms htn (ht ▸ hpost.phys.2.1)
    (ht ▸ hpost.term.backing) (ht ▸ hpost.term.kept) (ht ▸ hpost.utf8)
    hchk' hpost.term.wf.storeLevelsWF hpost.term.wf.storeLevelMapFlat
  exact ⟨h', hgrow, rfl, rfl⟩

private theorem save_stage_store_step {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks st stRem : nbe.Store}
    {own : Option InputId} {q mid : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (stRun : (Twin.Body.Kernel.parse.Input.stage_store cur checks (alloc.sync.Arc.deref cur.context)).eval
      (Twin.Body.Kernel.parse.Input.stage_store cur checks (alloc.sync.Arc.deref cur.context)).entry q =
        .ok ((st, stRem), mid)) :
    parse.Input.stage_store cur checks (alloc.sync.Arc.deref cur.context) = .ok (st, stRem) ∧
      StorePhysOK st cur.t.scope cur.env.names ∧
      ArenaWF st.u.levels ∧ Layered.Nbe.LevelMapFlatOK st.u ∧
      AllReplies (LegalReply pureClosures own) mid := by
  have hst := stage_store_replayP legal stRun
  obtain ⟨selected, -, hsel, hshape⟩ := Layered.Check.stage_store_fields hst
  have hs := storePhysOK_for_context h.checksPhys hsel
  have hphys : StorePhysOK st cur.t.scope cur.env.names := by
    rw [hshape]
    exact ⟨⟨hs.1.1, hs.1.2⟩, ⟨hs.2.1, hs.2.2⟩⟩
  obtain ⟨hL, hM⟩ := stage_store_universes h.storeLevels h.storeMap hst
  obtain ⟨_, cut⟩ := body_prefix _ _ stRun
  exact ⟨hst, hphys, hL, hM, allReplies_suffix (cut ▸ legal)⟩

private theorem save_take_terms_step {own : Option InputId} {t t1 rep : term.Terms}
    {q mid : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureClosures own) q)
    (tRun : (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun r =>
        Body.lift (Result.ok (t, r))).eval
      (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun r =>
        Body.lift (Result.ok (t, r))).entry q = .ok ((t1, rep), mid)) :
    t1 = t ∧ AllReplies (LegalReply pureClosures own) mid := by
  obtain ⟨r0, _, defRun, tail⟩ := body_bind_ok tRun
  obtain ⟨hret, rfl⟩ := body_lift_ok tail
  obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective hret)
  obtain ⟨_, cut⟩ := body_prefix _ _ defRun
  exact ⟨h1.symm, allReplies_suffix (cut ▸ legal)⟩

private theorem save_checker_with_safety_entry {cfg : limits.Config} {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks st : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {own : Option InputId} {q mid : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hstPhys : StorePhysOK st cur.t.scope cur.env.names)
    (hstL : ArenaWF st.u.levels) (hstM : Layered.Nbe.LevelMapFlatOK st.u)
    (hpar : ∀ p ∈ params.val, p.val < arenaLen cur.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ckRun : (Twin.Body.Kernel.check.Checker.with_safety cfg cur.t cur.env (alloc.sync.Arc.deref cur.context)
        st params unsafe_).eval
      (Twin.Body.Kernel.check.Checker.with_safety cfg cur.t cur.env (alloc.sync.Arc.deref cur.context)
        st params unsafe_).entry q = .ok (ck, mid)) :
    EvalTransferWF ck.en ∧ EnginePhysOK rowsMid ck.en ∧ EnvHandlesIn ck.en.t rowsMid ∧
      HasRecMode false ck.en ∧ HintBasesUnpacked ck.en.t.scope.hints ∧
      ck.en.t = cur.t ∧ ck.en.env = cur.env ∧ AllReplies (LegalReply pureClosures own) mid := by
  obtain ⟨tok, hsrc, hwf, hrec⟩ := checker_with_safety_entry h.termsFlat h.store.levelMap h.store.keys.tables.1
    h.store.declMap h.store.nameMap hstL hstM legal ckRun
  have hsrc0 := hsrc
  unfold check.Checker.with_safety at hsrc0
  obtain ⟨selected, hnl, hsrc0⟩ := bind_eq_ok hsrc0
  obtain ⟨en, hnew, hsrc0⟩ := bind_eq_ok hsrc0
  have heq : { en := en, gadgets := none } = withTokenChecker tok ck := Result.ok_injective hsrc0
  have hst' : StorePhysOK selected cur.t.scope cur.env.names := by
    unfold nbe.Store.new_local_context at hnl
    iterate 3 obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
    cases Result.ok_injective hnl
    exact ⟨⟨hstPhys.termsIn.1, hstPhys.termsIn.2⟩, ⟨hstPhys.names.lvlNames, hstPhys.names.valNames⟩⟩
  have hphys0 : EnginePhysOK rowsMid en := engine_new_phys_ok h.store.terms h.store.termNames
    h.store.envRows h.store.envNames h.store.keys h.ctxNames hst' hpar (fun _ hc => by cases hc) hnew
  obtain ⟨het0, henv0, -⟩ := engine_new_fields hnew
  have hckEn : en = withToken tok ck.en := congrArg check.Checker.en heq
  have het : ck.en.t = cur.t := by
    have := congrArg nbe.Engine.t hckEn; simpa [withToken] using this.symm.trans het0
  have henv : ck.en.env = cur.env := by
    have := congrArg nbe.Engine.env hckEn; simpa [withToken] using this.symm.trans henv0
  have hphys : EnginePhysOK rowsMid ck.en := by
    rw [hckEn] at hphys0
    exact ⟨⟨hphys0.terms.terms, hphys0.terms.storeTerms, hphys0.terms.locals, hphys0.terms.frozen,
        hphys0.terms.failureExpr⟩,
      ⟨hphys0.names.tNames, hphys0.names.storeNames, hphys0.names.envRows, hphys0.names.envNames,
       hphys0.names.keys, hphys0.names.known, hphys0.names.ctxNames, hphys0.names.params,
       hphys0.names.failureNames⟩⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ ckRun
  exact ⟨hwf, hphys, het.symm ▸ h.store.envHandles, ⟨hrec.2.1, hrec.2.2.1, fun hc => by cases hc⟩,
    het.symm ▸ h.store.hintBasesUnpacked, het, henv, allReplies_suffix (cut ▸ legal)⟩

private theorem engine_phys_of_continuing {cfg : limits.Config} {rows : U32 → Option env.Decl}
    {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {st : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)}
    {tok : limits.CancelToken} {ck : check.Checker}
    (ht : TermsPhysOK t) (htn : TermNamesIn t ev.names)
    (hrows : EnvRows ev rows) (hen : EnvNamesIn rows (arenaLen ev.names))
    (hkeys : NameKeysOK ev) (hctx : ContextNamesIn ctx ev.names)
    (hst : StorePhysOK st t.scope ev.names)
    (hpar : ∀ p ∈ params.val, p.val < arenaLen ev.names)
    (hlocs : ∀ p ∈ locals.val, p.1.val < termLen t.scope ∧ ∀ v, p.2 = some v → v.val < termLen t.scope)
    (hsrc : check.Checker.continuing cfg t ev ctx st params unsafe_ locals lbs = .ok (withTokenChecker tok ck)) :
    EnginePhysOK rows ck.en ∧ ck.en.s.u = st.u := by
  unfold check.Checker.continuing at hsrc
  obtain ⟨en, hnew, hsrc⟩ := bind_eq_ok hsrc
  obtain ⟨en1, hinit, hsrc⟩ := bind_eq_ok hsrc
  have hckEn : { en1 with local_binders := lbs } = withToken tok ck.en :=
    congrArg check.Checker.en (Result.ok_injective hsrc)
  have hinitEq : en1 = { en with locals := locals } := by
    unfold nbe.Engine.initialize_locals at hinit
    obtain ⟨_, _, hinit⟩ := bind_eq_ok hinit
    obtain ⟨_, _, hinit⟩ := bind_eq_ok hinit
    exact (Result.ok_injective hinit).symm
  rw [hinitEq] at hckEn
  have ht1 : ck.en.t = en.t := by have := congrArg nbe.Engine.t hckEn; simpa [withToken] using this.symm
  have hs1 : ck.en.s = en.s := by have := congrArg nbe.Engine.s hckEn; simpa [withToken] using this.symm
  have hlo1 : ck.en.locals = locals := by have := congrArg nbe.Engine.locals hckEn; simpa [withToken] using this.symm
  have hpk1 : ck.en.packed = en.packed := by have := congrArg nbe.Engine.packed hckEn; simpa [withToken] using this.symm
  have hex1 : ck.en.extra = en.extra := by have := congrArg nbe.Engine.extra hckEn; simpa [withToken] using this.symm
  have hfl1 : ck.en.failure = en.failure := by have := congrArg nbe.Engine.failure hckEn; simpa [withToken] using this.symm
  have hev1 : ck.en.env = en.env := by have := congrArg nbe.Engine.env hckEn; simpa [withToken] using this.symm
  have hkn1 : ck.en.known = en.known := by have := congrArg nbe.Engine.known hckEn; simpa [withToken] using this.symm
  have hctx1 : ck.en.context = en.context := by have := congrArg nbe.Engine.context hckEn; simpa [withToken] using this.symm
  have hp1 : ck.en.params = en.params := by have := congrArg nbe.Engine.params hckEn; simpa [withToken] using this.symm
  have hphys0 : EnginePhysOK rows en := engine_new_phys_ok ht htn hrows hen hkeys hctx hst hpar
    (fun _ hc => by cases hc) hnew
  obtain ⟨het0, -, -⟩ := engine_new_fields hnew
  have sameU : ck.en.s.u = st.u := by
    rw [hs1]
    unfold nbe.Engine.new at hnew
    unwind hnew using [store_keep_verdicts_universes]
    all_goals (cases Result.ok_injective hnew; assumption)
  refine ⟨⟨⟨by rw [ht1]; exact hphys0.terms.terms, by rw [hs1, ht1]; exact hphys0.terms.storeTerms,
      by rw [hlo1, ht1, het0]; exact hlocs, by rw [hpk1, hex1, ht1]; exact hphys0.terms.frozen,
      by rw [hfl1, ht1]; exact hphys0.terms.failureExpr⟩,
    ⟨by rw [ht1, hev1]; exact hphys0.names.tNames, by rw [hs1, hev1]; exact hphys0.names.storeNames,
     by rw [hev1]; exact hphys0.names.envRows, by rw [hev1]; exact hphys0.names.envNames,
     by rw [hev1]; exact hphys0.names.keys, by rw [hkn1, hev1]; exact hphys0.names.known,
     by rw [hctx1, hev1]; exact hphys0.names.ctxNames, by rw [hp1, hev1]; exact hphys0.names.params,
     by rw [hfl1, hev1]; exact hphys0.names.failureNames⟩⟩, sameU⟩

private theorem save_checker_continuing_entry {cfg : limits.Config} {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks st : nbe.Store}
    {params : alloc.vec.Vec U32} {unsafe_ : Bool}
    {locals : alloc.vec.Vec (U32 × Option U32)} {lbs : alloc.vec.Vec (U32 × U32)} {ck : check.Checker}
    {own : Option InputId} {q mid : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hstPhys : StorePhysOK st cur.t.scope cur.env.names)
    (hstL : ArenaWF st.u.levels) (hstM : Layered.Nbe.LevelMapFlatOK st.u)
    (hpar : ∀ p ∈ params.val, p.val < arenaLen cur.env.names)
    (hlocs : ∀ p ∈ locals.val, p.1.val < termLen cur.t.scope ∧ ∀ v, p.2 = some v → v.val < termLen cur.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ckRun : (Twin.Body.Kernel.check.Checker.continuing cfg cur.t cur.env (alloc.sync.Arc.deref cur.context)
        st params unsafe_ locals lbs).eval
      (Twin.Body.Kernel.check.Checker.continuing cfg cur.t cur.env (alloc.sync.Arc.deref cur.context)
        st params unsafe_ locals lbs).entry q = .ok (ck, mid)) :
    ∃ tok, check.Checker.continuing cfg cur.t cur.env (alloc.sync.Arc.deref cur.context)
        st params unsafe_ locals lbs = .ok (withTokenChecker tok ck) ∧
      EvalTransferWF ck.en ∧ EnginePhysOK rowsMid ck.en ∧ EnvHandlesIn ck.en.t rowsMid ∧
      HasRecMode false ck.en ∧ HintBasesUnpacked ck.en.t.scope.hints ∧
      ck.en.t = cur.t ∧ ck.en.env = cur.env ∧ AllReplies (LegalReply pureClosures own) mid := by
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal ckRun
  obtain ⟨ck₀, src, heq, ready, htEq, henvEq⟩ := checker_continuing_sim (fun _ => h.store.nameMap) legalUsed exact
  have hsrc := src.trans (congrArg Result.ok (checkerEqModToken_eq_withToken heq))
  obtain ⟨hphys, sameU⟩ := engine_phys_of_continuing h.store.terms h.store.termNames
    h.store.envRows h.store.envNames h.store.keys h.ctxNames hstPhys hpar hlocs hsrc
  have hwf : EvalTransferWF ck.en :=
    { storeWF := by rw [htEq]; exact h.termsFlat.storeWF
      termLevelsWF := by rw [htEq]; exact h.termsFlat.levelsWF
      termLevelMapFlat := by rw [htEq]; exact h.store.levelMap
      namesWF := by rw [henvEq]; exact h.store.keys.tables.1
      declsFlat := by rw [henvEq]; exact h.store.declMap
      nameMapFlat := by rw [henvEq]; exact h.store.nameMap
      storeLevelsWF := by rw [sameU]; exact hstL
      storeLevelMapFlat := by rw [sameU]; exact hstM }
  obtain ⟨_, cut⟩ := body_prefix _ _ ckRun
  exact ⟨ck₀.en.budget.cancel, hsrc, hwf, hphys, htEq.symm ▸ h.store.envHandles,
    ⟨ready.2.1, ready.2.2.1, fun hc => by cases hc⟩, htEq.symm ▸ h.store.hintBasesUnpacked,
    htEq, henvEq, allReplies_suffix (cut ▸ legal)⟩

private theorem env_put_journaled_during_save {s : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (hj : EnvJournaledDuringSave s saved g ev) (hput : env.Environment.put ev d = .ok ev') :
    EnvJournaledDuringSave s saved g ev' := by
  have hputStep : ∀ {snapsD : List (MapSnap U32 (alloc.sync.Arc env.Decl))},
      Journaled ev.decls snapsD →
      Journaled ev'.decls snapsD ∧ ev'.decls.flat = ev.decls.flat ∧
      ev'.name_map = ev.name_map ∧ ev'.name_intern = ev.name_intern ∧
      ev'.names = ev.names ∧ ev'.name_keys = ev.name_keys := by
    intro snapsD hjd
    have hmut : ∀ {ev0 : env.Environment} {m1 m2 : storage.Map U32 (alloc.sync.Arc env.Decl)}
        {back : storage.Map U32 (alloc.sync.Arc env.Decl) → env.Environment},
        env.Environment.decls_mut ev0 = .ok (m1, back) →
        storage.Map.insert U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          core.clone.CloneU32 PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m1 d.deref.name d = .ok m2 →
        ev0.decls = ev.decls → ev0.name_map = ev.name_map → ev0.name_intern = ev.name_intern →
        ev0.names = ev.names → ev0.name_keys = ev.name_keys →
        Journaled (back m2).decls snapsD ∧ (back m2).decls.flat = ev.decls.flat ∧
        (back m2).name_map = ev.name_map ∧ (back m2).name_intern = ev.name_intern ∧
        (back m2).names = ev.names ∧ (back m2).name_keys = ev.name_keys := by
      intro ev0 m1 m2 back hdm hins hd0 hnm0 hni0 hns0 hnk0
      obtain ⟨hbefore, hafter, -, -⟩ := decls_mut_back hdm m2
      have hdm0 := hdm
      unfold env.Environment.decls_mut at hdm0
      obtain ⟨⟨_, _⟩, _, hdm0⟩ := bind_eq_ok hdm0
      obtain ⟨⟨_, _⟩, _, hdm0⟩ := bind_eq_ok hdm0
      cases Result.ok_injective hdm0
      have hflat : m2.flat = ev.decls.flat := (map_insert_flat hins).trans (congrArg (·.flat) (hbefore.trans hd0))
      have hjd' : Journaled m2 snapsD :=
        (journaled_insert _ _ _ _ lawfulKey_u32 (by rw [hbefore, hd0]; exact hjd) hins).1
      exact ⟨by rw [hafter]; exact hjd', by rw [hafter]; exact hflat, hnm0, hni0, hns0, hnk0⟩
    unfold env.Environment.put at hput
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at hput
    cases hw : ev.written with
    | none =>
      simp only [hw] at hput
      obtain ⟨⟨m1, back⟩, hdm, hput⟩ := bind_eq_ok hput
      obtain ⟨m2, hins, hput⟩ := bind_eq_ok hput
      cases Result.ok_injective hput
      exact hmut hdm hins rfl rfl rfl rfl rfl
    | some items =>
      simp only [hw] at hput
      obtain ⟨_, _, hput⟩ := bind_eq_ok hput
      obtain ⟨⟨m1, back⟩, hdm, hput⟩ := bind_eq_ok hput
      obtain ⟨m2, hins, hput⟩ := bind_eq_ok hput
      cases Result.ok_injective hput
      exact hmut hdm hins rfl rfl rfl rfl rfl
  unfold EnvJournaledDuringSave at hj ⊢
  dsimp only at hj ⊢
  cases hmap : saved.map with
  | some m =>
    rw [hmap] at hj
    obtain ⟨hjd, hfd, hjn, hfn, hji, hfi, hpw⟩ := hj
    obtain ⟨hjd', hflat, hnm, hni, hns, hnk⟩ := hputStep hjd
    exact ⟨hjd', fun e he => (hfd e he).trans hflat.symm, by rw [hnm]; exact hjn, by rw [hnm]; exact hfn,
      by rw [hni]; exact hji, by rw [hni]; exact hfi, pairwise_snoc_replace hpw (by rw [hns]) (by rw [hnk])⟩
  | none =>
    rw [hmap] at hj
    obtain ⟨hjd, hfd, hsd, hjn, hfn, hji, hfi, hpw⟩ := hj
    obtain ⟨hjd', hflat, hnm, hni, hns, hnk⟩ := hputStep hjd
    exact ⟨hjd', fun e he => (hfd e he).trans hflat.symm, hsd.trans hflat.symm,
      by rw [hnm]; exact hjn, by rw [hnm]; exact hfn, by rw [hni]; exact hji, by rw [hni]; exact hfi,
      pairwise_snoc_replace hpw (by rw [hns]) (by rw [hnk])⟩

private theorem env_insert_journaled_during_save {s : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {ev ev' : env.Environment} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hj : EnvJournaledDuringSave s saved g ev) (hins : env.Environment.insert ev d = .ok (r, ev')) :
    EnvJournaledDuringSave s saved g ev' := by
  cases hmap : saved.map with
  | some m =>
    unfold EnvJournaledDuringSave at hj ⊢
    rw [hmap] at hj ⊢
    exact env_insert_journaled hj hins
  | none =>
    unfold env.Environment.insert env.Environment.insert_arc at hins
    simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at hins
    by_cases anon : d.name = 0#u32
    · simp only [anon, ↓reduceIte] at hins
      obtain ⟨_, _, hins⟩ := bind_eq_ok hins
      cases Result.ok_injective hins; exact hj
    simp only [anon, ↓reduceIte] at hins
    obtain ⟨b, _, hins⟩ := bind_eq_ok hins
    obtain ⟨step, stepRun, hins⟩ := bind_eq_ok hins
    have kept : EnvJournaledDuringSave s saved g (match step with | .inl out => out | .inr out => out.2) := by
      cases b with
      | true =>
        simp only [↓reduceIte] at stepRun; cases Result.ok_injective stepRun; exact hj
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at stepRun
        obtain ⟨path, choosePath, stepRun⟩ := bind_eq_ok stepRun
        have pathKept : EnvJournaledDuringSave s saved g
            (match path with | .inl m => { ev with decls := m } | .inr out => out.2) := by
          by_cases noWrites : core.option.Option.is_none ev.written = true
          · simp only [noWrites, ↓reduceIte] at choosePath
            obtain ⟨⟨o, back⟩, getMut, choosePath⟩ := bind_eq_ok choosePath
            rcases arcGetMutLaw ev.decls o back getMut with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
            · cases Result.ok_injective choosePath
              simpa only [restore] using hj
            · obtain ⟨⟨inserted, m⟩, insertRun, choosePath⟩ := bind_eq_ok choosePath
              have hj' : EnvJournaledDuringSave s saved g { ev with decls := back (some m) } := by
                unfold EnvJournaledDuringSave at hj ⊢
                dsimp only at hj ⊢
                rw [hmap] at hj ⊢
                obtain ⟨hjd, hfd, hsd, hjn, hfn, hji, hfi, hpw⟩ := hj
                have ⟨hjm, hfl⟩ : Journaled m ((g.marks.reverse.map (·.e0)).map (fun e => mapSnap e.decls) ++
                    [mapSnap s.env.decls]) ∧ m.flat = ev.decls.flat := by
                  unfold storage.Map.insert_if_absent at insertRun
                  obtain ⟨st, hst, insertRun⟩ := bind_eq_ok insertRun
                  cases st with
                  | inl _ =>
                    obtain ⟨b0, _, insertRun⟩ := bind_eq_ok insertRun
                    cases b0 with
                    | true => cases Result.ok_injective insertRun; exact ⟨hjd, rfl⟩
                    | false =>
                      obtain ⟨m1, hins1, insertRun⟩ := bind_eq_ok insertRun
                      cases Result.ok_injective insertRun
                      exact ⟨(journaled_insert _ _ _ _ lawfulKey_u32 hjd hins1).1, map_insert_flat hins1⟩
                  | inr _ =>
                    cases hflat0 : ev.decls.flat with
                    | some _ =>
                      simp only [hflat0, core.option.Option.is_none] at hst
                      cases Result.ok_injective hst
                    | none =>
                      cases hundo0 : ev.decls.undo with
                      | some _ =>
                        simp only [hflat0, hundo0, core.option.Option.is_none] at hst
                        cases Result.ok_injective hst
                      | none =>
                        have hnil := (journaled_none hundo0).mp hjd
                        simp at hnil
                refine ⟨?_, ?_, ?_, hjn, hfn, hji, hfi, pairwise_snoc_replace hpw rfl rfl⟩
                · rw [restore]; exact hjm
                · intro e he; rw [restore, hfl]; exact hfd e he
                · rw [restore, hfl]; exact hsd
              have hch : ∀ {ev1 : env.Environment}, ev1.decls = back (some m) →
                  ev1.name_map = ev.name_map → ev1.name_intern = ev.name_intern →
                  ev1.names = ev.names → ev1.name_keys = ev.name_keys →
                  EnvJournaledDuringSave s saved g ev1 := by
                intro ev1 hd1 hnm1 hni1 hns1 hnk1
                unfold EnvJournaledDuringSave at hj' ⊢
                dsimp only at hj' ⊢
                rw [hmap] at hj' ⊢
                rw [hd1, hnm1, hni1]
                exact ⟨hj'.1, hj'.2.1, hj'.2.2.1, hj'.2.2.2.1, hj'.2.2.2.2.1, hj'.2.2.2.2.2.1,
                  hj'.2.2.2.2.2.2.1, pairwise_snoc_replace hj'.2.2.2.2.2.2.2 (by rw [hns1]) (by rw [hnk1])⟩
              unwind choosePath
              all_goals (cases Result.ok_injective choosePath; exact hch rfl rfl rfl rfl rfl)
          · simp only [noWrites] at choosePath
            cases Result.ok_injective choosePath; exact hj
        cases path <;> (cases Result.ok_injective stepRun; exact pathKept)
    cases step with
    | inr out =>
      cases Result.ok_injective hins; exact kept
    | inl out =>
      dsimp only at hins
      obtain ⟨present, _, hins⟩ := bind_eq_ok hins
      cases present with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hins
        obtain ⟨ev2, hput, hins⟩ := bind_eq_ok hins
        cases Result.ok_injective hins
        exact env_put_journaled_during_save kept hput
      | true =>
        simp only [↓reduceIte] at hins
        unwind hins
        cases Result.ok_injective hins; exact kept

private theorem refresh_context_names_in {inp out : parse.Input} {rows : U32 → Option env.Decl}
    (hrows : EnvRows inp.env rows) (hkeys : NameKeysOK inp.env)
    (hctx : ContextNamesIn inp.context inp.env.names)
    (h : parse.views.Input.refresh_context inp false = .ok out) :
    ContextNamesIn out.context out.env.names := by
  have hloop : ∀ (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Str))
      (arr arr' : Array (Option U32) 25#usize),
      (∀ o ∈ arr.val, ∀ n, o = some n → n.val < arenaLen inp.env.names) →
      parse.views.Input.refresh_context_loop it inp arr = .ok arr' →
      ∀ o ∈ arr'.val, ∀ n, o = some n → n.val < arenaLen inp.env.names := by
    partial_induct parse.views.Input.refresh_context_loop
    intro loop ih it arr arr' harr hcall
    obtain ⟨⟨o, it'⟩, _, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => cases Result.ok_injective hcall; exact harr
    | some p =>
      rcases p with ⟨idx, text⟩
      obtain ⟨sp, hsp, hcall⟩ := bind_eq_ok hcall
      obtain ⟨arr1, hset, hcall⟩ := bind_eq_ok hcall
      apply ih _ _ _ ?_ hcall
      intro x hx n hn
      subst hn
      have hmem : some n = sp ∨ some n ∈ arr.val := by
        unfold Array.update at hset
        split at hset
        · exact absurd hset (by simp)
        · cases Result.ok_injective hset
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
          by_cases hji : j = idx.val
          · subst hji; simp [List.getElem_set_self] at hget; exact .inl hget.symm
          · simp [List.getElem_set_ne (Ne.symm hji)] at hget
            exact .inr (hget ▸ List.getElem_mem _)
      rcases hmem with rfl | hold
      · exact hkeys.tables.1.some_lt (hkeys.tables.2.2.2.2.2.1 _ _ (spelling_positive hrows hsp).1)
      · exact harr (some n) hold n rfl
  unfold parse.views.Input.refresh_context at h
  simp only [lift, bind_ok, Layered.Check.refreshed_mask_eq, alloc.sync.Arc.deref] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨names, hnames, h⟩ := bind_eq_ok h
  have hnamesOK : ∀ o ∈ names.val, ∀ n, o = some n → n.val < arenaLen inp.env.names :=
    hloop _ _ _ (fun o ho n hn => by
      subst hn
      simp [Array.repeat] at ho) hnames
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨same, _, h⟩ := bind_eq_ok h
  cases same with
  | true =>
    simp only [↓reduceIte] at h; cases Result.ok_injective h; exact hctx
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨gen, _, h⟩ := bind_eq_ok h
    obtain ⟨ctx, hnew, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold synthetic.Context.new at hnew
    obtain ⟨kn, hkn, hnew⟩ := bind_eq_ok hnew
    cases Result.ok_injective hnew
    refine ⟨hnamesOK, ?_⟩
    have hidx : ∀ (i : Usize) (o : Option U32), Array.index_usize names i = .ok o →
        ∀ n, o = some n → n.val < arenaLen inp.env.names := by
      intro i o hi n hn
      unfold Array.index_usize at hi
      have hmem : o ∈ names.val := List.mem_of_getElem? (array_name_get hi)
      exact hnamesOK o hmem n hn
    have hcl : ∀ text o,
        synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call names text = .ok o →
        ∀ n, o = some n → n.val < arenaLen inp.env.names := by
      intro text o hc n hn
      unfold synthetic.Context.new.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call at hc
      obtain ⟨pos, _, hc⟩ := bind_eq_ok hc
      cases pos with
      | none => cases Result.ok_injective hc; cases hn
      | some idx => exact hidx idx o hc n hn
    unfold nbe.Known.resolved at hkn
    obtain ⟨o1, h1, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o2, h2, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o3, h3, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o4, h4, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o5, h5, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o6, h6, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o7, h7, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o8, h8, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o9, h9, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o10, h10, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o11, h11, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o12, h12, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o13, h13, hkn⟩ := bind_eq_ok hkn
    obtain ⟨o14, h14, hkn⟩ := bind_eq_ok hkn
    cases Result.ok_injective hkn
    exact ⟨hcl _ _ h1, hcl _ _ h2, hcl _ _ h3, hcl _ _ h4, hcl _ _ h5, hcl _ _ h6, hcl _ _ h7,
      hcl _ _ h8, hcl _ _ h9, hcl _ _ h10, hcl _ _ h11, hcl _ _ h12, hcl _ _ h13, hcl _ _ h14⟩

private theorem SaveGenState.of_insert_decl {s₀ s s₁ cur cur' : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hnames : DeclNamesIn (arenaLen cur.env.names) d)
    (hhandles : DeclHandlesIn cur.t d)
    (hnotQuot : ∀ q, d.kind ≠ .Quot q)
    (hcall : parse.Input.insert_decl cur d = .ok (r, cur')) :
    (r = .Ok () →
      SaveGenState s₀ s saved g s₁ rowsIn (Function.update rowsMid d.name (some d)) cur' checks ∧
        rowsMid d.name = none ∧ cur'.t = cur.t ∧ cur'.env.names = cur.env.names ∧ ArenasExtend cur cur') ∧
    (∀ err, r = .Err err → cur' = cur) := by
  cases r with
  | Err err =>
    exact ⟨(fun hc => by cases hc), fun _ _ => insert_decl_refused hcall⟩
  | Ok u =>
    cases u
    refine ⟨fun _ => ?_, (fun _ hc => by cases hc)⟩
    have hins := insert_decl_env hcall
    obtain ⟨hrec, _, href⟩ := insert_decl_context_frame hcall
    have ht : cur'.t = cur.t := by rw [hrec]
    have hdeps : cur'.dependencies = cur.dependencies := by rw [hrec]
    obtain ⟨habs, htable, hns, hnm, hnk, hni⟩ := env_insert_rows h.store.envRows hins
    obtain ⟨hflat, hholders, hnledger, hundo, hcompact, hwritten⟩ := env_insert_backing hins
    obtain ⟨hgrow, hpacked⟩ := BlockPackedFrame.of_decl_table h.store.terms.store.terms.store ht hns hnk hnm hni hflat
    have hkeep : ∀ n row, rowsMid n = some row → Function.update rowsMid d.name (some d) n = some row := by
      intro n row hrow
      have hne : n ≠ d.name := fun he => by rw [he, habs] at hrow; cases hrow
      simpa only [Function.update_of_ne hne] using hrow
    have hkept : RowsKept cur.env cur'.env := fun n row hread =>
      ⟨row, (htable.map n).trans (congrArg Result.ok (hkeep n row (Result.ok_injective ((h.store.envRows.map n).symm.trans hread)))), .refl _⟩
    have hsaveMode : SavedDeclsMode s saved cur'.env := by
      have hsm := h.store.saveMode
      unfold SavedDeclsMode at hsm ⊢
      refine ⟨hsm.1, ?_⟩
      cases hmap : saved.map with
      | none =>
        rw [hmap] at hsm
        exact ⟨by rw [hundo]; exact hsm.2.1, by rw [hholders]; exact hsm.2.2⟩
      | some m =>
        rw [hmap] at hsm
        exact ⟨by rw [hundo]; exact hsm.2.1, hsm.2.2.1, by rw [hholders]; exact hsm.2.2.2⟩
    have hstore' : RepStoreCoreDuringSave s saved cur' (Function.update rowsMid d.name (some d)) :=
      { envRows := htable
        keys := Layered.Session.NameKeysOK.congr_names h.store.keys hns hnm hnk hni
        terms := ht.symm ▸ h.store.terms
        termNames := by rw [ht, hns]; exact h.store.termNames
        envNames := by
          rw [hns]; intro n row hhit
          by_cases he : n = d.name
          · subst he; rw [Function.update_self] at hhit; cases Option.some.inj hhit; exact hnames
          · rw [Function.update_of_ne he] at hhit; exact h.store.envNames n row hhit
        envHandles := by
          rw [ht]; intro n row hhit
          by_cases he : n = d.name
          · subst he; rw [Function.update_self] at hhit; cases Option.some.inj hhit; exact hhandles
          · rw [Function.update_of_ne he] at hhit; exact h.store.envHandles n row hhit
        quotValid := by
          intro n row str hhit hkind
          by_cases he : n = d.name
          · subst he; rw [Function.update_self] at hhit; cases Option.some.inj hhit
            exact absurd hkind (hnotQuot str)
          · rw [Function.update_of_ne he] at hhit; exact h.store.quotValid n row str hhit hkind
        compactNone := hcompact.trans h.store.compactNone
        depsTail := hdeps.symm ▸ h.store.depsTail
        saveMode := hsaveMode
        namesUnleased := ⟨by rw [hnledger]; exact h.store.namesUnleased.1,
          by rw [hns]; exact h.store.namesUnleased.2.1, by rw [hnk]; exact h.store.namesUnleased.2.2⟩
        termsUnleased := ht.symm ▸ h.store.termsUnleased
        hintBasesUnpacked := ht.symm ▸ h.store.hintBasesUnpacked
        declMap := fun fm hf => h.store.declMap fm (hflat.symm.trans hf)
        nameMap := by rw [hnm]; exact h.store.nameMap
        nameIntern := by rw [hni]; exact h.store.nameIntern
        levelMap := by rw [ht]; exact h.store.levelMap }
    have hctx' : ContextNamesIn cur'.context cur'.env.names := by
      rcases href with ⟨hceq, _⟩ | hrefresh
      · rw [hceq, hns]; exact h.ctxNames
      · have hctx0 : ContextNamesIn ({ cur with env := cur'.env } : parse.Input).context
            ({ cur with env := cur'.env } : parse.Input).env.names := by
          change ContextNamesIn cur.context cur'.env.names; rw [hns]; exact h.ctxNames
        have hkeys0 : NameKeysOK ({ cur with env := cur'.env } : parse.Input).env := hstore'.keys
        exact refresh_context_names_in (inp := { cur with env := cur'.env }) htable hkeys0 hctx0 hrefresh
    have hbase' : HolderOK cur'.t cur'.env cur'.base_verdicts.1 cur'.base_verdicts.2 := by
      rw [show cur'.base_verdicts = cur.base_verdicts by rw [hrec]]
      exact h.caches.baseHolder.grow hgrow.2.2.1 hgrow.2.2.2.1
        (IndexExtends.of_extends hgrow.2.2.2.2.2) (IndexExtends.of_extends hgrow.2.2.2.2.1) hkept
    have houter' : OuterMarksUntouched s₁ cur' := by
      refine ⟨by rw [hrec]; exact h.outer.1, by rw [hrec]; exact h.outer.2.1,
        by rw [hrec]; exact h.outer.2.2.1, by rw [hrec]; exact h.outer.2.2.2.1,
        by rw [hrec]; exact h.outer.2.2.2.2.1, by rw [hrec]; exact h.outer.2.2.2.2.2.1,
        by rw [hrec]; exact h.outer.2.2.2.2.2.2.1, by rw [hrec]; exact h.outer.2.2.2.2.2.2.2.1,
        by rw [hrec]; exact h.outer.2.2.2.2.2.2.2.2.1, by rw [hrec]; exact h.outer.2.2.2.2.2.2.2.2.2.1,
        by rw [hrec]; exact h.outer.2.2.2.2.2.2.2.2.2.2.1, by rw [hrec]; exact h.outer.2.2.2.2.2.2.2.2.2.2.2.1,
        ?_, by rw [hundo]; exact h.outer.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hholders]; exact h.outer.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        by rw [hnledger]; exact h.outer.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      exact (hwritten h.caches.constant.2).trans (h.caches.constant.2.symm.trans h.outer.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hctxWF' : ContextWellFormed cur' := by
      rcases href with ⟨hceq, hgeq⟩ | hrefresh
      · exact ⟨by rw [hceq]; exact h.context.1, by rw [hceq]; exact h.context.2.1,
          by rw [hceq, hgeq]; exact h.context.2.2⟩
      · exact ContextWellFormed.of_cached
          (refresh_context_cached_of_wf (inp := { cur with env := cur'.env })
            h.context.1 h.context.2.1 h.context.2.2 hrefresh)
    have htotal' : NameMapTotal cur'.env := fun text => by
      unfold nameGet; rw [hnm]; exact h.nameMapTotal text
    have hroute' : SpellingRouteTotal cur' :=
      SpellingRouteTotal.of_frame h.spellingRoute (by rw [hrec]) fun text _ => by
        unfold nameGet; rw [hnm]
    exact ⟨⟨h.arenas₀.trans hgrow, h.arenas₁.trans hgrow, hstore',
      fun n row hr => hkeep n row (h.forward n row hr), h.packed.trans hpacked,
      ⟨hbase', by rw [show cur'.recording_deps = cur.recording_deps by rw [hrec]]; exact ⟨h.caches.constant.1, hwritten h.caches.constant.2⟩⟩,
      by rw [hrec]; exact h.frame, houter', env_insert_journaled_during_save h.journal hins,
      ⟨fun current => by rw [show cur'.views = cur.views by rw [hrec]]; exact h.views.closures current⟩,
      htotal', hroute', hctxWF',
      hctx', by rw [ht, hns]; exact h.checksPhys, h.storeLevels, h.storeMap⟩, habs, ht, hns, hgrow⟩

private theorem SaveGenState.of_declare_checked_inductives {s₀ s s₁ cur cur' : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32}
    {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hnames : ∀ n ∈ names.val, n.val < arenaLen cur.env.names)
    (hres : result.val < arenaLen cur.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen cur.t.u.levels)
    (hcall : inductive.declare_checked_inductives cur inds ctors names recursive result indexLevels = .ok (r, cur')) :
    ∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' cur' checks ∧
      cur'.t = cur.t ∧ cur'.env.names = cur.env.names ∧ ArenasExtend cur cur' := by
  have hloop : ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = .ok out →
      ∀ rowsM, SaveGenState s₀ s saved g s₁ rowsIn rowsM inp checks →
      (∀ ind ∈ sliceRest iter.fst, IndHandlesIn inp.t ind ∧ IndNamesIn (arenaLen inp.env.names) ind) →
      (∀ c ∈ ctors.val, CtorHandlesIn inp.t c ∧ CtorNamesIn (arenaLen inp.env.names) c) →
      (∀ n ∈ names.val, n.val < arenaLen inp.env.names) →
      result.val < arenaLen inp.t.u.levels →
      (∀ l ∈ sliceRest iter.snd, l.val < arenaLen inp.t.u.levels) →
      let outInp := match out with | .inl x => x | .inr p => p.2
      ∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' outInp checks ∧
        outInp.t = inp.t ∧ outInp.env.names = inp.env.names ∧ ArenasExtend inp outInp := by
    partial_induct inductive.declare_checked_inductives_loop
    intro loop ih iter inp out run rowsM hs hinds hctors hnm hr hl
    obtain ⟨⟨o, iter'⟩, hnext, run⟩ := bind_eq_ok run
    rcases zip_slice_next hnext with ⟨rfl, _⟩ | ⟨ind, idxL, rfl, hra, hrb⟩
    · cases Result.ok_injective run
      exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _⟩
    · have hindOK := hinds ind (by rw [hra]; exact List.mem_cons_self ..)
      have hidxOK := hl idxL (by rw [hrb]; exact List.mem_cons_self ..)
      iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨branch, hbr, run⟩ := bind_eq_ok run
      split at hbr
      · obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
        cases Result.ok_injective hbr
        cases Result.ok_injective run
        exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _⟩
      · obtain ⟨d, cloneDecl, hbr⟩ := bind_eq_ok hbr
        iterate 2 obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
        obtain ⟨identity, _, hbr⟩ := bind_eq_ok hbr
        obtain ⟨first, _, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rowCtors, cloneCtors, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rowNames, copyNames, hbr⟩ := bind_eq_ok hbr
        obtain ⟨⟨r1, nxt⟩, hins, hbr⟩ := bind_eq_ok hbr
        cases r1 with
        | Err err =>
          cases Result.ok_injective hbr
          cases Result.ok_injective run
          cases insert_decl_refused hins
          exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _⟩
        | Ok u =>
          cases u
          cases Result.ok_injective hbr
          cases decl_clone_eq cloneDecl
          rw [vec_clone_ok (fun _ => rfl)] at cloneCtors
          cases Result.ok_injective cloneCtors
          let row : env.Decl := { ind.d with
            kind := .Inductive first.params ind.indices ind.ctors recursive ind.reflexive ind.nested rowNames result idxL,
            identity := some identity }
          have hdNames : DeclNamesIn (arenaLen inp.env.names) row :=
            ⟨hindOK.2.1.1, hindOK.2.1.2.1, hindOK.2.2.1, fun n mem =>
              hnm n (Layered.Session.slice_to_vec_u32 copyNames ▸ mem)⟩
          have hdHandles : DeclHandlesIn inp.t row := ⟨hindOK.1.1, hr, hidxOK⟩
          obtain ⟨hok, _⟩ := hs.of_insert_decl hdNames hdHandles (fun q hc => by cases hc) hins
          obtain ⟨hs1, _, ht1, hn1, hgrow1⟩ := hok rfl
          obtain ⟨rows', hs', ht', hn', hgrow'⟩ := ih _ _ _ run _ hs1
            (fun x hx => by rw [ht1, hn1]; exact hinds x (by rw [hra]; exact List.mem_cons_of_mem _ hx))
            (fun c hc => by rw [ht1, hn1]; exact hctors c hc)
            (fun n hn => by rw [hn1]; exact hnm n hn)
            (by rw [ht1]; exact hr)
            (fun l hlm => by rw [ht1]; exact hl l (by rw [hrb]; exact List.mem_cons_of_mem _ hlm))
          exact ⟨rows', hs', ht'.trans ht1, hn'.trans hn1, hgrow1.trans hgrow'⟩
  unfold inductive.declare_checked_inductives at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨opt, _, hcall⟩ := bind_eq_ok hcall
  cases opt with
  | none =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact ⟨rowsMid, h, rfl, rfl, ArenasExtend.refl _⟩
  | some _ =>
    obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
    unfold core.slice.Slice.iter at hit; cases Result.ok_injective hit
    obtain ⟨zip, hzip, hcall⟩ := bind_eq_ok hcall
    simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hzip
    cases Result.ok_injective hzip
    obtain ⟨out, step, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rows', hs', ht', hn', hgrow'⟩ := hloop _ cur out step rowsMid h
      (by simpa [sliceRest] using hwf.1) hwf.2 hnames hres (by simpa [sliceRest] using hidx)
    cases out <;> cases Result.ok_injective hcall <;> exact ⟨rows', hs', ht', hn', hgrow'⟩

private theorem SaveGenState.of_declare_constructors {s₀ s s₁ cur cur' : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn cur.t c ∧ CtorNamesIn (arenaLen cur.env.names) c)
    (hcall : inductive.declare_constructors cur ctors np = .ok (r, cur')) :
    ∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' cur' checks ∧
      cur'.t = cur.t ∧ cur'.env.names = cur.env.names ∧ ArenasExtend cur cur' := by
  have hloop : ∀ (iter : core.slice.iter.Iter inductive.Ctor) (inp : parse.Input)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_constructors_loop iter inp np = .ok out →
      ∀ rowsM, SaveGenState s₀ s saved g s₁ rowsIn rowsM inp checks →
      (∀ c ∈ sliceRest iter, CtorHandlesIn inp.t c ∧ CtorNamesIn (arenaLen inp.env.names) c) →
      ∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out.2 checks ∧
        out.2.t = inp.t ∧ out.2.env.names = inp.env.names ∧ ArenasExtend inp out.2 := by
    partial_induct inductive.declare_constructors_loop
    intro loop ih iter inp out run rowsM hs hcs
    obtain ⟨⟨o, iter'⟩, hnext, run⟩ := bind_eq_ok run
    obtain ⟨ho, hr⟩ := slice_next_rest hnext
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _⟩
    | some c =>
      have hcMem : c ∈ sliceRest iter := List.mem_of_mem_head? ho.symm
      have hcOK := hcs c hcMem
      obtain ⟨dCl, hdCl, run⟩ := bind_eq_ok run
      cases decl_clone_eq hdCl
      obtain ⟨⟨r1, nxt⟩, hins, run⟩ := bind_eq_ok run
      let row : env.Decl := { c.d with kind := .Constructor c.induct np c.fields }
      have hdNames : DeclNamesIn (arenaLen inp.env.names) row := ⟨hcOK.2.1.1, hcOK.2.1.2.1, hcOK.2.2⟩
      have hdHandles : DeclHandlesIn inp.t row := ⟨hcOK.1.1, trivial⟩
      obtain ⟨hok, herr⟩ := hs.of_insert_decl hdNames hdHandles (fun q hc => by cases hc) hins
      cases r1 with
      | Err err =>
        cases Result.ok_injective run
        have heq := herr err rfl; subst heq
        exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _⟩
      | Ok u =>
        cases u
        obtain ⟨hs1, _, ht1, hn1, hgrow1⟩ := hok rfl
        obtain ⟨rows', hs', ht', hn', hgrow'⟩ := ih _ _ _ run _ hs1
          (fun x hx => by rw [ht1, hn1]; exact hcs x (sliceRest_tail_mem hr hx))
        exact ⟨rows', hs', ht'.trans ht1, hn'.trans hn1, hgrow1.trans hgrow'⟩
  unfold inductive.declare_constructors at hcall
  obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  exact hloop _ cur (r, cur') hcall rowsMid h (by simpa [sliceRest] using hctors)

private theorem SaveGenState.of_declare {s₀ s s₁ cur cur' : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    {decls : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hdecls : ∀ d ∈ decls.val, DeclHandlesIn cur.t d ∧ DeclNamesIn (arenaLen cur.env.names) d ∧
      ∀ q, d.kind ≠ .Quot q)
    (hcall : inductive.declare cur decls = .ok (r, cur')) :
    ∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' cur' checks ∧
      cur'.t = cur.t ∧ cur'.env.names = cur.env.names ∧ ArenasExtend cur cur' ∧
      (r = .Ok () → ∀ d ∈ decls.val, rowsIn d.name = none) := by
  have hloop : ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input)
      (out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = .ok out →
      ∀ rowsM, SaveGenState s₀ s saved g s₁ rowsIn rowsM inp checks →
      (∀ d ∈ sliceRest iter, DeclHandlesIn inp.t d ∧ DeclNamesIn (arenaLen inp.env.names) d ∧
        ∀ q, d.kind ≠ .Quot q) →
      ∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out.2 checks ∧
        out.2.t = inp.t ∧ out.2.env.names = inp.env.names ∧ ArenasExtend inp out.2 ∧
        (out.1 = .Ok () → ∀ d ∈ sliceRest iter, rowsIn d.name = none) := by
    partial_induct inductive.declare_loop
    intro loop ih iter inp out run rowsM hs hds
    obtain ⟨⟨o, iter'⟩, hnext, run⟩ := bind_eq_ok run
    obtain ⟨ho, hr⟩ := slice_next_rest hnext
    cases o with
    | none =>
      cases Result.ok_injective run
      refine ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _, fun _ d hd => ?_⟩
      cases hsr : sliceRest iter with
      | nil => rw [hsr] at hd; cases hd
      | cons _ _ => rw [hsr] at ho; simp at ho
    | some d =>
      have hdMem : d ∈ sliceRest iter := List.mem_of_mem_head? ho.symm
      have hdOK := hds d hdMem
      obtain ⟨dCl, hdCl, run⟩ := bind_eq_ok run
      cases decl_clone_eq hdCl
      obtain ⟨⟨r1, nxt⟩, hins, run⟩ := bind_eq_ok run
      obtain ⟨hok, herr⟩ := hs.of_insert_decl hdOK.2.1 hdOK.1 hdOK.2.2 hins
      cases r1 with
      | Err err =>
        cases Result.ok_injective run
        have heq := herr err rfl; subst heq
        exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _, fun hc => by cases hc⟩
      | Ok u =>
        cases u
        obtain ⟨hs1, habs, ht1, hn1, hgrow1⟩ := hok rfl
        have hdAbsent : rowsIn d.name = none := by
          cases hri : rowsIn d.name with
          | none => rfl
          | some row =>
            have := hs.forward d.name row hri
            rw [habs] at this; cases this
        obtain ⟨rows', hs', ht', hn', hgrow', hrestAbs⟩ := ih _ _ _ run _ hs1
          (fun x hx => by rw [ht1, hn1]; exact hds x (sliceRest_tail_mem hr hx))
        refine ⟨rows', hs', ht'.trans ht1, hn'.trans hn1, hgrow1.trans hgrow', fun hokOut x hx => ?_⟩
        cases hsr : sliceRest iter with
        | nil => rw [hsr] at hx; cases hx
        | cons y ys =>
          rw [hsr] at ho hx
          simp only [List.head?_cons, Option.some.injEq] at ho
          subst ho
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hdAbsent
          · exact hrestAbs hokOut x (by rw [hr, hsr]; exact hmem)
  unfold inductive.declare at hcall
  obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨rows', hs', ht', hn', hgrow', habs⟩ := hloop _ cur (r, cur') hcall rowsMid h (by simpa [sliceRest] using hdecls)
  exact ⟨rows', hs', ht', hn', hgrow', fun hok d hd => habs hok d (by simpa [sliceRest] using hd)⟩

private theorem SaveGenState.of_install_rules {s₀ s s₁ cur cur' : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks checks' : nbe.Store} {recs : Slice env.Decl}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hbaseTable : EnvRows s₁.env rowsIn)
    (hbaseCaches : RepCachesFailed s₁)
    (hdisj : ∀ d ∈ recs.val, rowsIn d.name = none)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn cur.t d ∧ DeclNamesIn (arenaLen cur.env.names) d ∧
      ∀ q, d.kind ≠ .Quot q)
    (hcall : inductive.install_rules cur checks recs = .ok (cur', checks')) :
    ∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' cur' checks' ∧
      cur'.t = cur.t ∧ cur'.env.names = cur.env.names ∧ ArenasExtend cur cur' := by
  have hreplace : ∀ {inp inp' : parse.Input} {rowsM : U32 → Option env.Decl} {d : env.Decl},
      SaveGenState s₀ s saved g s₁ rowsIn rowsM inp checks →
      rowsIn d.name = none →
      DeclHandlesIn inp.t d → DeclNamesIn (arenaLen inp.env.names) d →
      (∀ q, d.kind ≠ .Quot q) →
      inductive.replace inp d = .ok inp' →
      SaveGenState s₀ s saved g s₁ rowsIn (Function.update rowsM d.name (some d)) inp' checks ∧
        inp'.t = inp.t ∧ inp'.env.names = inp.env.names ∧ ArenasExtend inp inp' := by
    intro inp inp' rowsM d hs hdisjD hhd hnd hnq hrep
    obtain ⟨htable, hns, hnm, hnk, hni, ht⟩ := replace_rows hs.store.envRows hrep
    unfold inductive.replace at hrep
    simp only [lift, alloc.sync.Arc.new, bind_ok] at hrep
    obtain ⟨ev', hput, hrep⟩ := bind_eq_ok hrep
    cases Result.ok_injective hrep
    have hputBack : ev'.decls.flat = inp.env.decls.flat ∧ ev'.decls_ledger.holders = inp.env.decls_ledger.holders ∧
        ev'.names_ledger = inp.env.names_ledger ∧ ev'.saved_decls_undo = inp.env.saved_decls_undo ∧
        ev'.compact_name_intern = inp.env.compact_name_intern ∧ ev'.written = none := by
      unfold env.Environment.put at hput
      have hwn : inp.env.written = none := hs.caches.constant.2
      simp only [hwn, lift, alloc.sync.Arc.deref, bind_ok] at hput
      obtain ⟨⟨m, back⟩, hdm, hput⟩ := bind_eq_ok hput
      obtain ⟨m', hins, hput⟩ := bind_eq_ok hput
      cases Result.ok_injective hput
      obtain ⟨hb, ha, -, -⟩ := decls_mut_back hdm m'
      obtain ⟨hh, hl, hu, hc, hw⟩ := decls_mut_back_fields hdm m'
      exact ⟨by rw [ha, map_insert_flat hins, hb], hh, hl, hu, hc, hw.trans hwn⟩
    obtain ⟨hflat, hholders, hnledger, hundo, hcompact, hwritten⟩ := hputBack
    obtain ⟨hgrow, hpacked⟩ := BlockPackedFrame.of_decl_table (inp' := { inp with env := ev' })
      hs.store.terms.store.terms.store rfl hns hnk hnm hni hflat
    have hfwd' : ∀ n row, rowsIn n = some row → Function.update rowsM d.name (some d) n = some row := by
      intro n row hrow
      have hne : n ≠ d.name := fun he => by rw [he, hdisjD] at hrow; cases hrow
      simpa only [Function.update_of_ne hne] using hs.forward n row hrow
    have hsaveMode : SavedDeclsMode s saved ev' := by
      have hsm := hs.store.saveMode
      unfold SavedDeclsMode at hsm ⊢
      refine ⟨hsm.1, ?_⟩
      cases hmap : saved.map with
      | none =>
        rw [hmap] at hsm
        exact ⟨by rw [hundo]; exact hsm.2.1, by rw [hholders]; exact hsm.2.2⟩
      | some m =>
        rw [hmap] at hsm
        exact ⟨by rw [hundo]; exact hsm.2.1, hsm.2.2.1, by rw [hholders]; exact hsm.2.2.2⟩
    have hstore' : RepStoreCoreDuringSave s saved { inp with env := ev' } (Function.update rowsM d.name (some d)) :=
      { envRows := htable
        keys := Layered.Session.NameKeysOK.congr_names hs.store.keys hns hnm hnk hni
        terms := hs.store.terms
        termNames := by rw [hns]; exact hs.store.termNames
        envNames := by
          rw [hns]; intro n row hhit
          by_cases he : n = d.name
          · subst he; rw [Function.update_self] at hhit; cases Option.some.inj hhit; exact hnd
          · rw [Function.update_of_ne he] at hhit; exact hs.store.envNames n row hhit
        envHandles := by
          intro n row hhit
          by_cases he : n = d.name
          · subst he; rw [Function.update_self] at hhit; cases Option.some.inj hhit; exact hhd
          · rw [Function.update_of_ne he] at hhit; exact hs.store.envHandles n row hhit
        quotValid := by
          intro n row str hhit hkind
          by_cases he : n = d.name
          · subst he; rw [Function.update_self] at hhit; cases Option.some.inj hhit
            exact absurd hkind (hnq str)
          · rw [Function.update_of_ne he] at hhit; exact hs.store.quotValid n row str hhit hkind
        compactNone := hcompact.trans hs.store.compactNone
        depsTail := hs.store.depsTail
        saveMode := hsaveMode
        namesUnleased := ⟨by rw [hnledger]; exact hs.store.namesUnleased.1,
          by rw [hns]; exact hs.store.namesUnleased.2.1, by rw [hnk]; exact hs.store.namesUnleased.2.2⟩
        termsUnleased := hs.store.termsUnleased
        hintBasesUnpacked := hs.store.hintBasesUnpacked
        declMap := fun fm hf => hs.store.declMap fm (hflat.symm.trans hf)
        nameMap := by rw [hnm]; exact hs.store.nameMap
        nameIntern := by rw [hni]; exact hs.store.nameIntern
        levelMap := hs.store.levelMap }
    have hfull := hs.arenas₁.trans hgrow
    have hfromBase : RowsKept s₁.env ev' := fun n row hread =>
      ⟨row, (htable.map n).trans (congrArg Result.ok (hfwd' n row (Result.ok_injective ((hbaseTable.map n).symm.trans hread)))), .refl _⟩
    have hbase' : HolderOK inp.t ev' inp.base_verdicts.1 inp.base_verdicts.2 := by
      rw [hs.outer.2.2.2.2.2.2.2.1]
      exact hbaseCaches.baseHolder.grow hfull.2.2.1 hfull.2.2.2.1
        (IndexExtends.of_extends hfull.2.2.2.2.2) (IndexExtends.of_extends hfull.2.2.2.2.1) hfromBase
    have houter' : OuterMarksUntouched s₁ { inp with env := ev' } :=
      ⟨hs.outer.1, hs.outer.2.1, hs.outer.2.2.1, hs.outer.2.2.2.1, hs.outer.2.2.2.2.1,
       hs.outer.2.2.2.2.2.1, hs.outer.2.2.2.2.2.2.1, hs.outer.2.2.2.2.2.2.2.1,
       hs.outer.2.2.2.2.2.2.2.2.1, hs.outer.2.2.2.2.2.2.2.2.2.1, hs.outer.2.2.2.2.2.2.2.2.2.2.1,
       hs.outer.2.2.2.2.2.2.2.2.2.2.2.1,
       hwritten.trans (hs.caches.constant.2.symm.trans hs.outer.2.2.2.2.2.2.2.2.2.2.2.2.1),
       by rw [hundo]; exact hs.outer.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [hholders]; exact hs.outer.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       by rw [hnledger]; exact hs.outer.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    exact ⟨⟨hs.arenas₀.trans hgrow, hfull, hstore', hfwd', hs.packed.trans hpacked,
      ⟨hbase', hs.caches.constant.1, hwritten⟩, hs.frame, houter',
      env_put_journaled_during_save hs.journal hput,
      ⟨hs.views.closures⟩,
      (fun text => by unfold nameGet; rw [hnm]; exact hs.nameMapTotal text),
      (SpellingRouteTotal.of_frame hs.spellingRoute rfl fun text _ => by
        unfold nameGet; rw [hnm]),
      hs.context,
      by rw [hns]; exact hs.ctxNames,
      by rw [hns]; exact hs.checksPhys, hs.storeLevels, hs.storeMap⟩, rfl, hns, hgrow⟩
  have hloop : ∀ (iter : core.slice.iter.Iter env.Decl) (inp out : parse.Input),
      inductive.install_rules_loop iter inp = .ok out →
      ∀ rowsM, SaveGenState s₀ s saved g s₁ rowsIn rowsM inp checks →
      (∀ d ∈ sliceRest iter, rowsIn d.name = none) →
      (∀ d ∈ sliceRest iter, DeclHandlesIn inp.t d ∧ DeclNamesIn (arenaLen inp.env.names) d ∧
        ∀ q, d.kind ≠ .Quot q) →
      ∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out checks ∧
        out.t = inp.t ∧ out.env.names = inp.env.names ∧ ArenasExtend inp out := by
    partial_induct inductive.install_rules_loop
    intro loop ih iter inp out run rowsM hs hdj hds
    obtain ⟨⟨o, iter'⟩, hnext, run⟩ := bind_eq_ok run
    obtain ⟨ho, hr⟩ := slice_next_rest hnext
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _⟩
    | some d =>
      have hdMem : d ∈ sliceRest iter := List.mem_of_mem_head? ho.symm
      obtain ⟨dCl, hdCl, run⟩ := bind_eq_ok run
      cases decl_clone_eq hdCl
      obtain ⟨nxt, hrep, run⟩ := bind_eq_ok run
      obtain ⟨hs1, ht1, hn1, hgrow1⟩ := hreplace hs (hdj d hdMem) (hds d hdMem).1 (hds d hdMem).2.1 (hds d hdMem).2.2 hrep
      obtain ⟨rows', hs', ht', hn', hgrow'⟩ := ih _ _ _ run _ hs1
        (fun x hx => hdj x (sliceRest_tail_mem hr hx))
        (fun x hx => by rw [ht1, hn1]; exact hds x (sliceRest_tail_mem hr hx))
      exact ⟨rows', hs', ht'.trans ht1, hn'.trans hn1, hgrow1.trans hgrow'⟩
  unfold inductive.install_rules at hcall
  obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  obtain ⟨out, hlp, hcall⟩ := bind_eq_ok hcall
  obtain ⟨st', hreset, hcall⟩ := bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  obtain ⟨rows', hs', ht', hn', hgrow'⟩ := hloop _ cur out hlp rowsMid h
    (by simpa [sliceRest] using hdisj) (by simpa [sliceRest] using hrecs)
  have hchk' : StorePhysOK st' out.t.scope out.env.names := storePhysOK_reset_keeping_verdicts hreset
  have hstU : ArenaWF st'.u.levels ∧ Layered.Nbe.LevelMapFlatOK st'.u := by
    unfold nbe.Store.reset_keeping_verdicts at hreset
    obtain ⟨_, _, hreset⟩ := bind_eq_ok hreset
    obtain ⟨fresh, hfresh, hreset⟩ := bind_eq_ok hreset
    cases Result.ok_injective hreset
    have hu0 := store_default_universes hfresh
    exact ⟨(Layered.Nbe.Physical.universes_default_wf hu0).mem, Layered.Nbe.universes_default_uFlat hu0⟩
  exact ⟨rows', ⟨hs'.arenas₀, hs'.arenas₁, hs'.store, hs'.forward, hs'.packed, hs'.caches, hs'.frame,
    hs'.outer, hs'.journal, hs'.views, hs'.nameMapTotal, hs'.spellingRoute, hs'.context,
    hs'.ctxNames, hchk', hstU.1, hstU.2⟩, ht', hn', hgrow'⟩

private theorem SaveGenState.of_fresh_universe_level {s₀ s s₁ cur : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks : nbe.Store} {ps : Slice U32} {ev' : env.Environment} {n elim : U32} {t' : term.Terms}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hsJ : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hfresh : inductive.fresh_universe cur.env ps = .ok (n, ev'))
    (hlevel : term.Terms.level cur.t (.Param n) = .ok (elim, t')) :
    SaveGenState s₀ s saved g s₁ rowsIn rowsMid { cur with t := t', env := ev' } checks ∧
      ArenasExtend cur { cur with t := t', env := ev' } ∧
      n.val < arenaLen ev'.names ∧ elim.val < arenaLen t'.u.levels := by
  have stage := h.toStageCore
  obtain ⟨next, grow, hn, hl⟩ := stage.of_fresh_universe_level hsJ hfresh hlevel
  exact ⟨⟨next.arenas₀, next.arenas₁, repStoreCoreDuringSave_iff_in.mpr next.store, h.forward,
    next.packed, next.caches, next.frame, next.outer, next.journal, next.views, next.nameMapTotal,
    next.spellingRoute, next.context, next.contextNames, next.checksPhys, h.storeLevels, h.storeMap⟩,
    grow, hn, hl⟩

/-! ### During-save assembly of `generate_inner`, `generate`, `generate_auxiliary`, and `with_saved_decls_gen_aux_twin_frame` -/

private theorem declNamesIn_mono {n m : Nat} {d : env.Decl} (h : DeclNamesIn n d) (hle : n ≤ m) :
    DeclNamesIn m d := by
  refine ⟨h.1.trans_le hle, fun p hp => (h.2.1 p hp).trans_le hle, ?_⟩
  have hk := h.2.2
  cases hkind : d.kind with
  | Inductive _ _ ctors _ _ _ all _ _ =>
    rw [hkind] at hk
    exact ⟨fun c hc => (hk.1 c hc).trans_le hle, fun a ha => (hk.2 a ha).trans_le hle⟩
  | Constructor _ _ _ =>
    rw [hkind] at hk
    exact hk.trans_le hle
  | Recursor _ _ _ _ rules _ _ =>
    rw [hkind] at hk
    exact ⟨hk.1.trans_le hle, fun r hr => (hk.2 r hr).trans_le hle⟩
  | _ => trivial

private theorem check_computation_rules_during_save_twin {cfg : limits.Config} {s₀ s s₁ cur out : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks checks' : nbe.Store} {recs : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn cur.t d ∧ DeclNamesIn (arenaLen cur.env.names) d)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_computation_rules cur cfg checks recs).eval
      (Twin.Body.Kernel.inductive.check_computation_rules cur cfg checks recs).entry q =
        .ok ((r, out, checks'), rest)) :
    SaveGenState s₀ s saved g s₁ rowsIn rowsMid out checks' ∧
      ArenasExtend cur out ∧ out.env = cur.env ∧ AllReplies (LegalReply pureClosures own) rest := by
  have hsingle : ∀ {inp out1 : parse.Input} {chk chk1 : nbe.Store} {d : env.Decl}
      {r1 : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q0 q1 : Cursor pureSignature},
      SaveGenState s₀ s saved g s₁ rowsIn rowsMid inp chk →
      DeclHandlesIn inp.t d ∧ DeclNamesIn (arenaLen inp.env.names) d →
      AllReplies (LegalReply pureClosures own) q0 →
      (Twin.Body.Kernel.inductive.check_recursor_rules inp cfg chk d).eval
        (Twin.Body.Kernel.inductive.check_recursor_rules inp cfg chk d).entry q0 =
          .ok ((r1, out1, chk1), q1) →
      SaveGenState s₀ s saved g s₁ rowsIn rowsMid out1 chk1 ∧
        ArenasExtend inp out1 ∧ out1.env = inp.env ∧ AllReplies (LegalReply pureClosures own) q1 := by
    intro inp out1 chk chk1 d r1 q0 q1 hs hd leg0 rRun
    rw [Twin.Body.Kernel.inductive.check_recursor_rules.eq_body] at rRun
    obtain ⟨ctx0, hctx0, rRun⟩ := body_bind_lift_ok rRun
    obtain ⟨c0, hc0, rRun⟩ := body_bind_lift_ok rRun
    unfold parse.views.Input.context at hctx0
    cases Result.ok_injective hctx0
    simp only [lift] at hc0; cases Result.ok_injective hc0
    obtain ⟨⟨st0, _⟩, _, stRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨_, hstP, hstL, hstM, leg1⟩ := save_stage_store_step hs leg0 stRun
    obtain ⟨⟨t0, _⟩, _, tRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 tRun
    obtain ⟨c1, hc1, rRun⟩ := body_bind_lift_ok rRun
    simp only [lift] at hc1; cases Result.ok_injective hc1
    obtain ⟨v0, hv0, rRun⟩ := body_bind_lift_ok rRun
    rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
    cases Result.ok_injective hv0
    obtain ⟨ck0, _, ckRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨hwf, hphys, hhh, hmode, hhints, hct, hcev, leg3⟩ :=
      save_checker_with_safety_entry hs hstP hstL hstM hd.2.2.1 leg2 ckRun
    obtain ⟨⟨r2, ck1⟩, _, recRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨hpost, leg4⟩ := recursor_rules_preserve_types_twin_phys (rows := rowsMid) hwf hphys hhh hmode hhints
      (by rw [hct, hcev]; exact hd) leg3 recRun
    obtain ⟨hret, rfl⟩ := body_lift_ok rRun
    obtain ⟨⟨t1, st1⟩, hinto, hret⟩ := bind_eq_ok hret
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    obtain ⟨hs', hgrow, _, _⟩ := hs.of_checker_twin_phys hct hcev hphys.names hpost hinto
    exact ⟨hs', hgrow, rfl, leg4⟩
  rw [Twin.Body.Kernel.inductive.check_computation_rules.eq_body] at run
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  have hit0Rest : sliceRest it0 = recs.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit0
    cases Result.ok_injective hit0
    simp [sliceRest]
  rw [Twin.Body.Kernel.inductive.check_computation_rules_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × limits.Config × nbe.Store)
      (start : Cursor pureSignature)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    cfg = p.2.2.1 →
    SaveGenState s₀ s saved g s₁ rowsIn rowsMid p.2.1 p.2.2.2 →
    (∀ d ∈ sliceRest p.1, DeclHandlesIn p.2.1.t d ∧ DeclNamesIn (arenaLen p.2.1.env.names) d) →
    TwinPhys own (fun o => SaveGenState s₀ s saved g s₁ rowsIn rowsMid o.2.1 o.2.2 ∧
      ArenasExtend p.2.1 o.2.1 ∧ o.2.1.env = p.2.1.env) start res finish
  have hmain : (SaveGenState s₀ s saved g s₁ rowsIn rowsMid out checks' ∧
      ArenasExtend cur out ∧ out.env = cur.env) ∧ AllReplies (LegalReply pureClosures own) rest := by
    refine Body.mutual_spec (spec := spec) _ ?_ () (it0, cur, cfg, checks) q (r, out, checks') rest run
      rfl h (by rw [hit0Rest]; exact hrecs) legal
    intro _ ⟨it, inp, cf, chk⟩ calls hcalls start value finish lrun hcf hs0 hds0
    subst hcf
    refine (?_ : MBodySpec spec (TwinPhys own fun o => SaveGenState s₀ s saved g s₁ rowsIn rowsMid o.2.1 o.2.2 ∧
      ArenasExtend inp o.2.1 ∧ o.2.1.env = inp.env) _) calls hcalls start value finish lrun
    refine TwinPhys.lift_bind fun x hx => ?_
    rcases x with ⟨o, it1⟩
    obtain ⟨ho, hrest1⟩ := slice_next_rest hx
    cases o with
    | none =>
      exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨hs0, ArenasExtend.refl _, rfl⟩
    | some d =>
      have hd0 := hds0 d (List.mem_of_mem_head? ho.symm)
      refine TwinPhys.bind
        (Q := fun o => SaveGenState s₀ s saved g s₁ rowsIn rowsMid o.2.1 o.2.2 ∧
          ArenasExtend inp o.2.1 ∧ o.2.1.env = inp.env)
        (TwinPhys.ofBody fun q0 w mid sRun leg => by
          obtain ⟨hs1, hgrow1, henv1, leg1⟩ := hsingle hs0 hd0 leg sRun
          exact ⟨⟨hs1, hgrow1, henv1⟩, leg1⟩) fun w => ?_
      rcases w with ⟨r1, inp1, chk1⟩
      rintro ⟨hs1, hgrow1, henv1⟩
      cases r1 with
      | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨hs1, hgrow1, henv1⟩
      | Ok u =>
        cases u
        refine TwinPhys.call fun q0 w mid hspec leg => ?_
        have hds1 : ∀ x ∈ sliceRest it1, DeclHandlesIn inp1.t x ∧ DeclNamesIn (arenaLen inp1.env.names) x :=
          fun x hx => ⟨declHandlesIn_of_prefix (hds0 x (sliceRest_tail_mem hrest1 hx)).1
              hs0.store.terms hs1.store.terms hgrow1.1,
            by rw [henv1]; exact (hds0 x (sliceRest_tail_mem hrest1 hx)).2⟩
        obtain ⟨⟨hs2, hgrow2, henv2⟩, leg2⟩ := hspec rfl hs1 hds1 leg
        exact ⟨⟨hs2, hgrow1.trans hgrow2, henv2.trans henv1⟩, leg2⟩
  exact ⟨hmain.1.1, hmain.1.2.1, hmain.1.2.2, hmain.2⟩

private noncomputable def saveGenStage45Body (cfg : limits.Config) (input : parse.Input) (checks : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
    (recnames : Slice U32) (recps1 levels0 : alloc.vec.Vec U32)
    (unsafe_ k rec1 refl1 : Bool) (res1' elim : U32) (idx1 : alloc.vec.Vec U32) :
    Body pureSignature (core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store) :=
  (Body.lift (parse.views.Input.context input)).bind fun context3 =>
    (Body.lift (lift context3.deref)).bind fun c6 =>
      (Twin.Body.Kernel.parse.Input.stage_store input checks c6).bind fun a =>
        (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
            Body.lift (Result.ok (input.t, replacement))).bind fun a1 =>
          (Body.lift (lift context3.deref)).bind fun c7 =>
            (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 recps1)).bind fun v3 =>
              (Twin.Body.Kernel.check.Checker.with_safety cfg a1.1 input.env c7 a.1 v3 unsafe_).bind fun ck7 =>
                (Twin.Body.Kernel.inductive.recursor_declarations ck7 inds ctors shapes.deref recnames recps1.deref
                    levels0.deref k elim).bind fun a2 =>
                  (Body.lift a2.2.into_parts).bind fun a3 =>
                    core.result.Result.casesOn a2.1
                      (fun val3 =>
                        (Body.lift (parse.views.Input.context { input with t := a3.1 })).bind fun a4 =>
                          (Body.lift (lift a4.deref)).bind fun c8 =>
                            (Body.lift (synthetic.Context.impl.known c8)).bind fun known =>
                              (Twin.Body.Kernel.inductive.dependencies.check { input with t := a3.1 } known inds ctors
                                  val3.deref).bind fun r2 =>
                                core.result.Result.casesOn r2
                                  (fun _ =>
                                    (Body.lift (inductive.without_rules val3.deref)).bind fun v4 =>
                                      (Twin.Body.Kernel.inductive.declare { input with t := a3.1 } v4.deref).bind
                                        fun a5 =>
                                        core.result.Result.casesOn a5.1
                                          (fun _ =>
                                            (Twin.Body.Kernel.inductive.check_computation_rules a5.2 cfg a3.2
                                                val3.deref).bind fun a6 =>
                                              core.result.Result.casesOn a6.1
                                                (fun _ =>
                                                  (Twin.Body.Kernel.inductive.install_rules a6.2.1 a6.2.2
                                                      val3.deref).bind fun a7 =>
                                                    Body.lift
                                                      (Result.ok
                                                        (core.result.Result.Ok (val3, rec1, refl1, res1', idx1),
                                                          a7.1, a7.2)))
                                                (fun e =>
                                                  Body.lift
                                                    (Result.ok (core.result.Result.Err e, a6.2.1, a6.2.2))))
                                          (fun e =>
                                            Body.lift (Result.ok (core.result.Result.Err e, a5.2, a3.2))))
                                  (fun e =>
                                    Body.lift
                                      (Result.ok (core.result.Result.Err e, { input with t := a3.1 }, a3.2))))
                      (fun e =>
                        Body.lift (Result.ok (core.result.Result.Err e, { input with t := a3.1 }, a3.2)))

private theorem generate_inner_stage45_during_save {cfg : limits.Config} {s₀ s s₁ cur out : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames : Slice U32} {recps1 levels0 : alloc.vec.Vec U32}
    {unsafe_ k rec1 refl1 : Bool} {res1' elim : U32} {idx1 : alloc.vec.Vec U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hbaseTable : EnvRows s₁.env rowsIn) (hbaseCaches : RepCachesFailed s₁)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen cur.t.scope)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen cur.env.names)
    (hrecp : ∀ p ∈ recps1.val, p.val < arenaLen cur.env.names)
    (hls : ∀ l ∈ levels0.val, l.val < arenaLen cur.t.u.levels)
    (helim : elim.val < arenaLen cur.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (saveGenStage45Body cfg cur checks inds ctors shapes recnames recps1 levels0 unsafe_ k rec1 refl1 res1'
        elim idx1).eval
      (saveGenStage45Body cfg cur checks inds ctors shapes recnames recps1 levels0 unsafe_ k rec1 refl1 res1'
        elim idx1).entry q = .ok ((r, out, outStore), rest)) :
    (∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out outStore ∧ ArenasExtend cur out) ∧
      (∀ gen rec refl res idx, r = .Ok (gen, rec, refl, res, idx) →
        res = res1' ∧ idx = idx1 ∧
        ∀ d ∈ gen.val, DeclHandlesIn out.t d ∧ DeclNamesIn (arenaLen out.env.names) d ∧
          d.name ∈ recnames.val) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  dsimp only [saveGenStage45Body] at run
  obtain ⟨ctx3, hctx3, run⟩ := body_bind_lift_ok run
  obtain ⟨c6, hc6, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx3; cases Result.ok_injective hctx3
  simp only [lift] at hc6; cases Result.ok_injective hc6
  obtain ⟨⟨st3, _⟩, _, st3Run, run⟩ := body_bind_ok run
  obtain ⟨_, hst3P, hst3L, hst3M, leg1⟩ := save_stage_store_step h legal st3Run
  obtain ⟨⟨t8, _⟩, _, t3Run, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 t3Run
  obtain ⟨c7, hc7, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc7; cases Result.ok_injective hc7
  obtain ⟨v3, hv3, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv3
  cases Result.ok_injective hv3
  obtain ⟨ck7, _, ck7Run, run⟩ := body_bind_ok run
  obtain ⟨hwf7, hphys7, _, hmode7, hhints7, hct7, hcev7, leg3⟩ :=
    save_checker_with_safety_entry h hst3P hst3L hst3M hrecp leg2 ck7Run
  obtain ⟨⟨gen, ck8⟩, mid4, rec4Run, run⟩ := body_bind_ok run
  obtain ⟨⟨t9, checks4⟩, hinto4, run⟩ := body_bind_lift_ok run
  cases gen with
  | Err err =>
    obtain ⟨hpost4, leg4⟩ := recursor_declarations_err_twin_phys (rows := rowsMid) hwf7 hphys7 hmode7 hhints7
      (fun ind hi => ⟨by rw [hct7]; exact (hwf.1 ind hi).1.1, by rw [hcev7]; exact (hwf.1 ind hi).2.1.1⟩)
      (fun c hc => ⟨by rw [hct7]; exact (hwf.2 c hc).1.1, by rw [hcev7]; exact (hwf.2 c hc).2.1.1⟩)
      (fun sh hs o ho e n hn => by rw [hct7]; exact hsh sh (by simpa [alloc.vec.Vec.deref] using hs) o ho e n hn)
      (fun p hp => by rw [hcev7]; exact hrecp p (by simpa [alloc.vec.Vec.deref] using hp)) leg3 rec4Run
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    obtain ⟨h4, hgrow4, _, _⟩ := h.of_checker_twin_phys hct7 hcev7 hphys7.names (hpost4 err rfl) hinto4
    exact ⟨⟨rowsMid, h4, hgrow4⟩, (fun _ _ _ _ _ hc => by cases hc), leg4⟩
  | Ok val4 =>
    have sec4Run := body_bind_eval_of
      (g := fun ck => Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes.deref recnames recps1.deref
        levels0.deref k elim) ck7Run rec4Run
    obtain ⟨b4, hsec4, ⟨tok4, hb4, ck8WF⟩, -⟩ :=
      recursor_declarations_section_accepted h.termsFlat h.store.levelMap h.store.keys.tables.1
        h.store.declMap h.store.nameMap hst3L hst3M leg2 sec4Run ⟨val4, rfl⟩
    have hb4' : b4 = (.Ok val4, withTokenChecker tok4 ck8) := hb4
    subst hb4'
    obtain ⟨ck7s, hwsSrc, hrecSrc⟩ := bind_eq_ok hsec4
    have hck7sPhys : EnginePhysOK rowsMid ck7s.en ∧ ck7s.en.t = cur.t ∧ ck7s.en.env = cur.env := by
      have hws0 := hwsSrc
      unfold check.Checker.with_safety at hws0
      obtain ⟨sel, hnl, hws0⟩ := bind_eq_ok hws0
      obtain ⟨en, hnew, hws0⟩ := bind_eq_ok hws0
      cases Result.ok_injective hws0
      have hsel : StorePhysOK sel cur.t.scope cur.env.names := by
        unfold nbe.Store.new_local_context at hnl
        iterate 3 obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
        cases Result.ok_injective hnl
        exact ⟨⟨hst3P.termsIn.1, hst3P.termsIn.2⟩, ⟨hst3P.names.lvlNames, hst3P.names.valNames⟩⟩
      obtain ⟨ht0, he0, -⟩ := engine_new_fields hnew
      exact ⟨engine_new_phys_ok h.store.terms h.store.termNames h.store.envRows h.store.envNames
        h.store.keys h.ctxNames hsel hrecp (fun _ hc => by cases hc) hnew, ht0, he0⟩
    obtain ⟨hphys8s, hpre8, henv8, hgenOk⟩ := recursor_declarations_sim hck7sPhys.1
      (fun ind hi => by rw [hck7sPhys.2.1, hck7sPhys.2.2]; exact hwf.1 ind hi)
      (fun c hc => by rw [hck7sPhys.2.1, hck7sPhys.2.2]; exact hwf.2 c hc)
      (fun sh hs o ho e n hn => by rw [hck7sPhys.2.1]; exact hsh sh (by simpa [alloc.vec.Vec.deref] using hs) o ho e n hn)
      (fun n hn => by rw [hck7sPhys.2.2]; exact hrecn n hn)
      (fun p hp => by rw [hck7sPhys.2.2]; exact hrecp p (by simpa [alloc.vec.Vec.deref] using hp))
      (fun l hl => by rw [hck7sPhys.2.1]; exact hls l (by simpa [alloc.vec.Vec.deref] using hl))
      (by rw [hck7sPhys.2.1]; exact helim) hrecSrc
    have hback8 : TermsBackingKept cur.t ck8.en.t := by
      have := recursorDeclarationsBacking hrecSrc
      simpa [hck7sPhys.2.1, withTokenChecker, withToken] using this
    have hpb8 : Layered.Session.TermsFlatBasesKept cur.t ck8.en.t ∧ (StrsUtf8 cur.t → StrsUtf8 ck8.en.t) := by
      have := recursorDeclarationsPackedBacking hrecSrc
      simpa [hck7sPhys.2.1, withTokenChecker, withToken] using this
    have hnotQuot := (recursor_declarations_layout hrecSrc).2
    have hgenNames := recursor_declarations_names hrecSrc
    obtain ⟨_, hgenBounds⟩ := hgenOk val4 rfl
    unfold check.Checker.into_parts at hinto4
    cases Result.ok_injective hinto4
    have ht8Eq : (withTokenChecker tok4 ck8).en.t = ck8.en.t := rfl
    have hs8Eq : (withTokenChecker tok4 ck8).en.s = ck8.en.s := rfl
    have he8Eq : (withTokenChecker tok4 ck8).en.env = cur.env := henv8.trans hck7sPhys.2.2
    have htn8 : TermNamesIn ck8.en.t cur.env.names := by
      have := hphys8s.names.tNames; rw [he8Eq] at this; exact this
    have hchk8 : StorePhysOK ck8.en.s ck8.en.t.scope cur.env.names :=
      ⟨hphys8s.terms.storeTerms, by have := hphys8s.names.storeNames; rw [he8Eq] at this; exact this⟩
    obtain ⟨h4, hgrow4⟩ := h.of_terms_growth hphys8s.terms.terms htn8 (hck7sPhys.2.1 ▸ hpre8)
      hback8 hpb8.1 hpb8.2 hchk8 ck8WF.storeLevelsWF ck8WF.storeLevelMapFlat
    have hgenBounds4 : ∀ d ∈ val4.val, DeclHandlesIn ck8.en.t d ∧ DeclNamesIn (arenaLen cur.env.names) d ∧
        ∀ q, d.kind ≠ .Quot q := fun d hd =>
      ⟨(hgenBounds d hd).1, by rw [← he8Eq]; exact (hgenBounds d hd).2, hnotQuot d hd⟩
    obtain ⟨_, pre4⟩ := body_prefix _ _ sec4Run
    have leg4 := allReplies_suffix (pre4 ▸ leg2)
    obtain ⟨a4, ha4, run⟩ := body_bind_lift_ok run
    obtain ⟨c8, hc8, run⟩ := body_bind_lift_ok run
    obtain ⟨known, hkn, run⟩ := body_bind_lift_ok run
    obtain ⟨rDep, _, depRun, run⟩ := body_bind_ok run
    obtain ⟨_, preDep⟩ := body_prefix _ _ depRun
    have leg5 := allReplies_suffix (preDep ▸ leg4)
    cases rDep with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨⟨rowsMid, h4, hgrow4⟩, (fun _ _ _ _ _ hc => by cases hc), leg5⟩
    | Ok uDep =>
      cases uDep
      obtain ⟨v4, hv4, run⟩ := body_bind_lift_ok run
      obtain ⟨⟨r3, input3⟩, _, decRun, run⟩ := body_bind_ok run
      have hdec := inductive.declare_src h4.store.keys.tables.1 h4.store.nameMap h4.store.declMap
        h4.views.closures leg5 decRun
      obtain ⟨_, preDec⟩ := body_prefix _ _ decRun
      have leg6 := allReplies_suffix (preDec ▸ leg5)
      have hv4Val := without_rules_val hv4
      have hv4Bounds : ∀ d ∈ (alloc.vec.Vec.deref v4).val, DeclHandlesIn ck8.en.t d ∧
          DeclNamesIn (arenaLen cur.env.names) d ∧ ∀ q, d.kind ≠ .Quot q := by
        intro d hd
        rw [vec_deref_val, hv4Val, List.mem_map] at hd
        obtain ⟨row, hrow, rfl⟩ := hd
        have hb := hgenBounds4 row (by simpa [alloc.vec.Vec.deref] using hrow)
        unfold Layered.Check.clearRules
        cases hk : row.kind with
        | Recursor p1 p2 p3 p4 rules k1 ind1 =>
          have h1 := hb.1; have h2 := hb.2.1
          dsimp only [DeclHandlesIn, DeclNamesIn] at h1 h2
          rw [hk] at h1 h2
          exact ⟨⟨h1.1, by simp [alloc.vec.Vec.new]⟩,
            ⟨h2.1, h2.2.1, h2.2.2.1, fun r hr => by simp [alloc.vec.Vec.new] at hr⟩,
            fun q hc => by cases hc⟩
        | _ => exact hb
      obtain ⟨rows3, h5, ht5, hn5, hgrow5, hdisj5⟩ := h4.of_declare hv4Bounds hdec
      cases r3 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨⟨rows3, h5, hgrow4.trans hgrow5⟩, (fun _ _ _ _ _ hc => by cases hc), leg6⟩
      | Ok u3 =>
        cases u3
        have hval4At5 : ∀ d ∈ (alloc.vec.Vec.deref val4).val, DeclHandlesIn input3.t d ∧
            DeclNamesIn (arenaLen input3.env.names) d ∧ ∀ q, d.kind ≠ .Quot q := fun d hd => by
          rw [ht5, hn5]; exact hgenBounds4 d (by simpa [alloc.vec.Vec.deref] using hd)
        have hdisjGen : ∀ d ∈ (alloc.vec.Vec.deref val4).val, rowsIn d.name = none := by
          intro d hd
          have hmem : clearRules d ∈ (alloc.vec.Vec.deref v4).val := by
            rw [vec_deref_val, hv4Val]; exact List.mem_map_of_mem hd
          have h := hdisj5 rfl (clearRules d) hmem
          have hnm : (clearRules d).name = d.name := by unfold clearRules; split <;> rfl
          rwa [hnm] at h
        obtain ⟨⟨r4, input4, checks5⟩, _, compRun, run⟩ := body_bind_ok run
        obtain ⟨h6, hgrow6, henv6, leg7⟩ := check_computation_rules_during_save_twin h5
          (fun d hd => ⟨(hval4At5 d hd).1, (hval4At5 d hd).2.1⟩) leg6 compRun
        cases r4 with
        | Err _ =>
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨⟨rows3, h6, (hgrow4.trans hgrow5).trans hgrow6⟩, (fun _ _ _ _ _ hc => by cases hc), leg7⟩
        | Ok u4 =>
          cases u4
          obtain ⟨⟨input5, checks6⟩, _, instRun, run⟩ := body_bind_ok run
          have hinst := inductive.install_rules_src h6.store.declMap leg7 instRun
          obtain ⟨_, preInst⟩ := body_prefix _ _ instRun
          have leg8 := allReplies_suffix (preInst ▸ leg7)
          have hval4At6 : ∀ d ∈ (alloc.vec.Vec.deref val4).val, DeclHandlesIn input4.t d ∧
              DeclNamesIn (arenaLen input4.env.names) d ∧ ∀ q, d.kind ≠ .Quot q := fun d hd =>
            ⟨declHandlesIn_of_prefix (hval4At5 d hd).1 h5.store.terms h6.store.terms hgrow6.1,
             by rw [henv6]; exact (hval4At5 d hd).2.1, (hval4At5 d hd).2.2⟩
          obtain ⟨rows7, h7, ht7, hn7, hgrow7⟩ := h6.of_install_rules hbaseTable hbaseCaches hdisjGen hval4At6 hinst
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          refine ⟨⟨rows7, h7, ((hgrow4.trans hgrow5).trans hgrow6).trans hgrow7⟩, ?_, leg8⟩
          intro gen' _ _ res' idx' hok
          obtain ⟨rfl, -, -, rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj hok)
          refine ⟨rfl, rfl, fun d hd => ?_⟩
          have hb := hval4At6 d (by simpa [alloc.vec.Vec.deref] using hd)
          rw [ht7, hn7]; exact ⟨hb.1, hb.2.1, hgenNames d hd⟩

private noncomputable def saveGenStage3Body (cfg : limits.Config) (input2 : parse.Input) (checks2 : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (ps params levels0 : alloc.vec.Vec U32) (recnames : Slice U32)
    (unsafe_ rec1 refl1 : Bool) (np : Usize) (res1' : U32) (idx1 : alloc.vec.Vec U32)
    (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
    (saved_locals1 : alloc.vec.Vec (U32 × Option U32)) (saved_binders1 : alloc.vec.Vec (U32 × U32)) :
    Body pureSignature (core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store) :=
  (Body.lift (parse.views.Input.context input2)).bind fun context2 =>
    (Body.lift (lift context2.deref)).bind fun c4 =>
      (Twin.Body.Kernel.parse.Input.stage_store input2 checks2 c4).bind fun a =>
        (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
            Body.lift (Result.ok (input2.t, replacement))).bind fun a1 =>
          (Body.lift (lift context2.deref)).bind fun c5 =>
            (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 ps)).bind fun v2 =>
              (Twin.Body.Kernel.check.Checker.continuing cfg a1.1 input2.env c5 a.1 v2 unsafe_ saved_locals1
                  saved_binders1).bind fun ck4 =>
                (Twin.Body.Kernel.inductive.eliminates_only_into_prop ck4 inds ctors params.deref res1').bind
                  fun a2 =>
                  (if _ : Slice.len inds = 1#usize then
                    (Twin.Body.Kernel.universe.Terms.level_eq a2.2.en.t res1' 0#u32).bind fun b0 =>
                      Body.lift
                        (if b0 = true then
                          have i5 := Slice.len ctors
                          if i5 = 1#usize then do
                            let c6 ← Slice.index_usize ctors 0#usize
                            Result.ok (a2.2, decide (c6.fields = 0#usize))
                          else Result.ok (a2.2, false)
                        else Result.ok (a2.2, false))
                  else Body.lift (Result.ok (a2.2, false))).bind fun a3 =>
                    (Body.lift a3.1.into_parts).bind fun a4 =>
                      core.result.Result.casesOn a2.1
                        (fun val2 =>
                          (Twin.Body.Kernel.inductive.declare_constructors { input2 with t := a4.1 } ctors np).bind
                            fun decl =>
                            core.result.Result.casesOn decl.1
                              (fun _ =>
                                (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 ps)).bind fun recps =>
                                  (if _ : val2 = true then Body.lift (Result.ok (decl.2, recps, 0#u32))
                                   else
                                    (Twin.Body.Kernel.inductive.fresh_universe decl.2.env ps.deref).bind fun a5 =>
                                      (Body.lift (alloc.vec.Vec.insert recps 0#usize a5.1)).bind fun recps2 =>
                                        (Twin.Body.Kernel.term.Terms.level decl.2.t (.Param a5.1)).bind fun a6 =>
                                          Body.lift (Prod.casesOn (motive := fun _ => Result _) a6 fun elim1 t8 =>
                                            Result.ok ({ decl.2 with t := t8, env := a5.2 }, recps2, elim1))).bind fun a7 =>
                                    saveGenStage45Body cfg a7.1 a4.2 inds ctors shapes
                                      recnames a7.2.1 levels0 unsafe_ a3.2 rec1 refl1 res1' a7.2.2 idx1)
                              (fun e => Body.lift (Result.ok (core.result.Result.Err e, decl.2, a4.2))))
                        (fun e => Body.lift (Result.ok (core.result.Result.Err e, { input2 with t := a4.1 }, a4.2)))

private theorem generate_inner_stage3_during_save {cfg : limits.Config} {s₀ s s₁ cur out : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params levels0 : alloc.vec.Vec U32} {recnames : Slice U32}
    {unsafe_ rec1 refl1 : Bool} {np : Usize} {res1' : U32} {idx1 : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {saved_locals1 : alloc.vec.Vec (U32 × Option U32)} {saved_binders1 : alloc.vec.Vec (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hsJ : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hbaseTable : EnvRows s₁.env rowsIn) (hbaseCaches : RepCachesFailed s₁)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hpar : ∀ v ∈ params.val, v.val < termLen cur.t.scope)
    (hls : ∀ l ∈ levels0.val, l.val < arenaLen cur.t.u.levels)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen cur.t.scope)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen cur.env.names)
    (hlocs : ∀ p ∈ saved_locals1.val, p.1.val < termLen cur.t.scope ∧ ∀ v, p.2 = some v → v.val < termLen cur.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (saveGenStage3Body cfg cur checks inds ctors ps params levels0 recnames unsafe_ rec1 refl1 np res1' idx1
        shapes saved_locals1 saved_binders1).eval
      (saveGenStage3Body cfg cur checks inds ctors ps params levels0 recnames unsafe_ rec1 refl1 np res1' idx1
        shapes saved_locals1 saved_binders1).entry q = .ok ((r, out, outStore), rest)) :
    (∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out outStore ∧ ArenasExtend cur out) ∧
      (∀ gen rec refl res idx, r = .Ok (gen, rec, refl, res, idx) →
        res = res1' ∧ idx = idx1 ∧
        ∀ d ∈ gen.val, DeclHandlesIn out.t d ∧ DeclNamesIn (arenaLen out.env.names) d ∧
          d.name ∈ recnames.val) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  dsimp only [saveGenStage3Body] at run
  obtain ⟨ctx2, hctx2, run⟩ := body_bind_lift_ok run
  obtain ⟨c4, hc4, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx2; cases Result.ok_injective hctx2
  simp only [lift] at hc4; cases Result.ok_injective hc4
  obtain ⟨⟨st2, _⟩, _, st2Run, run⟩ := body_bind_ok run
  obtain ⟨_, hst2P, hst2L, hst2M, leg1⟩ := save_stage_store_step h legal st2Run
  obtain ⟨⟨t5, _⟩, _, t2Run, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 t2Run
  obtain ⟨c5, hc5, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc5; cases Result.ok_injective hc5
  obtain ⟨v2, hv2, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv2
  cases Result.ok_injective hv2
  obtain ⟨ck4, _, ck4Run, run⟩ := body_bind_ok run
  obtain ⟨_, _, hwf4, hphys4, _, hmode4, hhints4, hct4, hcev4, leg3⟩ :=
    save_checker_continuing_entry h hst2P hst2L hst2M hps hlocs leg2 ck4Run
  obtain ⟨⟨only_prop, ck5⟩, _, eRun, run⟩ := body_bind_ok run
  obtain ⟨hpost5, leg4⟩ := eliminates_only_into_prop_twin_phys (rows := rowsMid) hwf4 hphys4.terms hmode4 hhints4
    (fun c hc => by rw [hct4]; exact (hwf.2 c hc).1.1)
    (fun v hv => by rw [hct4]; exact hpar v (by simpa [alloc.vec.Vec.deref] using hv)) leg3 eRun
  obtain ⟨⟨ck6, kFlag⟩, midK, kRun, run⟩ := body_bind_ok run
  have ⟨hck6Eq, leg5⟩ : ck6 = ck5 ∧ AllReplies (LegalReply pureClosures own) midK := by
    by_cases hlen : Slice.len inds = 1#usize
    · replace kRun := (body_dite_pos hlen).symm.trans kRun
      obtain ⟨b0, _, eqRun, kRun⟩ := body_bind_ok kRun
      obtain ⟨_, preEq⟩ := body_prefix _ _ eqRun
      obtain ⟨hret, rfl⟩ := body_lift_ok kRun
      have legK := allReplies_suffix (preEq ▸ leg4)
      cases b0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hret
        exact ⟨(Prod.mk.inj (Result.ok_injective hret)).1.symm, legK⟩
      | true =>
        simp only [↓reduceIte] at hret
        split at hret
        · obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          exact ⟨(Prod.mk.inj (Result.ok_injective hret)).1.symm, legK⟩
        · exact ⟨(Prod.mk.inj (Result.ok_injective hret)).1.symm, legK⟩
    · replace kRun := (body_dite_neg hlen).symm.trans kRun
      obtain ⟨hret, rfl⟩ := body_lift_ok kRun
      exact ⟨(Prod.mk.inj (Result.ok_injective hret)).1.symm, leg4⟩
  subst hck6Eq
  obtain ⟨⟨t6, checks3⟩, hinto3, run⟩ := body_bind_lift_ok run
  obtain ⟨h3, hgrow3, _, _⟩ := h.of_checker_twin_phys hct4 hcev4 hphys4.names hpost5 hinto3
  cases only_prop with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨⟨rowsMid, h3, hgrow3⟩, (fun _ _ _ _ _ hc => by cases hc), leg5⟩
  | Ok val2 =>
    obtain ⟨⟨rD, declared⟩, _, dRun, run⟩ := body_bind_ok run
    have hd := inductive.declare_constructors_src h3.store.keys.tables.1 h3.store.nameMap h3.store.declMap
      h3.views.closures leg5 dRun
    obtain ⟨_, preD⟩ := body_prefix _ _ dRun
    have legD := allReplies_suffix (preD ▸ leg5)
    have hctors : ∀ c ∈ ctors.val, CtorHandlesIn t6 c ∧ CtorNamesIn (arenaLen cur.env.names) c :=
      fun c hc => ⟨declHandlesIn_of_prefix (hwf.2 c hc).1 h.store.terms h3.store.terms hgrow3.1, (hwf.2 c hc).2⟩
    obtain ⟨rowsD, hD, -, hnD, growD⟩ := h3.of_declare_constructors hctors hd
    cases rD with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨⟨rowsD, hD, hgrow3.trans growD⟩, (fun _ _ _ _ _ hc => by cases hc), legD⟩
    | Ok uD =>
      cases uD
      have hpsD : ∀ p ∈ ps.val, p.val < arenaLen declared.env.names := by rw [hnD]; exact hps
      obtain ⟨recps, hrecps, run⟩ := body_bind_lift_ok run
      rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hrecps
      cases Result.ok_injective hrecps
      obtain ⟨⟨input7, recps1, elim⟩, midF, fRun, run⟩ := body_bind_ok run
      have hstepF : SaveGenState s₀ s saved g s₁ rowsIn rowsD input7 checks3 ∧
          ArenasExtend declared input7 ∧
          (∀ p ∈ recps1.val, p.val < arenaLen input7.env.names) ∧
          elim.val < arenaLen input7.t.u.levels ∧
          AllReplies (LegalReply pureClosures own) midF := by
        by_cases hval2 : val2 = true
        · replace fRun := (body_dite_pos hval2).symm.trans fRun
          obtain ⟨hret, rfl⟩ := body_lift_ok fRun
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨hD, ArenasExtend.refl _, hpsD, hD.store.terms.levels.mem.some_lt hD.store.terms.levels.zeroAt0, legD⟩
        · replace fRun := (body_dite_neg hval2).symm.trans fRun
          obtain ⟨⟨n0, e1⟩, _, frRun, fRun⟩ := body_bind_ok fRun
          obtain ⟨hfresh, _, _⟩ := inductive.fresh_universe_src hD.store.keys.tables.1.base
            hD.store.keys.tables.2.1.base hD.store.nameIntern hD.store.nameMap legD frRun
          obtain ⟨_, preFr⟩ := body_prefix _ _ frRun
          have legF1 := allReplies_suffix (preFr ▸ legD)
          obtain ⟨recps2, hins, fRun⟩ := body_bind_lift_ok fRun
          obtain ⟨⟨elim1, t8⟩, _, lvRun, fRun⟩ := body_bind_ok fRun
          have hlv := term.Terms.level_src hD.store.terms.levels.mem hD.store.levelMap legF1 lvRun
          obtain ⟨_, preLv⟩ := body_prefix _ _ lvRun
          have legF2 := allReplies_suffix (preLv ▸ legF1)
          obtain ⟨hret, rfl⟩ := body_lift_ok fRun
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          obtain ⟨hD', hgrowF, hnBound, helimBound⟩ := hD.of_fresh_universe_level hsJ hfresh hlv
          have hnsLe := arenaLen_le_of_extends hD.store.keys.tables.1 hD'.store.keys.tables.1 hgrowF.2.2.2.2.1
          have hrecps2 : ∀ p ∈ recps1.val, p.val < arenaLen e1.names := by
            have hv := Layered.Check.vec_insert_zero hins
            intro p hp
            rw [hv, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact hnBound
            · exact (hpsD p hp').trans_le hnsLe
          exact ⟨hD', hgrowF, hrecps2, helimBound, legF2⟩
      obtain ⟨h4, hgrowF, hrecp4, helim4, leg6⟩ := hstepF
      have hgrow34 := (hgrow3.trans growD).trans hgrowF
      have hnsLe34 := arenaLen_le_of_extends h.store.keys.tables.1 h4.store.keys.tables.1 hgrow34.2.2.2.2.1
      have htmLe34 := arenaLen_le_of_extends h.store.terms.store.terms.store.packed
        h4.store.terms.store.terms.store.packed hgrow34.2.2.1.packed
      have hlvLe34 := arenaLen_le_of_extends h.store.terms.levels.mem h4.store.terms.levels.mem hgrow34.2.2.2.1
      have hwf4 : BlockInputsWF input7 inds.val ctors.val :=
        hwf.grow_bounds htmLe34 hlvLe34 hnsLe34
      obtain ⟨⟨rows', hFin, hgrow45⟩, hgenOk, legFin⟩ := generate_inner_stage45_during_save h4 hbaseTable hbaseCaches
        hwf4 (fun sh hs o ho e n hn => (hsh sh hs o ho e n hn).trans_le htmLe34)
        (fun n hn => (hrecn n hn).trans_le hnsLe34) hrecp4 (fun l hl => (hls l hl).trans_le hlvLe34)
        helim4 leg6 run
      exact ⟨⟨rows', hFin, hgrow34.trans hgrow45⟩, hgenOk, legFin⟩

private noncomputable def saveGenStage2Body (cfg : limits.Config) (input1 : parse.Input) (checks1 : nbe.Store)
    (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (ps params levels0 names0 : alloc.vec.Vec U32) (recnames : Slice U32)
    (unsafe_ rec1 : Bool) (np : Usize) (res1' : U32) (idx1 : alloc.vec.Vec U32)
    (saved_locals : alloc.vec.Vec (U32 × Option U32)) (saved_binders : alloc.vec.Vec (U32 × U32)) :
    Body pureSignature (core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store) :=
  (Body.lift (parse.views.Input.context input1)).bind fun context1 =>
    (Body.lift (lift context1.deref)).bind fun c2 =>
      (Twin.Body.Kernel.parse.Input.stage_store input1 checks1 c2).bind fun a =>
        (Twin.Body.Kernel.term.Terms.Insts.CoreDefaultDefault.default.bind fun replacement =>
            Body.lift (Result.ok (input1.t, replacement))).bind fun a1 =>
          (Body.lift (lift context1.deref)).bind fun c3 =>
            (Body.lift (alloc.vec.CloneVec.clone core.clone.CloneU32 ps)).bind fun v1 =>
              (Twin.Body.Kernel.check.Checker.continuing cfg a1.1 input1.env c3 a.1 v1 unsafe_ saved_locals
                  saved_binders).bind fun ck2 =>
                (Twin.Body.Kernel.inductive.check_ctors ck2 ctors inds params.deref levels0.deref res1'
                    names0.deref inductive.Fields.Positive).bind fun a2 =>
                  (Body.lift (nbe.Engine.impl.locals a2.2.en)).bind fun s8 =>
                    (Body.lift (alloc.slice.Slice.to_vec (BuiltinClone (U32 × Option U32)) s8)).bind
                      fun saved_locals1 =>
                      (Body.lift (alloc.vec.CloneVec.clone (BuiltinClone (U32 × U32))
                        a2.2.en.local_binders)).bind fun saved_binders1 =>
                        (Body.lift a2.2.into_parts).bind fun a3 =>
                          core.result.Result.casesOn a2.1
                            (fun val1 =>
                              saveGenStage3Body cfg { input1 with t := a3.1 } a3.2 inds ctors ps params levels0 recnames
                                unsafe_ rec1 val1.1 np res1' idx1 val1.2 saved_locals1 saved_binders1)
                            (fun e =>
                              Body.lift (Result.ok (core.result.Result.Err e, { input1 with t := a3.1 }, a3.2)))

private theorem check_ctors_ok_shapes {cfg : limits.Config} {cur : parse.Input} {rowsMid : U32 → Option env.Decl}
    {ck2 ck3 : check.Checker} {tok2 : limits.CancelToken} {st1 : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params levels0 names0 : alloc.vec.Vec U32} {unsafe_ refl1 : Bool} {res1' : U32}
    {saved_locals : alloc.vec.Vec (U32 × Option U32)} {saved_binders : alloc.vec.Vec (U32 × U32)}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))} {t4 : term.Terms}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hcont2 : check.Checker.continuing cfg cur.t cur.env cur.context.deref st1 ps unsafe_ saved_locals saved_binders =
      .ok (withTokenChecker tok2 ck2))
    (hwf2 : EvalTransferWF ck2.en) (hphys2 : EnginePhysOK rowsMid ck2.en)
    (hhh2 : EnvHandlesIn ck2.en.t rowsMid)
    (hct2 : ck2.en.t = cur.t) (ht4Eq : t4 = ck3.en.t)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hpar : ∀ v ∈ params.val, v.val < termLen cur.t.scope)
    (hls : ∀ l ∈ levels0.val, l.val < arenaLen cur.t.u.levels)
    (hres : res1'.val < arenaLen cur.t.u.levels)
    (leg3 : AllReplies (LegalReply pureClosures own) q)
    (cRun : (Twin.Body.Kernel.inductive.check_ctors ck2 ctors inds params.deref levels0.deref res1'
      names0.deref inductive.Fields.Positive).eval
      (Twin.Body.Kernel.inductive.check_ctors ck2 ctors inds params.deref levels0.deref res1'
      names0.deref inductive.Fields.Positive).entry q = .ok ((.Ok (refl1, shapes), ck3), rest)) :
    ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen t4.scope := by
  have hab2 : ck2.en.aborted = false := by
    have hct0 := hcont2; unfold check.Checker.continuing at hct0
    obtain ⟨en, hnew, hct0⟩ := bind_eq_ok hct0
    obtain ⟨en1, hinit, hct0⟩ := bind_eq_ok hct0
    have hckEn := congrArg check.Checker.en (Result.ok_injective hct0)
    have := congrArg nbe.Engine.aborted hckEn
    have hab : en1.aborted = false := by
      unfold nbe.Engine.initialize_locals at hinit
      obtain ⟨_, _, hinit⟩ := bind_eq_ok hinit
      obtain ⟨_, _, hinit⟩ := bind_eq_ok hinit
      cases Result.ok_injective hinit
      unfold nbe.Engine.new at hnew; unwind hnew
      all_goals (cases Result.ok_injective hnew; rfl)
    exact this.symm.trans hab
  obtain ⟨b, hsrc, hbEq, -⟩ := FalsePollSim.accepted
    (inductive_check_ctors_false_poll_sim tok2 hwf2 _ _ _ cRun)
    (inductive_check_ctors_success hab2 _ _ _ cRun) leg3 ⟨(refl1, shapes), rfl⟩
  have hbEq' : b = (.Ok (refl1, shapes), withTokenChecker tok2 ck3) := hbEq.1
  rw [hbEq'] at hsrc
  have hphys2t : EnginePhysOK rowsMid (withTokenChecker tok2 ck2).en :=
    ⟨⟨hphys2.terms.terms, hphys2.terms.storeTerms, hphys2.terms.locals, hphys2.terms.frozen,
      hphys2.terms.failureExpr⟩,
     ⟨hphys2.names.tNames, hphys2.names.storeNames, hphys2.names.envRows, hphys2.names.envNames,
      hphys2.names.keys, hphys2.names.known, hphys2.names.ctxNames, hphys2.names.params,
      hphys2.names.failureNames⟩⟩
  obtain ⟨_, _, _, hbd⟩ := check_ctors_phys_frame hphys2t hhh2
    (fun c hc => by change CtorHandlesIn ck2.en.t c; rw [hct2]; exact (hwf.2 c hc).1)
    (fun i hi => by change IndHandlesIn ck2.en.t i; rw [hct2]; exact (hwf.1 i hi).1)
    (fun v hv => by change v.val < termLen ck2.en.t.scope; rw [hct2]; exact hpar v (by simpa [alloc.vec.Vec.deref] using hv))
    (fun l hl => by change l.val < arenaLen ck2.en.t.u.levels; rw [hct2]; exact hls l (by simpa [alloc.vec.Vec.deref] using hl))
    (by change res1'.val < arenaLen ck2.en.t.u.levels; rw [hct2]; exact hres) hsrc
  rw [ht4Eq]; exact hbd refl1 shapes rfl

private theorem generate_inner_stage2_during_save {cfg : limits.Config} {s₀ s s₁ cur out : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params levels0 names0 : alloc.vec.Vec U32} {recnames : Slice U32}
    {unsafe_ rec1 : Bool} {np : Usize} {res1' : U32} {idx1 : alloc.vec.Vec U32}
    {saved_locals : alloc.vec.Vec (U32 × Option U32)} {saved_binders : alloc.vec.Vec (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hsJ : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hbaseTable : EnvRows s₁.env rowsIn) (hbaseCaches : RepCachesFailed s₁)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hpar : ∀ v ∈ params.val, v.val < termLen cur.t.scope)
    (hls : ∀ l ∈ levels0.val, l.val < arenaLen cur.t.u.levels)
    (hres : res1'.val < arenaLen cur.t.u.levels)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen cur.env.names)
    (hlocs : ∀ p ∈ saved_locals.val, p.1.val < termLen cur.t.scope ∧ ∀ v, p.2 = some v → v.val < termLen cur.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (saveGenStage2Body cfg cur checks inds ctors ps params levels0 names0 recnames unsafe_ rec1 np res1' idx1
        saved_locals saved_binders).eval
      (saveGenStage2Body cfg cur checks inds ctors ps params levels0 names0 recnames unsafe_ rec1 np res1' idx1
        saved_locals saved_binders).entry q = .ok ((r, out, outStore), rest)) :
    (∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out outStore ∧ ArenasExtend cur out) ∧
      (∀ gen rec refl res idx, r = .Ok (gen, rec, refl, res, idx) →
        res = res1' ∧ idx = idx1 ∧
        ∀ d ∈ gen.val, DeclHandlesIn out.t d ∧ DeclNamesIn (arenaLen out.env.names) d ∧
          d.name ∈ recnames.val) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  dsimp only [saveGenStage2Body] at run
  obtain ⟨ctx1, hctx1, run⟩ := body_bind_lift_ok run
  obtain ⟨c2, hc2, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx1; cases Result.ok_injective hctx1
  simp only [lift] at hc2; cases Result.ok_injective hc2
  obtain ⟨⟨st1, _⟩, _, st1Run, run⟩ := body_bind_ok run
  obtain ⟨_, hst1P, hst1L, hst1M, leg1⟩ := save_stage_store_step h legal st1Run
  obtain ⟨⟨t3, _⟩, _, t1Run, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 t1Run
  obtain ⟨c3, hc3, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc3; cases Result.ok_injective hc3
  obtain ⟨v1, hv1, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv1
  cases Result.ok_injective hv1
  obtain ⟨ck2, _, ck2Run, run⟩ := body_bind_ok run
  obtain ⟨tok2, hcont2, hwf2, hphys2, hhh2, hmode2, hhints2, hct2, hcev2, leg3⟩ :=
    save_checker_continuing_entry h hst1P hst1L hst1M hps hlocs leg2 ck2Run
  obtain ⟨⟨checked, ck3⟩, _, cRun, run⟩ := body_bind_ok run
  obtain ⟨hpost3, leg4⟩ := check_ctors_twin_phys (rows := rowsMid) hwf2 hphys2 hhh2 hmode2 hhints2
    (fun c hc => by rw [hct2]; exact (hwf.2 c hc).1.1)
    (fun v hv => by rw [hct2]; exact hpar v (by simpa [alloc.vec.Vec.deref] using hv)) leg3 cRun
  obtain ⟨s8, hs8, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_locals1, hsl1, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_binders1, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t4, checks2⟩, hinto2, run⟩ := body_bind_lift_ok run
  obtain ⟨h2, hgrow2, ht4Eq, _⟩ := h.of_checker_twin_phys hct2 hcev2 hphys2.names hpost3 hinto2
  cases checked with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨⟨rowsMid, h2, hgrow2⟩, (fun _ _ _ _ _ hc => by cases hc), leg4⟩
  | Ok val2 =>
    obtain ⟨refl1, shapes⟩ := val2
    have hlocs1 : ∀ p ∈ saved_locals1.val, p.1.val < termLen t4.scope ∧
        ∀ v, p.2 = some v → v.val < termLen t4.scope := by
      unfold nbe.Engine.impl.locals at hs8; cases Result.ok_injective hs8
      have htv : saved_locals1.val = ck3.en.locals.val := by
        have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) ck3.en.locals.deref (fun _ _ => rfl)
        rw [hsl1, WP.spec_ok] at hsp
        exact (congrArg Slice.val hsp).symm.trans (vec_deref_val ck3.en.locals)
      rw [htv, ht4Eq]; exact hpost3.phys.1.locals
    have hshapes : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen t4.scope :=
      check_ctors_ok_shapes hcont2 hwf2 hphys2 hhh2 hct2 ht4Eq hwf hpar hls hres leg3 cRun
    have htmLe2 := arenaLen_le_of_extends h.store.terms.store.terms.store.packed
      h2.store.terms.store.terms.store.packed hgrow2.2.2.1.packed
    have hlvLe2 := arenaLen_le_of_extends h.store.terms.levels.mem h2.store.terms.levels.mem hgrow2.2.2.2.1
    have hwf3 : BlockInputsWF { cur with t := t4 } inds.val ctors.val :=
      hwf.grow_bounds htmLe2 hlvLe2 (Nat.le_refl _)
    obtain ⟨⟨rows', hFin, hgrow35⟩, hgenOk, legFin⟩ := generate_inner_stage3_during_save h2 hsJ hbaseTable hbaseCaches
      hwf3 hps
      (fun v hv => (hpar v hv).trans_le htmLe2)
      (fun l hl => (hls l hl).trans_le hlvLe2)
      hshapes hrecn
      hlocs1 leg4 run
    exact ⟨⟨rows', hFin, hgrow2.trans hgrow35⟩, hgenOk, legFin⟩

private theorem generate_inner_stage1_ok_bounds {cfg : limits.Config} {s₀ s s₁ cur : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks st0 : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params idx1 : alloc.vec.Vec U32} {np : Usize} {unsafe_ : Bool} {res1' : U32}
    {t1 t2 : term.Terms} {ck0 ck1 : check.Checker} {own : Option InputId} {q mid0 mid1 : Cursor pureSignature}
    (h0 : SaveGenState s₀ s saved g s₁ rowsIn rowsMid { cur with t := t1 } checks)
    (hwfAt0 : BlockInputsWF { cur with t := t1 } inds.val ctors.val)
    (hpsIn : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hst0P : StorePhysOK st0 t1.scope cur.env.names)
    (hst0L : ArenaWF st0.u.levels) (hst0M : Layered.Nbe.LevelMapFlatOK st0.u)
    (ht2Eq : t2 = ck1.en.t) (leg3 : AllReplies (LegalReply pureClosures own) q)
    (ck0Run : (Twin.Body.Kernel.check.Checker.with_safety cfg t1 cur.env cur.context.deref st0 ps unsafe_).eval
      (Twin.Body.Kernel.check.Checker.with_safety cfg t1 cur.env cur.context.deref st0 ps unsafe_).entry q =
        .ok (ck0, mid0))
    (fRun : (Twin.Body.Kernel.inductive.check_formers_and_domains ck0 inds ctors np (alloc.vec.Vec.new U32)).eval
      (Twin.Body.Kernel.inductive.check_formers_and_domains ck0 inds ctors np (alloc.vec.Vec.new U32)).entry mid0 =
        .ok ((.Ok (res1', idx1), ck1, params), mid1)) :
    (∀ v ∈ params.val, v.val < termLen t2.scope) ∧
      res1'.val < arenaLen t2.u.levels ∧ (∀ l ∈ idx1.val, l.val < arenaLen t2.u.levels) := by
  have sec1Run := body_bind_eval_of
    (g := fun ck => Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np (alloc.vec.Vec.new U32))
    ck0Run fRun
  obtain ⟨b1, hsec1, ⟨tok1, hb1, _⟩, -⟩ :=
    check_formers_and_domains_section_accepted h0.termsFlat h0.store.levelMap h0.store.keys.tables.1
      h0.store.declMap h0.store.nameMap hst0L hst0M leg3 sec1Run ⟨(res1', idx1), rfl⟩
  have hb1' : b1 = (.Ok (res1', idx1), withTokenChecker tok1 ck1, params) := hb1
  subst hb1'
  obtain ⟨ck0s, hws0Src, hcfSrc⟩ := bind_eq_ok hsec1
  have hck0sPhys : EnginePhysOK rowsMid ck0s.en ∧ ck0s.en.t = t1 ∧ ck0s.en.env = cur.env := by
    have hws0 := hws0Src
    unfold check.Checker.with_safety at hws0
    obtain ⟨sel, hnl, hws0⟩ := bind_eq_ok hws0
    obtain ⟨en, hnew, hws0⟩ := bind_eq_ok hws0
    cases Result.ok_injective hws0
    have hsel : StorePhysOK sel t1.scope cur.env.names := by
      unfold nbe.Store.new_local_context at hnl
      iterate 3 obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
      cases Result.ok_injective hnl
      exact ⟨⟨hst0P.termsIn.1, hst0P.termsIn.2⟩, ⟨hst0P.names.lvlNames, hst0P.names.valNames⟩⟩
    obtain ⟨ht0, he0, -⟩ := engine_new_fields hnew
    exact ⟨engine_new_phys_ok h0.store.terms h0.store.termNames h0.store.envRows h0.store.envNames
      h0.store.keys h0.ctxNames hsel hpsIn (fun _ hc => by cases hc) hnew, ht0, he0⟩
  unfold inductive.check_formers_and_domains at hcfSrc
  obtain ⟨⟨rf, ckf, psf⟩, htf, hcfSrc⟩ := bind_eq_ok hcfSrc
  obtain ⟨hpf, hpref, _, hpsf, hokf⟩ := check_type_formers_frame hck0sPhys.1
    (fun ind hi => by rw [hck0sPhys.2.1]; exact (hwfAt0.1 ind hi).1)
    (by simp [alloc.vec.Vec.new]) htf
  cases rf with
  | Err _ => cases Result.ok_injective hcfSrc
  | Ok valf =>
    obtain ⟨resf, idxf⟩ := valf
    obtain ⟨hresf, _, hidxf⟩ := hokf resf idxf rfl
    obtain ⟨⟨rd, ckd⟩, hdom, hcfSrc⟩ := bind_eq_ok hcfSrc
    obtain ⟨hpd, hpred, _⟩ := check_ctor_param_domains_frame hpf
      (fun c hc => declHandlesIn_of_prefix (by rw [hck0sPhys.2.1]; exact (hwfAt0.2 c hc).1)
        hck0sPhys.1.terms.terms hpf.terms.terms hpref)
      (fun v hv => hpsf v (by simpa [alloc.vec.Vec.deref] using hv)) hdom
    cases rd with
    | Err _ => cases Result.ok_injective hcfSrc
    | Ok ud =>
      cases ud
      obtain ⟨h1', h23'⟩ := Prod.mk.inj (Result.ok_injective hcfSrc)
      obtain ⟨h2', h3'⟩ := Prod.mk.inj h23'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj h1')
      subst h3'
      have htEq : ckd.en.t = t2 := by
        have := congrArg (fun c : check.Checker => c.en.t) h2'
        simpa [withTokenChecker, withToken, ht2Eq] using this
      have htmLeD := (terms_prefix_lens hpf.terms.terms hpd.terms.terms hpred).1
      have hlvLeD := (terms_prefix_lens hpf.terms.terms hpd.terms.terms hpred).2
      rw [← htEq]
      exact ⟨fun v hv => (hpsf v hv).trans_le htmLeD, hresf.trans_le hlvLeD,
        fun l hl => (hidxf l hl).trans_le hlvLeD⟩

private theorem generate_inner_during_save_twin_frame {cfg : limits.Config} {s₀ s s₁ cur out : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hsJ : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hbaseTable : EnvRows s₁.env rowsIn) (hbaseCaches : RepCachesFailed s₁)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen cur.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate_inner cur cfg checks inds ctors recnames).eval
      (Twin.Body.Kernel.inductive.generate_inner cur cfg checks inds ctors recnames).entry q =
        .ok ((r, out, outStore), rest)) :
    (∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out outStore ∧ ArenasExtend cur out) ∧
      (∀ gen rec refl res idx, r = .Ok (gen, rec, refl, res, idx) →
        res.val < arenaLen out.t.u.levels ∧ (∀ lv ∈ idx.val, lv.val < arenaLen out.t.u.levels) ∧
        ∀ d ∈ gen.val, DeclHandlesIn out.t d ∧ DeclNamesIn (arenaLen out.env.names) d ∧
          d.name ∈ recnames.val) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.generate_inner.eq_body] at run
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  obtain ⟨m0, hm0, run⟩ := body_bind_lift_ok run
  obtain ⟨names0, hnames0, run⟩ := body_bind_lift_ok run
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  obtain ⟨i2, hi2, run⟩ := body_bind_lift_ok run
  obtain ⟨ps, hps, run⟩ := body_bind_lift_ok run
  have hi2Mem : i2 ∈ inds.val := List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hi2)
  have hpsEq : ps.val = i2.d.params.val := by
    rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hps
    cases Result.ok_injective hps; rfl
  have hpsIn : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names := fun p hp =>
    (hwf.1 i2 hi2Mem).2.1.2.1 p (hpsEq ▸ hp)
  have hnames0In : ∀ n ∈ names0.val, n.val < arenaLen cur.env.names := by
    unfold core.slice.Slice.iter at hit0; cases Result.ok_injective hit0
    simp only [core.iter.traits.iterator.Iterator.map.default] at hm0; cases Result.ok_injective hm0
    have hmv := Layered.Check.collect_map_slice (g := fun ind : inductive.Ind => ind.d.name)
      (fun c _ => ⟨c, rfl⟩) hnames0
    intro n hn
    rw [hmv, List.mem_map] at hn
    obtain ⟨ind, hind, rfl⟩ := hn
    exact (hwf.1 ind (by simpa [sliceRest] using hind)).2.1.1
  obtain ⟨⟨levels0, t0⟩, _, plRun, run⟩ := body_bind_ok run
  have hpl := term.Terms.param_levels_src h.store.terms.levels.mem h.store.levelMap legal plRun
  obtain ⟨_, prePl⟩ := body_prefix _ _ plRun
  have leg1 := allReplies_suffix (prePl ▸ legal)
  obtain ⟨h0, hgrow0, hls0⟩ := h.of_param_levels (fun p hp => hpsIn p (by simpa [alloc.vec.Vec.deref] using hp)) hpl
  obtain ⟨i3, _, run⟩ := body_bind_lift_ok run
  obtain ⟨ctx0, hctx0, run⟩ := body_bind_lift_ok run
  obtain ⟨c0, hc0, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx0; cases Result.ok_injective hctx0
  simp only [lift] at hc0; cases Result.ok_injective hc0
  obtain ⟨⟨st0, _⟩, _, st0Run, run⟩ := body_bind_ok run
  obtain ⟨_, hst0P, hst0L, hst0M, leg2⟩ := save_stage_store_step h0 leg1 st0Run
  obtain ⟨⟨t1, _⟩, _, t0Run, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg3⟩ := save_take_terms_step leg2 t0Run
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc1; cases Result.ok_injective hc1
  obtain ⟨v0, hv0, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
  cases Result.ok_injective hv0
  obtain ⟨ck0, _, ck0Run, run⟩ := body_bind_ok run
  obtain ⟨hwf0, hphys0, _, hmode0, hhints0, hct0, hcev0, leg4⟩ :=
    save_checker_with_safety_entry h0 hst0P hst0L hst0M hpsIn leg3 ck0Run
  obtain ⟨⟨res1, ck1, params⟩, _, fRun, run⟩ := body_bind_ok run
  have hwfAt0 : BlockInputsWF { cur with t := t1 } inds.val ctors.val :=
    ⟨fun i hi => ⟨declHandlesIn_of_prefix (hwf.1 i hi).1 h.store.terms h0.store.terms hgrow0.1, (hwf.1 i hi).2⟩,
     fun c hc => ⟨declHandlesIn_of_prefix (hwf.2 c hc).1 h.store.terms h0.store.terms hgrow0.1, (hwf.2 c hc).2⟩⟩
  obtain ⟨hpost1, leg5⟩ := check_formers_and_domains_twin_phys (rows := rowsMid) hwf0 hphys0.terms hmode0 hhints0
    (fun c hc => by rw [hct0]; exact (hwfAt0.2 c hc).1.1)
    (by simp [alloc.vec.Vec.new]) leg4 fRun
  obtain ⟨s1, hs1, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_locals, hsl, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_binders, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t2, checks1⟩, hinto1, run⟩ := body_bind_lift_ok run
  obtain ⟨h1, hgrow1, ht2Eq, _⟩ := h0.of_checker_twin_phys hct0 hcev0 hphys0.names hpost1 hinto1
  cases res1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨⟨rowsMid, h1, hgrow0.trans hgrow1⟩, (fun _ _ _ _ _ hc => by cases hc), leg5⟩
  | Ok val1 =>
    obtain ⟨res1', idx1⟩ := val1
    have hlocs0 : ∀ p ∈ saved_locals.val, p.1.val < termLen t2.scope ∧
        ∀ v, p.2 = some v → v.val < termLen t2.scope := by
      unfold nbe.Engine.impl.locals at hs1; cases Result.ok_injective hs1
      have htv : saved_locals.val = ck1.en.locals.val := by
        have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) ck1.en.locals.deref (fun _ _ => rfl)
        rw [hsl, WP.spec_ok] at hsp
        exact (congrArg Slice.val hsp).symm.trans (vec_deref_val ck1.en.locals)
      rw [htv, ht2Eq]; exact hpost1.phys.1.locals
    obtain ⟨hpar1, hres1, hidx1⟩ := generate_inner_stage1_ok_bounds h0 hwfAt0 hpsIn hst0P hst0L hst0M
      ht2Eq leg3 ck0Run fRun
    obtain ⟨rec1, _, recRun, run⟩ := body_bind_ok run
    obtain ⟨_, preR⟩ := body_prefix _ _ recRun
    have leg6 := allReplies_suffix (preR ▸ leg5)
    obtain ⟨⟨r1, input1⟩, _, d1Run, run⟩ := body_bind_ok run
    have hd1 := inductive.declare_checked_inductives_src h1.store.terms.levels.mem h1.store.keys.tables.1
      h1.store.nameMap h1.store.declMap h1.views.closures leg6 d1Run
    obtain ⟨_, preD1⟩ := body_prefix _ _ d1Run
    have leg7 := allReplies_suffix (preD1 ▸ leg6)
    have hwfAt1 : BlockInputsWF { cur with t := t2 } inds.val ctors.val :=
      ⟨fun i hi => ⟨declHandlesIn_of_prefix (hwfAt0.1 i hi).1 h0.store.terms h1.store.terms hgrow1.1, (hwfAt0.1 i hi).2⟩,
       fun c hc => ⟨declHandlesIn_of_prefix (hwfAt0.2 c hc).1 h0.store.terms h1.store.terms hgrow1.1, (hwfAt0.2 c hc).2⟩⟩
    obtain ⟨rows1, h2, ht2, hn2, hgrow2⟩ := h1.of_declare_checked_inductives hwfAt1
      (fun n hn => hnames0In n (by simpa [alloc.vec.Vec.deref] using hn)) hres1
      (fun l hl => hidx1 l (by simpa [alloc.vec.Vec.deref] using hl)) hd1
    cases r1 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨⟨rows1, h2, (hgrow0.trans hgrow1).trans hgrow2⟩, (fun _ _ _ _ _ hc => by cases hc), leg7⟩
    | Ok u1 =>
      cases u1
      dsimp only at run
      have hlvLe1 := arenaLen_le_of_extends h0.store.terms.levels.mem h1.store.terms.levels.mem hgrow1.2.2.2.1
      have hwf2 : BlockInputsWF input1 inds.val ctors.val :=
        ⟨fun i hi => by rw [ht2, hn2]; exact hwfAt1.1 i hi,
         fun c hc => by rw [ht2, hn2]; exact hwfAt1.2 c hc⟩
      obtain ⟨⟨rows', hFin, hgrow25⟩, hgenOk, legFin⟩ := generate_inner_stage2_during_save
        (inds := inds) (ctors := ctors) (ps := ps) (params := params) (levels0 := levels0) (names0 := names0)
        (recnames := recnames) (unsafe_ := i3.d.unsafe_) (rec1 := rec1) (np := i1.params) (res1' := res1')
        (idx1 := idx1) (saved_locals := saved_locals) (saved_binders := saved_binders)
        h2 hsJ hbaseTable hbaseCaches
        hwf2 (fun p hp => by rw [hn2]; exact hpsIn p hp)
        (fun v hv => by rw [ht2]; exact hpar1 v hv)
        (fun l hl => by rw [ht2]; exact (hls0 l hl).trans_le hlvLe1)
        (by rw [ht2]; exact hres1)
        (fun n hn => by rw [hn2]; exact hrecn n hn)
        (by rw [ht2]; exact hlocs0) leg7 run
      have hlvLe25 := arenaLen_le_of_extends h2.store.terms.levels.mem hFin.store.terms.levels.mem hgrow25.2.2.2.1
      have hres2 : res1'.val < arenaLen input1.t.u.levels := by rw [ht2]; exact hres1
      have hidx2 : ∀ lv ∈ idx1.val, lv.val < arenaLen input1.t.u.levels := fun lv hlv => by
        rw [ht2]; exact hidx1 lv hlv
      refine ⟨⟨rows', hFin, ((hgrow0.trans hgrow1).trans hgrow2).trans hgrow25⟩, ?_, legFin⟩
      intro gen rec refl res idx hok
      obtain ⟨rfl, rfl, hds⟩ := hgenOk gen rec refl res idx hok
      exact ⟨hres2.trans_le hlvLe25, fun lv hlv => (hidx2 lv hlv).trans_le hlvLe25, hds⟩

private theorem generate_during_save_twin_frame {cfg : limits.Config} {s₀ s s₁ cur out : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hsJ : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hbaseTable : EnvRows s₁.env rowsIn) (hbaseCaches : RepCachesFailed s₁)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen cur.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate cur cfg checks inds ctors recnames).eval
      (Twin.Body.Kernel.inductive.generate cur cfg checks inds ctors recnames).entry q =
        .ok ((r, out, outStore), rest)) :
    (∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out outStore ∧ ArenasExtend cur out) ∧
      (∀ gen rec refl res idx, r = .Ok (gen, rec, refl, res, idx) →
        res.val < arenaLen out.t.u.levels ∧ (∀ lv ∈ idx.val, lv.val < arenaLen out.t.u.levels) ∧
        ∀ d ∈ gen.val, DeclHandlesIn out.t d ∧ DeclNamesIn (arenaLen out.env.names) d ∧
          d.name ∈ recnames.val) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.generate.eq_body] at run
  obtain ⟨⟨r0, input1, checks1⟩, mid, innerRun, run⟩ := body_bind_ok run
  obtain ⟨r1, midM, mapRun, run⟩ := body_bind_ok run
  obtain ⟨hret, rfl⟩ := body_lift_ok run
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
  obtain ⟨hstate, hgenOk, leg1⟩ := generate_inner_during_save_twin_frame h hsJ hbaseTable hbaseCaches
    hwf hrecn legal innerRun
  obtain ⟨_, preMap⟩ := body_prefix _ _ mapRun
  have leg2 := allReplies_suffix (preMap ▸ leg1)
  cases r0 with
  | Err err =>
    obtain ⟨_, _, _, mapRun⟩ := body_bind_ok mapRun
    obtain ⟨hmapRet, _⟩ := body_lift_ok mapRun
    cases Result.ok_injective hmapRet
    exact ⟨hstate, (fun _ _ _ _ _ hc => by cases hc), leg2⟩
  | Ok val =>
    obtain ⟨hmapRet, _⟩ := body_lift_ok mapRun
    cases Result.ok_injective hmapRet
    exact ⟨hstate, hgenOk, leg2⟩

private theorem nestedWF_extend {nst : inductive.Nested} {a b : parse.Input}
    (hnst : NestedWF nst a) (htA : TermsPhysOK a.t) (htB : TermsPhysOK b.t)
    (hnA : ArenaWF a.env.names) (hnB : ArenaWF b.env.names)
    (hgrow : ArenasExtend a b) : NestedWF nst b := by
  have hnsLe := arenaLen_le_of_extends hnA hnB hgrow.2.2.2.2.1
  have htmLe := arenaLen_le_of_extends htA.store.terms.store.packed htB.store.terms.store.packed hgrow.2.2.1.packed
  have hlvLe := arenaLen_le_of_extends htA.levels.mem htB.levels.mem hgrow.2.2.2.1
  exact
    { terms :=
        { locals := fun p hp => ⟨(hnst.terms.locals p hp).1.trans_le htmLe,
            fun v hv => ((hnst.terms.locals p hp).2 v hv).trans_le htmLe⟩
          params := fun p hp => (hnst.terms.params p hp).trans_le htmLe
          levels := fun l hl => (hnst.terms.levels l hl).trans_le hlvLe
          inds := fun i hi => declHandlesIn_of_prefix (hnst.terms.inds i hi) htA htB hgrow.1
          ctors := fun c hc => declHandlesIn_of_prefix (hnst.terms.ctors c hc) htA htB hgrow.1
          mapping := fun p hp => (hnst.terms.mapping p hp).trans_le htmLe
          groups := hnst.terms.groups
          replaced := fun p hp => ⟨(hnst.terms.replaced p hp).1.trans_le htmLe,
            (hnst.terms.replaced p hp).2.trans_le htmLe⟩ }
      noLocalNames := hnst.noLocalNames
      ps := fun p hp => (hnst.ps p hp).trans_le hnsLe
      inds := fun i hi => ⟨declNamesIn_mono (hnst.inds i hi).1 hnsLe,
        ⟨fun c hc => ((hnst.inds i hi).2.1 c hc).trans_le hnsLe,
         fun n hn => ((hnst.inds i hi).2.2 n hn).trans_le hnsLe⟩⟩
      indNames := fun n hn => (hnst.indNames n hn).trans_le hnsLe
      ctors := fun c hc => ⟨declNamesIn_mono (hnst.ctors c hc).1 hnsLe, (hnst.ctors c hc).2.trans_le hnsLe⟩
      mappingNames := fun p hp => (hnst.mappingNames p hp).trans_le hnsLe
      ctorMapping := fun t ht => ⟨(hnst.ctorMapping t ht).1.trans_le hnsLe,
        (hnst.ctorMapping t ht).2.1.trans_le hnsLe, (hnst.ctorMapping t ht).2.2.trans_le hnsLe⟩
      skipNames := fun n hn => (hnst.skipNames n hn).trans_le hnsLe }

private theorem SaveGenState.of_terms_only_step {s₀ s s₁ cur nxt : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn rowsMid : U32 → Option env.Decl}
    {checks : nbe.Store}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsMid cur checks)
    (hshape : nxt = { cur with t := nxt.t })
    (hgrow : ArenasExtend cur nxt)
    (hstore : RepStoreCoreDuringSave s saved nxt rowsMid)
    (hpack : BlockPackedFrame cur nxt) :
    SaveGenState s₀ s saved g s₁ rowsIn rowsMid nxt checks := by
  have hbase : HolderOK nxt.t nxt.env nxt.base_verdicts.1 nxt.base_verdicts.2 := by
    rw [show nxt.env = cur.env by rw [hshape], show nxt.base_verdicts = cur.base_verdicts by rw [hshape]]
    exact h.caches.baseHolder.grow hgrow.2.2.1 hgrow.2.2.2.1
      (IndexExtends.refl _) (IndexExtends.refl _) (fun _ _ hr => ⟨_, hr, .refl _⟩)
  have htmLe := arenaLen_le_of_extends h.store.terms.store.terms.store.packed
    hstore.terms.store.terms.store.packed hgrow.2.2.1.packed
  have hchk : StorePhysOK checks nxt.t.scope nxt.env.names :=
    ⟨h.checksPhys.termsIn.mono htmLe, by rw [show nxt.env.names = cur.env.names by rw [hshape]]; exact h.checksPhys.names⟩
  exact
    { arenas₀ := h.arenas₀.trans hgrow
      arenas₁ := h.arenas₁.trans hgrow
      store := hstore
      forward := h.forward
      packed := h.packed.trans hpack
      caches := ⟨hbase, by rw [hshape]; exact h.caches.constant⟩
      frame := by rw [hshape]; exact h.frame
      outer := by rw [hshape]; exact h.outer
      journal := by rw [hshape]; exact h.journal
      views := ⟨fun current => by rw [show nxt.views = cur.views by rw [hshape]]; exact h.views.closures current⟩
      nameMapTotal := by rw [show nxt.env = cur.env by rw [hshape]]; exact h.nameMapTotal
      spellingRoute := SpellingRouteTotal.of_frame h.spellingRoute (by rw [hshape]) (fun _ _ => by rw [show nxt.env = cur.env by rw [hshape]])
      context := by rw [hshape]; exact h.context
      ctxNames := by rw [show nxt.context = cur.context by rw [hshape], show nxt.env.names = cur.env.names by rw [hshape]]; exact h.ctxNames
      checksPhys := hchk
      storeLevels := h.storeLevels
      storeMap := h.storeMap }

private theorem generate_auxiliary_twin_frame {cfg : limits.Config} {s₀ s s₁ out : parse.Input}
    {saved : env.SavedDecls} {g : RepGhost} {rowsIn : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : SaveGenState s₀ s saved g s₁ rowsIn rowsIn s₁ checks)
    (hsJ : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hnst : NestedWF nst s₁)
    (hauxNames : ∀ n ∈ auxrecnames.val, n.val < arenaLen s₁.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s₁.env.names ∧ p.2.val < arenaLen s₁.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate_auxiliary s₁ cfg checks nst inds ctors auxrecnames recmap).eval
      (Twin.Body.Kernel.inductive.generate_auxiliary s₁ cfg checks nst inds ctors auxrecnames recmap).entry q =
        .ok ((r, out, outStore), rest)) :
    (∃ rows', SaveGenState s₀ s saved g s₁ rowsIn rows' out outStore ∧ ArenasExtend s₁ out) ∧
    (∀ rec refl res idx restored, r = .Ok (rec, refl, res, idx, restored) →
      res.val < arenaLen out.t.u.levels ∧
      idx.val.length = inds.val.length ∧
      (∀ lv ∈ idx.val, lv.val < arenaLen out.t.u.levels) ∧
      (∀ d ∈ restored.val, DeclNamesIn (arenaLen out.env.names) d ∧ DeclHandlesIn out.t d ∧
        ∀ str, d.kind ≠ .Quot str) ∧
      (∀ recnames : List U32,
        (∀ n ∈ auxrecnames.val, n ∈ recnames ++ recmap.val.map Prod.fst) →
        ∀ d ∈ restored.val, d.name ∈ recnames ++ recmap.val.map Prod.snd)) ∧
    AllReplies (LegalReply pureClosures own) rest := by
  have hwfNst : BlockInputsWF s₁ nst.inds.val nst.ctors.val :=
    ⟨fun ind hi => ⟨hnst.terms.inds ind hi, hnst.inds ind hi⟩,
     fun c hc => ⟨hnst.terms.ctors c hc, hnst.ctors c hc⟩⟩
  rw [Twin.Body.Kernel.inductive.generate_auxiliary.eq_body] at run
  obtain ⟨⟨r0, input1, checks1⟩, midGen, genRun, run1⟩ := body_bind_ok run
  obtain ⟨r1, _, map1Run, run2⟩ := body_bind_ok run1
  obtain ⟨⟨rows1, h1, hgrow1⟩, hgenOk, leg1⟩ := generate_during_save_twin_frame h hsJ
    h.store.envRows h.caches (by simpa [alloc.vec.Vec.deref] using hwfNst) hauxNames legal genRun
  obtain ⟨_, preMap1⟩ := body_prefix _ _ map1Run
  have leg1m := allReplies_suffix (preMap1 ▸ leg1)
  cases r0 with
  | Err _ =>
    obtain ⟨_, _, _, map1Run⟩ := body_bind_ok map1Run
    cases Result.ok_injective (body_lift_ok map1Run).1
    obtain ⟨hret, rfl⟩ := body_lift_ok run2
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨⟨rows1, h1, hgrow1⟩, (fun _ _ _ _ _ hc => by cases hc), leg1m⟩
  | Ok genVal =>
    rcases genVal with ⟨generated, recursive, reflexive, result, index_levels⟩
    obtain ⟨hr1, hmidEq⟩ := body_lift_ok map1Run
    cases Result.ok_injective hr1
    subst hmidEq
    obtain ⟨hres1, hidx1, hgen1⟩ := hgenOk generated recursive reflexive result index_levels rfl
    obtain ⟨⟨r2, input2⟩, _, chkRun, run3⟩ := body_bind_ok run2
    have hchkSrc := inductive.Nested.check_container_levels_src h1.termsFlat.storeWF.packed.base
      h1.termsFlat.storeWF.extra.base h1.termsFlat.storeWF.level_args.base h1.termsFlat.levelsWF
      h1.store.levelMap h1.store.declMap h1.store.keys.tables.1 leg1 chkRun
    obtain ⟨_, preChk⟩ := body_prefix _ _ chkRun
    have leg2 := allReplies_suffix (preChk ▸ leg1)
    obtain ⟨hshape2, hgrow2, hstore2, hpack2⟩ := nested_check_container_levels_sim h1.store hchkSrc
    have h2 : SaveGenState s₀ s saved g s₁ rowsIn rows1 input2 checks1 :=
      h1.of_terms_only_step hshape2 hgrow2 hstore2 hpack2
    have hgrow12 := hgrow1.trans hgrow2
    cases r2 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run3
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨⟨rows1, h2, hgrow12⟩, (fun _ _ _ _ _ hc => by cases hc), leg2⟩
    | Ok u2 =>
      cases u2
      obtain ⟨s3, hs3, run4⟩ := body_bind_lift_ok run3
      obtain ⟨idxOut, hidxOut, run5⟩ := body_bind_lift_ok run4
      have hidxSub : idxOut.val.length = inds.val.length ∧ ∀ lv ∈ idxOut.val, lv ∈ index_levels.val := by
        have htv := Layered.Session.slice_to_vec_u32 hidxOut
        have hrg : s3.val = index_levels.val.take (Slice.len inds).val ∧ (Slice.len inds).val ≤ index_levels.val.length := by
          unfold alloc.vec.Vec.index core.slice.index.SliceIndexRangeToUsizeSlice at hs3
          dsimp only at hs3
          unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hs3
          split at hs3
          · rename_i hle
            cases Result.ok_injective hs3
            refine ⟨by rw [Slice.from_val]; rfl, ?_⟩
            exact hle
          · exact absurd hs3 (by simp)
        refine ⟨?_, fun lv hlv => ?_⟩
        · rw [htv, hrg.1, List.length_take, Nat.min_eq_left hrg.2]; rfl
        · rw [htv, hrg.1] at hlv
          exact List.mem_of_mem_take hlv
      obtain ⟨⟨r3, input3⟩, _, resRun, run6⟩ := body_bind_ok run5
      have hT2 : TermsFlatWF input2.t :=
        ⟨hstore2.terms.store.terms.store, hstore2.terms.levels.mem⟩
      have hresSrc := inductive_nested_restore_recursors_src hT2 hstore2.levelMap hstore2.keys.tables.1
        hstore2.declMap hstore2.nameMap leg2 resRun
      obtain ⟨_, preRes⟩ := body_prefix _ _ resRun
      have leg3 := allReplies_suffix (preRes ▸ leg2)
      have hnst2 : NestedWF nst input2 :=
        nestedWF_extend hnst h.store.terms hstore2.terms h.store.keys.tables.1 hstore2.keys.tables.1 hgrow12
      have hnsLe12 := arenaLen_le_of_extends h.store.keys.tables.1 hstore2.keys.tables.1 hgrow12.2.2.2.2.1
      have hrm2 : ∀ p ∈ recmap.val, p.1.val < arenaLen input2.env.names ∧ p.2.val < arenaLen input2.env.names :=
        fun p hp => ⟨(hrm p hp).1.trans_le hnsLe12, (hrm p hp).2.trans_le hnsLe12⟩
      have hgen2 : ∀ d ∈ generated.val, DeclHandlesIn input2.t d ∧ DeclNamesIn (arenaLen input2.env.names) d :=
        fun d hd => ⟨declHandlesIn_of_prefix (hgen1 d hd).1 h1.store.terms hstore2.terms hgrow2.1,
          by rw [show input2.env.names = input1.env.names by rw [hshape2]]; exact (hgen1 d hd).2.1⟩
      obtain ⟨hshape3, hgrow3, hstore3, hpack3, hrestOk⟩ := nested_restore_recursors_sim hstore2 hnst2 hrm2 hgen2 hresSrc
      have h3 : SaveGenState s₀ s saved g s₁ rowsIn rows1 input3 checks1 :=
        h2.of_terms_only_step hshape3 hgrow3 hstore3 hpack3
      have hgrow123 := hgrow12.trans hgrow3
      obtain ⟨r4, _, map2Run, run7⟩ := body_bind_ok run6
      obtain ⟨_, preMap2⟩ := body_prefix _ _ map2Run
      have leg4 := allReplies_suffix (preMap2 ▸ leg3)
      cases r3 with
      | Err _ =>
        obtain ⟨_, _, _, map2Run⟩ := body_bind_ok map2Run
        cases Result.ok_injective (body_lift_ok map2Run).1
        obtain ⟨hret, rfl⟩ := body_lift_ok run7
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨⟨rows1, h3, hgrow123⟩, (fun _ _ _ _ _ hc => by cases hc), leg4⟩
      | Ok restored =>
        obtain ⟨hr4, hmidEq4⟩ := body_lift_ok map2Run
        cases Result.ok_injective hr4
        subst hmidEq4
        obtain ⟨hret, rfl⟩ := body_lift_ok run7
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        have hlvLe23 := arenaLen_le_of_extends h1.store.terms.levels.mem hstore3.terms.levels.mem
          (hgrow2.trans hgrow3).2.2.2.1
        have hrestBounds := hrestOk restored rfl
        have hrestNoQuot : ∀ d ∈ restored.val, ∀ str, d.kind ≠ .Quot str := fun d hd =>
          (restore_recursors_names (recnames := auxrecnames.val) hresSrc
            (fun g hg => List.mem_append_left _ (hgen1 g hg).2.2) d hd).2
        refine ⟨⟨rows1, h3, hgrow123⟩, ?_, leg3⟩
        intro rec' refl' res' idx' rest' hok
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨hres1.trans_le hlvLe23, hidxSub.1, fun lv hlv => (hidx1 lv (hidxSub.2 lv hlv)).trans_le hlvLe23,
          fun d hd => ⟨(hrestBounds.2 d hd).2, (hrestBounds.2 d hd).1, hrestNoQuot d hd⟩, ?_⟩
        intro recnames hsub d hd
        exact (restore_recursors_names (recnames := recnames) hresSrc
          (fun g hg => hsub g.name (hgen1 g hg).2.2) d hd).1

end SaveGen

/-- Direct-twin two-exit frame for the enclosing `with_saved_decls` run (`generate_nested` auxiliary save):
on acceptance it restores the `BlockStageCore` via `BlockStageCore.restore_saved` along with level bounds,
recursor handle/name/non-quotient facts, and auxiliary name inclusion directly;
on any refusal (ordinary or cancelled) it frames the discarded twin run directly into `NeutralFailCore`,
`BlockPackedFrame`, and `StorePhysOK`. -/
theorem with_saved_decls_gen_aux_twin_frame {s₀ s s' : parse.Input}
    {g : Layered.Sim.RepGhost} {rows : List Model.Row} {ds : List env.Decl}
    {cap cap' : inductive.generate_nested.closure_1}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows ds s cap.2.1)
    (hnst : NestedWF cap.2.2.1 s)
    (hauxNames : ∀ n ∈ cap.2.2.2.2.2.1.val, n.val < arenaLen s.env.names)
    (hrm : ∀ p ∈ cap.2.2.2.2.2.2.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (storeLevels : ArenaWF cap.2.1.u.levels)
    (storeMap : Layered.Nbe.LevelMapFlatOK cap.2.1.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).eval
      (Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1
      s cap).entry q = .ok ((r, s', cap'), rest)) :
    (∀ rec refl res idx restored, r = .Ok (rec, refl, res, idx, restored) →
      Layered.Sim.ArenasExtend s s' ∧ BlockStageCore s₀ g rows ds s' cap'.2.1 ∧
        NestedWF cap.2.2.1 s' ∧
        res.val < arenaLen s'.t.u.levels ∧
        idx.val.length = cap.2.2.2.1.val.length ∧
        (∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) ∧
        (∀ d ∈ restored.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d ∧
          ∀ str, d.kind ≠ .Quot str) ∧
        (∀ recnames : List U32,
          (∀ n ∈ cap.2.2.2.2.2.1.val, n ∈ recnames ++ cap.2.2.2.2.2.2.val.map Prod.fst) →
          ∀ d ∈ restored.val, d.name ∈ recnames ++ cap.2.2.2.2.2.2.val.map Prod.snd)) ∧
    (∀ err, r = .Err err →
      Layered.Sim.ArenasExtend s s' ∧ NeutralFailCore s₀ s' g rows ∧ BlockPackedFrame s₀ s' ∧
        StorePhysOK cap'.2.1 s'.t.scope s'.env.names) := by
  rw [Twin.Body.Kernel.parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_body] at run
  dsimp only at run
  obtain ⟨⟨saved, ev⟩, q₁, saveRun, run⟩ := body_bind_ok run
  obtain ⟨reply, hreply, hsave⟩ := save_decls_reply_of_twin legal (bodyAt_of saveRun)
  obtain ⟨_, preSave⟩ := body_prefix _ _ saveRun
  have legal₁ := allReplies_suffix (preSave ▸ legal)
  obtain ⟨⟨r₁, self₁, c₁⟩, q₂, guardRun, run⟩ := body_bind_ok run
  obtain ⟨_, preGuard⟩ := body_prefix _ _ guardRun
  have legal₂ := allReplies_suffix (preGuard ▸ legal₁)
  rw [Twin.Body.Kernel.parse.Input.guarded0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1.eq_body] at guardRun
  dsimp only [core.mem.replace] at guardRun
  obtain ⟨⟨r₂, c₂, inner₁⟩, _, callRun, guardTail⟩ := body_bind_ok guardRun
  obtain ⟨guardRet, _⟩ := body_lift_ok guardTail
  cases Result.ok_injective guardRet
  rw [Twin.Body.Kernel.inductive.generate_nested.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7InputResultTupleBoolBoolU32VecU32VecDeclErrorDiagnostic.call_once.eq_body] at callRun
  obtain ⟨config, checks, nst, inds, ctors, auxrecnames, recmap⟩ := cap
  dsimp only at callRun
  obtain ⟨⟨r₃, mid, checks₁⟩, _, auxRun, callTail⟩ := body_bind_ok callRun
  obtain ⟨callRet, _⟩ := body_lift_ok callTail
  cases Result.ok_injective callRet
  obtain ⟨hact, hopen⟩ := SaveGenState.of_open_save hstage hreply hsave storeLevels storeMap
  obtain ⟨hevNames, hevKeys, _, _, _, hsavedMap, hevWritten⟩ := save_decls_reply_backing hreply hsave
  have hnst1 : NestedWF nst { s with env := ev, transaction_failed := true } :=
    { terms := hnst.terms
      noLocalNames := hnst.noLocalNames
      ps := by rw [hevNames]; exact hnst.ps
      inds := by rw [hevNames]; exact hnst.inds
      indNames := by rw [hevNames]; exact hnst.indNames
      ctors := by rw [hevNames]; exact hnst.ctors
      mappingNames := by rw [hevNames]; exact hnst.mappingNames
      ctorMapping := by rw [hevNames]; exact hnst.ctorMapping
      skipNames := by rw [hevNames]; exact hnst.skipNames }
  have haux1 : ∀ n ∈ (alloc.vec.Vec.deref auxrecnames).val, n.val < arenaLen ev.names := by
    rw [hevNames]; exact fun n hn => hauxNames n (by simpa [alloc.vec.Vec.deref] using hn)
  have hrm1 : ∀ p ∈ (alloc.vec.Vec.deref recmap).val, p.1.val < arenaLen ev.names ∧ p.2.val < arenaLen ev.names := by
    rw [hevNames]; exact fun p hp => hrm p (by simpa [alloc.vec.Vec.deref] using hp)
  obtain ⟨⟨rowsMid, hmid, _⟩, hauxOk, _⟩ := generate_auxiliary_twin_frame hopen hstage.marks.journaled
    hnst1 haux1 hrm1 legal₁ auxRun
  dsimp only at run
  cases r₁ with
  | Ok val =>
    obtain ⟨restoredEv, hrestore, run⟩ := body_bind_lift_ok run
    obtain ⟨out, _, refreshRun, run⟩ := body_bind_ok run
    obtain ⟨retEq, _⟩ := body_lift_ok run
    cases Result.ok_injective retEq
    refine ⟨fun rec refl res idx restored hok => ?_, fun _ hc => by cases hc⟩
    simp only [core.result.Result.Ok.injEq] at hok
    rcases hok with ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨hresMid, hidxLen, hidxMid, hrestMid, hnamesMid⟩ := hauxOk rec refl res idx restored rfl
    obtain ⟨hrmNm, hrmDecls⟩ := restore_decls_backing hsavedMap hrestore
    have hN : ∀ m, env.Environment.impl.name_map restoredEv = .ok m → ∀ fm, m.flat = some fm →
        FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro m hm fm hfm
      unfold env.Environment.impl.name_map at hm; cases Result.ok_injective hm
      exact hmid.store.nameMap fm (hrmNm.symm ▸ hfm)
    have hD : ∀ m, env.Environment.impl.decls restoredEv = .ok m → ∀ fm, m.flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      intro m hm fm hfm
      unfold env.Environment.impl.decls at hm; cases Result.ok_injective hm
      rcases hrmDecls with hfl | hdeq
      · exact hmid.store.declMap fm (hfl.symm.trans hfm)
      · exact hstage.store.declMap fm (hdeq ▸ hfm)
    have hrefresh := parse.views.Input.refresh_context_src
      (self := { inner₁ with transaction_failed := s.transaction_failed, env := restoredEv })
      hN hD hmid.views.closures legal₂ refreshRun
    obtain ⟨hgrowOut, hstageOut⟩ := hstage.restore_saved hact rfl hevWritten hmid.toStageCore hrestore hrefresh
    have houtShape := (refresh_context_progress hrefresh).1
    have houtT : s'.t = inner₁.t := by rw [houtShape]
    have houtEnv : s'.env = restoredEv := by rw [houtShape]
    have hrestNames : restoredEv.names = inner₁.env.names :=
      (restore_decls_ok (g := { g with rows := rowsAfter g.rows ds })
        hstage.store.envRows hstage.marks.journaled hmid.store.saveMode hmid.journal hrestore).2.2.2.2.1
    have houtNames : s'.env.names = inner₁.env.names := by rw [houtEnv, hrestNames]
    refine ⟨hgrowOut, hstageOut,
      nestedWF_extend hnst hstage.store.terms hstageOut.store.terms hstage.store.keys.tables.1 hstageOut.store.keys.tables.1 hgrowOut,
      by rw [houtT]; exact hresMid,
      hidxLen,
      fun lv hlv => by rw [houtT]; exact hidxMid lv hlv,
      fun d hd => by rw [houtNames, houtT]; exact hrestMid d hd,
      fun recnames hsub d hd => ?_⟩
    simpa [alloc.vec.Vec.deref] using hnamesMid recnames
      (fun n hn => by simpa [alloc.vec.Vec.deref] using hsub n (by simpa [alloc.vec.Vec.deref] using hn)) d hd
  | Err err' =>
    obtain ⟨errEq, _⟩ := body_lift_ok run
    obtain ⟨discarded, hdiscard, retEq⟩ := bind_eq_ok errEq
    cases Result.ok_injective retEq
    refine ⟨(fun _ _ _ _ _ hc => by cases hc), ?_⟩
    intro _ _
    obtain ⟨hfail, hchk1, hfwd⟩ := hmid.toFail
    obtain ⟨hneutral, hpacked⟩ := discard_decls_neutral hstage hact hfail hfwd hdiscard
    have hdiscN := discard_decls_name_arenas hdiscard
    have hgrowEntry : Layered.Sim.ArenasExtend s { s with env := ev, transaction_failed := true } := by
      dsimp only [Layered.Sim.ArenasExtend, NamesPrefix]
      rw [hevNames, hevKeys]
      exact Layered.Sim.ArenasExtend.refl s
    have hgrowOut : Layered.Sim.ArenasExtend s { inner₁ with env := discarded, transaction_failed := s.transaction_failed } := by
      have h1 := hgrowEntry.trans hfail.arenas₁
      dsimp only [Layered.Sim.ArenasExtend, NamesPrefix] at h1 ⊢
      rw [hdiscN.1, hdiscN.2]
      exact h1
    exact ⟨hgrowOut, hneutral, hpacked, by rw [hdiscN.1]; exact hchk1⟩

/-! ### Twin polling physical frames for `generate_nested` -/

section NestedTwinFrames

open Layered.Session Layered.Sim

private theorem slice_index_usize_mem {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = .ok x) : x ∈ s.val := by
  unfold Slice.index_usize at h
  simp only [Slice.getElem?_Usize_eq] at h
  cases hx : s.val[i.val]? with
  | none => simp [hx] at h
  | some v =>
    simp only [hx, Result.ok.injEq] at h
    subst h
    exact List.mem_of_getElem? hx

private theorem slice_to_vec_id {α : Type} {inst : core.clone.Clone α}
    (hcl : ∀ a : α, inst.clone a = .ok a) {s : Slice α} {v : alloc.vec.Vec α}
    (h : alloc.slice.Slice.to_vec inst s = .ok v) : v.val = s.val := by
  unfold alloc.slice.Slice.to_vec at h
  obtain ⟨ys, hys, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold Slice.clone at hys
  obtain ⟨zs, hzs, hys⟩ := bind_eq_ok hys
  cases Result.ok_injective hys
  have hclL : ∀ (xs : List α) (zs : { l : List α // l.length = xs.length }),
      List.clone inst.clone xs = .ok zs → zs.val = xs := by
    intro xs; induction xs with
    | nil => intro zs hz; cases Result.ok_injective hz; rfl
    | cons a tl ih =>
      intro zs hz
      unfold List.clone at hz
      obtain ⟨b, hb, hz⟩ := bind_eq_ok hz
      obtain ⟨bs, hbs, hz⟩ := bind_eq_ok hz
      rw [hcl a] at hbs; cases Result.ok_injective hbs
      cases Result.ok_injective hz
      exact congrArg (a :: ·) (ih b hb)
  have hfl : ∀ l : List α, (Data.ListN.ListN.fromList l).toList = l := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih => simp [Data.ListN.ListN.fromList, Data.ListN.ListN.toList, ih]
  calc
    (Data.ListN.ListN.fromList zs.val).toList = zs.val := hfl zs.val
    _ = s.val := hclL s.val zs hzs

private theorem cached_context_names_in_core {s : parse.Input} {rowMap : U32 → Option env.Decl}
    (hc : CachedContextOK s) (hrows : EnvRows s.env rowMap) (hnt : NameTablesOK s.env)
    (hmap : NameMapTotal s.env) (hroute : SpellingRouteTotal s) :
    ContextNamesIn s.context s.env.names := by
  have bounded : ∀ {text n}, SpellingText text →
      synthetic.resolve s.env s.context text = .ok (some n) →
      n.val < arenaLen s.env.names := by
    intro text n htext hresolve
    obtain ⟨o, ho⟩ := spelling_returns hrows hmap hroute htext
    cases Result.ok_injective ((hc.2.2.2 _ htext _ ho).symm.trans hresolve)
    exact hnt.1.some_lt (hnt.2.2.2.2.2.1 _ _ (spelling_positive hrows ho).1)
  have known : ∀ (i : Nat) text o, (knownTexts.map toStr)[i]? = some text →
      (knownOptions s.context.known)[i]? = some o →
      ∀ (n : U32), o = some n → n.val < arenaLen s.env.names := by
    intro i text o ht ho n hn
    subst o
    exact bounded (known_spelling (List.mem_of_getElem? ht)) (hc.1 i text (some n) ht ho)
  refine ⟨?_, ?_⟩
  · intro o ho n hn
    subst o
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ho
    have hlen : i < 25 := by
      simpa only [s.context.names.property, show (25#usize).val = 25 from rfl] using
        (List.getElem?_eq_some_iff.mp hi).1
    have htlen : i < synthetic.SPELLINGS.val.length := by simpa [synthetic.SPELLINGS.property] using hlen
    let text := synthetic.SPELLINGS.val[i]
    have ht : synthetic.SPELLINGS.val[i]? = some text := List.getElem?_eq_getElem htlen
    apply bounded (text := text) ⟨i, ht⟩
    have small : i < 2 ^ UScalarTy.Usize.numBits := hlen.trans (25#usize).hBounds
    let j : Usize := UScalar.ofNatCore i small
    have hpos : synthetic.position text = .ok (some j) := by
      unfold synthetic.position core.slice.Slice.binary_search
      simp only [lift, bind_ok, Array.to_slice, Slice.from_val, synthetic.SPELLINGS.property]
      have hsearch := spelling_search_indexed ⟨i, hlen⟩
      dsimp only [Fin.val, Shared0A.Insts.CoreCmpOrd] at hsearch
      simp only [show (25#usize).val = 25 from rfl, text, hsearch, bind_ok]
      have fits : i < 2 ^ System.Platform.numBits := small
      simp [fits, core.result.Result.ok]
      exact UScalar.eq_of_val_eq rfl
    unfold synthetic.resolve
    rw [hpos, bind_ok, hc.2.1]
    simp [core.option.Option.and_then,
      synthetic.resolve.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,
      Array.index_usize, j, hi]
  · unfold KnownNamesIn
    refine ⟨known 0 _ _ rfl rfl, known 1 _ _ rfl rfl, known 2 _ _ rfl rfl,
      known 3 _ _ rfl rfl, known 4 _ _ rfl rfl, known 5 _ _ rfl rfl, known 6 _ _ rfl rfl,
      known 7 _ _ rfl rfl, known 8 _ _ rfl rfl, known 9 _ _ rfl rfl, known 10 _ _ rfl rfl,
      known 11 _ _ rfl rfl, known 12 _ _ rfl rfl, known 13 _ _ rfl rfl⟩

private theorem cacheTracked_contextNamesIn {s : parse.Input} {rowMap : U32 → Option env.Decl}
    (hp : RepStoreCore s rowMap) (htrack : CacheTracked s) :
    ContextNamesIn s.context s.env.names :=
  cached_context_names_in_core htrack.cached hp.envRows hp.keys.tables htrack.total htrack.route

private theorem termsMetaKept_of_backing_bases {t t' : term.Terms}
    (hb : TermsBackingKept t t') (hf : Layered.Session.TermsFlatBasesKept t t') :
    TermsMetaKept t t' := by
  obtain ⟨packed, extra, args, masks, nats, strs, bounds, levels, levelMap⟩ := hf
  obtain ⟨pL, eL, aL, wL, nL, sL, fL, _, _, _, _, _, _, _, heads, prev, hints, base, vL, _, mL, _, hintKeep⟩ := hb
  exact ⟨packed, extra, args, masks, nats, strs, bounds, levels, levelMap, hints, base,
    pL, eL, aL, wL, nL, sL, fL, heads, prev, vL, mL, hintKeep⟩

private theorem stage_store_step_core {s : parse.Input} {checks st stRem : nbe.Store}
    {own : Option InputId} {q mid : Cursor pureSignature}
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (stRun : (Twin.Body.Kernel.parse.Input.stage_store s checks (alloc.sync.Arc.deref s.context)).eval
      (Twin.Body.Kernel.parse.Input.stage_store s checks (alloc.sync.Arc.deref s.context)).entry q =
        .ok ((st, stRem), mid)) :
    parse.Input.stage_store s checks (alloc.sync.Arc.deref s.context) = .ok (st, stRem) ∧
      StorePhysOK st s.t.scope s.env.names ∧
      ArenaWF st.u.levels ∧ Layered.Nbe.LevelMapFlatOK st.u ∧
      AllReplies (LegalReply pureClosures own) mid := by
  have hst := stage_store_replayP legal stRun
  obtain ⟨selected, -, hsel, hshape⟩ := Layered.Check.stage_store_fields hst
  have hs := storePhysOK_for_context hstore hsel
  have hphys : StorePhysOK st s.t.scope s.env.names := by
    rw [hshape]
    exact ⟨⟨hs.1.1, hs.1.2⟩, ⟨hs.2.1, hs.2.2⟩⟩
  obtain ⟨hL, hM⟩ := stage_store_universes storeLevels storeMap hst
  obtain ⟨_, cut⟩ := body_prefix _ _ stRun
  exact ⟨hst, hphys, hL, hM, allReplies_suffix (cut ▸ legal)⟩

private theorem checker_with_safety_entry_core {cfg : limits.Config} {s : parse.Input} {rowMap : U32 → Option env.Decl}
    {st : nbe.Store} {params : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {own : Option InputId} {q mid : Cursor pureSignature}
    (hp : RepStoreCore s rowMap) (hctx : ContextNamesIn s.context s.env.names)
    (hstPhys : StorePhysOK st s.t.scope s.env.names)
    (hstL : ArenaWF st.u.levels) (hstM : Layered.Nbe.LevelMapFlatOK st.u)
    (hpar : ∀ p ∈ params.val, p.val < arenaLen s.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ckRun : (Twin.Body.Kernel.check.Checker.with_safety cfg s.t s.env (alloc.sync.Arc.deref s.context)
        st params unsafe_).eval
      (Twin.Body.Kernel.check.Checker.with_safety cfg s.t s.env (alloc.sync.Arc.deref s.context)
        st params unsafe_).entry q = .ok (ck, mid)) :
    EvalTransferWF ck.en ∧ EnginePhysOK rowMap ck.en ∧ EnvHandlesIn ck.en.t rowMap ∧
      HasRecMode false ck.en ∧ HintBasesUnpacked ck.en.t.scope.hints ∧
      ck.en.t = s.t ∧ ck.en.env = s.env ∧ AllReplies (LegalReply pureClosures own) mid := by
  have htf : TermsFlatWF s.t := ⟨hp.terms.store.terms.store, hp.terms.levels.mem⟩
  obtain ⟨tok, hsrc, hwf, hrec⟩ := checker_with_safety_entry htf hp.levelMap hp.keys.tables.1
    hp.declMap hp.nameMap hstL hstM legal ckRun
  have hsrc0 := hsrc
  unfold check.Checker.with_safety at hsrc0
  obtain ⟨selected, hnl, hsrc0⟩ := bind_eq_ok hsrc0
  obtain ⟨en, hnew, hsrc0⟩ := bind_eq_ok hsrc0
  have heq : { en := en, gadgets := none } = withTokenChecker tok ck := Result.ok_injective hsrc0
  have hst' : StorePhysOK selected s.t.scope s.env.names := by
    unfold nbe.Store.new_local_context at hnl
    iterate 3 obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
    cases Result.ok_injective hnl
    exact ⟨⟨hstPhys.termsIn.1, hstPhys.termsIn.2⟩, ⟨hstPhys.names.lvlNames, hstPhys.names.valNames⟩⟩
  have hphys0 : EnginePhysOK rowMap en := engine_new_phys_ok hp.terms hp.termNames
    hp.envRows hp.envNames hp.keys hctx hst' hpar (fun _ hc => by cases hc) hnew
  obtain ⟨het0, henv0, -⟩ := engine_new_fields hnew
  have hckEn : en = withToken tok ck.en := congrArg check.Checker.en heq
  have het : ck.en.t = s.t := by
    have := congrArg nbe.Engine.t hckEn; simpa [withToken] using this.symm.trans het0
  have henv : ck.en.env = s.env := by
    have := congrArg nbe.Engine.env hckEn; simpa [withToken] using this.symm.trans henv0
  have hphys : EnginePhysOK rowMap ck.en := by
    rw [hckEn] at hphys0
    exact ⟨⟨hphys0.terms.terms, hphys0.terms.storeTerms, hphys0.terms.locals, hphys0.terms.frozen,
        hphys0.terms.failureExpr⟩,
      ⟨hphys0.names.tNames, hphys0.names.storeNames, hphys0.names.envRows, hphys0.names.envNames,
       hphys0.names.keys, hphys0.names.known, hphys0.names.ctxNames, hphys0.names.params,
       hphys0.names.failureNames⟩⟩
  obtain ⟨_, cut⟩ := body_prefix _ _ ckRun
  exact ⟨hwf, hphys, het.symm ▸ hp.envHandles, ⟨hrec.2.1, hrec.2.2.1, fun hc => by cases hc⟩,
    het.symm ▸ hp.hintBasesUnpacked, het, henv, allReplies_suffix (cut ▸ legal)⟩

private theorem repStoreCore_of_checker_twin_phys {s : parse.Input} {rowMap : U32 → Option env.Decl}
    {ck ck' : check.Checker} {t' : term.Terms} {checks' : nbe.Store}
    (hp : RepStoreCore s rowMap)
    (ht : ck.en.t = s.t) (hev : ck.en.env = s.env)
    (hnames0 : EngineNamesOK rowMap ck.en)
    (hpost : CheckerTwinPhysPost rowMap ck.en ck'.en)
    (hinto : ck'.into_parts = .ok (t', checks')) :
    ArenasExtend s { s with t := t' } ∧ RepStoreCore { s with t := t' } rowMap ∧
      BlockPackedFrame s { s with t := t' } ∧ StorePhysOK checks' t'.scope s.env.names ∧
      ArenaWF checks'.u.levels ∧ Layered.Nbe.LevelMapFlatOK checks'.u ∧
      t' = ck'.en.t ∧ checks' = ck'.en.s := by
  unfold check.Checker.into_parts at hinto
  cases Result.ok_injective hinto
  have hev' : ck'.en.env = s.env := hpost.phys.2.2.1.trans hev
  have hnames := hpost.phys.2.2.2.2 hnames0
  have htn : TermNamesIn ck'.en.t s.env.names := by rw [← hev']; exact hnames.tNames
  have hchk' : StorePhysOK ck'.en.s ck'.en.t.scope s.env.names :=
    ⟨hpost.phys.1.storeTerms, by rw [← hev']; exact hnames.storeNames⟩
  have hgrow := arenasExtend_terms_of_prefix (s := s) hp.terms hpost.phys.1.terms (ht ▸ hpost.phys.2.1)
  have hpacked := BlockPackedFrame.of_terms_growth (s := s) hp.terms hpost.phys.1.terms
    (ht ▸ hpost.phys.2.1) (ht ▸ hpost.term.backing) (ht ▸ hpost.term.kept) (ht ▸ hpost.utf8)
  have hcore := hp.of_terms_growth hpost.phys.1.terms htn (ht ▸ hpost.phys.2.1)
    (ht ▸ hpost.term.backing) (ht ▸ hpost.term.kept).2.2.2.2.2.2.2.2
  exact ⟨hgrow, hcore, hpacked, hchk', hpost.term.wf.storeLevelsWF, hpost.term.wf.storeLevelMapFlat, rfl, rfl⟩

private theorem param_locals_twin_phys {own : Option InputId} {rowMap : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty : U32} {np : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (hty : ty.val < termLen ck.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.param_locals ck ty np).eval
      (Twin.Body.Kernel.inductive.param_locals ck ty np).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rowMap ck.en ck'.en ∧
      (∀ ps, r = .Ok ps → ∀ p ∈ ps.val, p.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.param_locals.eq_body,
    Twin.Body.Kernel.inductive.param_locals_loop.eq_body] at run
  let spec (_ : Unit) (p : core.ops.range.Range Usize × check.Checker × U32 × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (res : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic) × check.Checker)
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.1.en → EngineTermsPhysOK p.2.1.en → HasRecMode false p.2.1.en →
    HintBasesUnpacked p.2.1.en.t.scope.hints → p.2.2.1.val < termLen p.2.1.en.t.scope →
    (∀ x ∈ p.2.2.2.val, x.val < termLen p.2.1.en.t.scope) →
    TwinPhys own (fun o => CheckerTwinPhysPost rowMap p.2.1.en o.2.en ∧
      ∀ ps, o.1 = .Ok ps → ∀ x ∈ ps.val, x.val < termLen o.2.en.t.scope) start res finish
  have hmain : (CheckerTwinPhysPost rowMap ck.en ck'.en ∧
      ∀ ps, r = .Ok ps → ∀ x ∈ ps.val, x.val < termLen ck'.en.t.scope) ∧
      AllReplies (LegalReply pureClosures own) rest := by
    refine Body.mutual_spec (spec := spec) _ ?_ ()
      ({ start := 0#usize, «end» := np }, ck, ty, alloc.vec.Vec.new U32) q (r, ck') rest run
      wf hp mode hints hty (by simp [alloc.vec.Vec.new]) legal
    intro _ ⟨iter, c, ty0, ps0⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0 hty0 hps0
    refine (?_ : MBodySpec spec (TwinPhys own fun o => CheckerTwinPhysPost rowMap c.en o.2.en ∧
      ∀ ps, o.1 = .Ok ps → ∀ x ∈ ps.val, x.val < termLen o.2.en.t.scope) _) calls hcalls start value finish lrun
    refine TwinPhys.lift_bind fun x _ => ?_
    rcases x with ⟨o, iter1⟩
    cases o with
    | none =>
      exact TwinPhys.lift fun z hz => by
        cases Result.ok_injective hz
        exact ⟨CheckerTwinPhysPost.refl wf0 hp0 mode0, fun _ h => by cases h; exact hps0⟩
    | some _ =>
      refine TwinPhys.lift_bind fun s hs => ?_
      have hsEq : s = c.en.t.scope := by
        unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
        exact (Result.ok_injective hs).symm
      subst hsEq
      refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node c.en.t.scope ty0 = .ok nv)
        (TwinPhys.ofBody fun q0 nv mid vRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ vRun
          exact ⟨scope_backend.Storage.view_node_src wf0.storeWF.packed wf0.storeWF.extra leg vRun,
            allReplies_suffix (cut ▸ leg)⟩) fun nv hnv => ?_
      cases nv with
      | Pi a b =>
        have ⟨ha, hb⟩ : a.val < termLen c.en.t.scope ∧ b.val < termLen c.en.t.scope :=
          (view_node_pi_bounds hp0.terms hnv).2
        refine TwinPhys.bind
          (Q := fun o => CheckerTwinPhysPost rowMap c.en o.2.en ∧ o.1.val < termLen o.2.en.t.scope)
          (TwinPhys.ofBody fun q0 w mid uRun leg => by
            obtain ⟨p1, ha1, leg1⟩ := inductive_unannotated_twin_phys (rows := rowMap) wf0 hp0 mode0 ha leg uRun
            exact ⟨⟨p1, ha1⟩, leg1⟩) fun w => ?_
        rcases w with ⟨a1, c1⟩
        rintro ⟨p1, _⟩
        refine TwinPhys.bind
          (Q := fun o => CheckerTwinPhysPost rowMap c1.en o.2.en ∧
            ∀ v, o.1 = .Ok v → v.val < termLen o.2.en.t.scope)
          (TwinPhys.ofBody fun q0 w mid lRun leg => by
            obtain ⟨p2, hv, leg2⟩ := checker_checked_local_twin_phys (rows := rowMap)
              p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints0) leg lRun
            exact ⟨⟨p2, hv⟩, leg2⟩) fun w => ?_
        rcases w with ⟨r1, c2⟩
        rintro ⟨p2, hv2⟩
        have p12 := p1.trans p2
        cases r1 with
        | Err e =>
          exact TwinPhys.lift fun z hz => by
            cases Result.ok_injective hz
            exact ⟨p12, fun _ hc => by cases hc⟩
        | Ok val =>
          have hval := hv2 val rfl
          refine TwinPhys.lift_bind fun ps1 hpush => ?_
          have hps1 : ∀ x ∈ ps1.val, x.val < termLen c2.en.t.scope := by
            intro x hx
            unfold alloc.vec.Vec.push at hpush; dsimp only at hpush
            split at hpush
            · cases Result.ok_injective hpush
              rcases (by simpa using hx : x ∈ ps0.val ∨ x = val) with h1 | rfl
              · exact (hps0 x h1).trans_le (termLen_le_of_prefix hp0.terms.store.terms.store
                  p12.phys.1.terms.store.terms.store p12.phys.2.1)
              · exact hval
            · simp at hpush
          have hb2 : b.val < termLen c2.en.t.scope :=
            hb.trans_le (termLen_le_of_prefix hp0.terms.store.terms.store
              p12.phys.1.terms.store.terms.store p12.phys.2.1)
          refine TwinPhys.bind
            (Q := fun o => CheckerTwinPhysPost rowMap c2.en { c2.en with t := o.2 } ∧
              o.1.val < termLen o.2.scope)
            (TwinPhys.ofBody fun q0 w mid sRun leg => by
              obtain ⟨p3, hty1, leg3⟩ := terms_subst_twin_phys (rows := rowMap)
                p12.term.wf p12.phys.1 p12.term.mode hb2 hval leg sRun
              exact ⟨⟨p3, hty1⟩, leg3⟩) fun w => ?_
          rcases w with ⟨ty1, t3⟩
          rintro ⟨p3, hty1⟩
          have p123 := p12.trans p3
          have hps1' : ∀ x ∈ ps1.val, x.val < termLen t3.scope := fun x hx =>
            (hps1 x hx).trans_le (termLen_le_of_prefix p12.phys.1.terms.store.terms.store
              p3.phys.1.terms.store.terms.store p3.phys.2.1)
          refine TwinPhys.call fun q0 w mid hspec leg => ?_
          obtain ⟨⟨p4, hok4⟩, leg4⟩ := hspec p123.term.wf p123.phys.1 p123.term.mode
            (p123.hints hints0) hty1 hps1' leg
          exact ⟨⟨p123.trans p4, hok4⟩, leg4⟩
      | _ =>
        exact TwinPhys.lift fun z hz => by
          obtain ⟨_, _, hz⟩ := bind_eq_ok hz
          cases Result.ok_injective hz
          exact ⟨CheckerTwinPhysPost.refl wf0 hp0 mode0, fun _ hc => by cases hc⟩
  exact ⟨hmain.1.1, hmain.1.2, hmain.2⟩

/-- Twin polling physical frame for `inductive::Nested::check_original_ctors`: preserves the
input shape, `ArenasExtend`, `RepStoreCore`, `BlockPackedFrame`, and checker store invariants
on both verdicts, cancellation included. -/
theorem nested_check_original_ctors_twin_frame {s s' : parse.Input} {rowMap : U32 → Option env.Decl}
    {checks checks' : nbe.Store} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {result : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore s rowMap) (htrack : CacheTracked s)
    (hnst : NestedWF nst s) (hwf : BlockInputsWF s inds.val ctors.val)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_original_ctors nst s checks inds ctors result).eval
      (Twin.Body.Kernel.inductive.Nested.check_original_ctors nst s checks inds ctors result).entry q =
        .ok ((r, s', checks'), rest)) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ RepStoreCore s' rowMap ∧
      BlockPackedFrame s s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
      ArenaWF checks'.u.levels ∧ Layered.Nbe.LevelMapFlatOK checks'.u := by
  have hctx := cacheTracked_contextNamesIn hp htrack
  rw [Twin.Body.Kernel.inductive.Nested.check_original_ctors.eq_body] at run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨_, _, run⟩ := body_bind_lift_ok run
  obtain ⟨names, _, run⟩ := body_bind_lift_ok run
  obtain ⟨ctx0, hctx0, run⟩ := body_bind_lift_ok run
  obtain ⟨c0, hc0, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx0; cases Result.ok_injective hctx0
  simp only [lift] at hc0; cases Result.ok_injective hc0
  obtain ⟨⟨st0, _⟩, _, stRun, run⟩ := body_bind_ok run
  obtain ⟨_, hstP, hstL, hstM, leg1⟩ := stage_store_step_core hstore storeLevels storeMap legal stRun
  obtain ⟨⟨t0, _⟩, _, tRun, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 tRun
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc1; cases Result.ok_injective hc1
  obtain ⟨v0, hv0, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
  cases Result.ok_injective hv0
  obtain ⟨ck0, _, ckRun, run⟩ := body_bind_ok run
  obtain ⟨hwf0, hphys0, hhh0, hmode0, hhints0, hct0, hcev0, leg3⟩ :=
    checker_with_safety_entry_core hp hctx hstP hstL hstM hnst.ps leg2 ckRun
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  have hi1Mem : i1 ∈ inds.val := slice_index_usize_mem hi1
  have hty0 : i1.d.ty.val < termLen ck0.en.t.scope := by
    rw [hct0]; exact (hwf.1 i1 hi1Mem).1.1
  obtain ⟨⟨r1, ck1⟩, _, plRun, run⟩ := body_bind_ok run
  obtain ⟨p1, hps1, leg4⟩ := param_locals_twin_phys (rowMap := rowMap) hwf0 hphys0.terms hmode0 hhints0 hty0 leg3 plRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, _⟩ := body_lift_ok run
    obtain ⟨⟨t1, st1⟩, hinto, hret⟩ := bind_eq_ok hret
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    obtain ⟨hgrow, hcore, hpack, hchk, hL, hM, _, _⟩ :=
      repStoreCore_of_checker_twin_phys hp hct0 hcev0 hphys0.names p1 hinto
    exact ⟨rfl, hgrow, hcore, hpack, hchk, hL, hM⟩
  | Ok params =>
    have hps1' : ∀ p ∈ (alloc.vec.Vec.deref params).val, p.val < termLen ck1.en.t.scope :=
      fun p hp' => hps1 params rfl p (by simpa [alloc.vec.Vec.deref] using hp')
    have htmLe01 := termLen_le_of_prefix hphys0.terms.terms.store.terms.store
      p1.phys.1.terms.store.terms.store p1.phys.2.1
    have hctors1 : ∀ c ∈ ctors.val, c.d.ty.val < termLen ck1.en.t.scope := fun c hc =>
      (hct0.symm ▸ (hwf.2 c hc).1.1).trans_le htmLe01
    have hhh1 : EnvHandlesIn ck1.en.t rowMap := fun n d hr =>
      declHandlesIn_of_prefix (hhh0 n d hr) hphys0.terms.terms p1.phys.1.terms p1.phys.2.1
    obtain ⟨⟨checked, ck2⟩, _, ccRun, run⟩ := body_bind_ok run
    obtain ⟨p2, _⟩ := check_ctors_twin_phys (rows := rowMap) p1.term.wf
      ⟨p1.phys.1, p1.phys.2.2.2.2 hphys0.names⟩ hhh1 p1.term.mode
      (p1.hints hhints0) hctors1 hps1' leg4 ccRun
    obtain ⟨hret, _⟩ := body_lift_ok run
    obtain ⟨⟨t1, st1⟩, hinto, hret⟩ := bind_eq_ok hret
    have p12 := p1.trans p2
    cases checked <;> (
      obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      obtain ⟨hgrow, hcore, hpack, hchk, hL, hM, _, _⟩ :=
        repStoreCore_of_checker_twin_phys hp hct0 hcev0 hphys0.names p12 hinto
      exact ⟨rfl, hgrow, hcore, hpack, hchk, hL, hM⟩)

/-- Twin polling physical frame for `inductive::Nested::check_occurrences`: preserves the input
shape, `ArenasExtend`, `RepStoreCore`, `BlockPackedFrame`, and checker store invariants on
both verdicts, cancellation included. -/
theorem nested_check_occurrences_twin_frame {s s' : parse.Input} {rowMap : U32 → Option env.Decl}
    {checks checks' : nbe.Store} {nst : inductive.Nested}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore s rowMap) (htrack : CacheTracked s)
    (hnst : NestedWF nst s)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_occurrences nst s checks).eval
      (Twin.Body.Kernel.inductive.Nested.check_occurrences nst s checks).entry q =
        .ok ((r, s', checks'), rest)) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ RepStoreCore s' rowMap ∧
      BlockPackedFrame s s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
      ArenaWF checks'.u.levels ∧ Layered.Nbe.LevelMapFlatOK checks'.u := by
  have hctx := cacheTracked_contextNamesIn hp htrack
  rw [Twin.Body.Kernel.inductive.Nested.check_occurrences.eq_body] at run
  obtain ⟨ctx0, hctx0, run⟩ := body_bind_lift_ok run
  obtain ⟨c0, hc0, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx0; cases Result.ok_injective hctx0
  simp only [lift] at hc0; cases Result.ok_injective hc0
  obtain ⟨⟨st0, stRem⟩, _, stRun, run⟩ := body_bind_ok run
  obtain ⟨_, hstP, hstL, hstM, leg1⟩ := stage_store_step_core hstore storeLevels storeMap legal stRun
  obtain ⟨⟨t0, tRem⟩, _, tRun, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 tRun
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc1; cases Result.ok_injective hc1
  obtain ⟨v0, hv0, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
  cases Result.ok_injective hv0
  obtain ⟨ck0, _, ckRun, run⟩ := body_bind_ok run
  obtain ⟨hwf0, hphys0, _, hmode0, hhints0, hct0, hcev0, leg3⟩ :=
    checker_with_safety_entry_core hp hctx hstP hstL hstM hnst.ps leg2 ckRun
  obtain ⟨v1, hv1, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := BuiltinClone (U32 × Option U32)) (fun _ => rfl)] at hv1
  cases Result.ok_injective hv1
  obtain ⟨en1, hinit, run⟩ := body_bind_lift_ok run
  have hen1Eq : en1 = { ck0.en with locals := nst.locals } := by
    unfold nbe.Engine.initialize_locals at hinit
    iterate 2 obtain ⟨_, _, hinit⟩ := bind_eq_ok hinit
    exact (Result.ok_injective hinit).symm
  subst hen1Eq
  obtain ⟨v2, hv2, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := BuiltinClone (U32 × U32)) (fun _ => rfl)] at hv2
  cases Result.ok_injective hv2
  obtain ⟨it0, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨inp1, ck1, res1⟩, midLp, lpRun, run⟩ := body_bind_ok run
  obtain ⟨hret, _⟩ := body_lift_ok run
  obtain ⟨⟨t2, st2⟩, hinto, hret⟩ := bind_eq_ok hret
  obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
  let ckStart : check.Checker := { ck0 with en := { ck0.en with locals := nst.locals, local_binders := nst.local_binders } }
  have hwfStart : EvalTransferWF ckStart.en :=
    ⟨hwf0.storeWF, hwf0.termLevelsWF, hwf0.termLevelMapFlat,
     hwf0.namesWF, hwf0.declsFlat, hwf0.nameMapFlat, hwf0.storeLevelsWF, hwf0.storeLevelMapFlat⟩
  have hphysStart : EnginePhysOK rowMap ckStart.en :=
    ⟨⟨hphys0.terms.terms, hphys0.terms.storeTerms, by dsimp [ckStart]; rw [hct0]; exact hnst.terms.locals,
      hphys0.terms.frozen, hphys0.terms.failureExpr⟩,
     ⟨hphys0.names.tNames, hphys0.names.storeNames, hphys0.names.envRows, hphys0.names.envNames,
      hphys0.names.keys, hphys0.names.known, hphys0.names.ctxNames, hphys0.names.params,
      hphys0.names.failureNames⟩⟩
  have hmodeStart : HasRecMode false ckStart.en := hmode0
  have hhintsStart : HintBasesUnpacked ckStart.en.t.scope.hints := hhints0
  rw [Twin.Body.Kernel.inductive.Nested.check_occurrences_loop.eq_body] at lpRun
  let spec (_ : Unit)
      (p : inductive.Nested × parse.Input × nbe.Store × alloc.sync.Arc synthetic.Context × check.Checker ×
        core.slice.iter.Iter (U32 × U32) × synthetic.Context ×
        Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
        env.Environment × synthetic.Context ×
        Slice scope_backend.PackedNode × Slice (Array U32 2#usize) × Slice env.DeclMeta ×
        env.Environment × synthetic.Context)
      (start : Cursor pureSignature)
      (res : parse.Input × check.Checker × core.result.Result Unit (error_ast.Error error.Diagnostic))
      (finish : Cursor pureSignature) : Prop :=
    EvalTransferWF p.2.2.2.2.1.en → EngineTermsPhysOK p.2.2.2.2.1.en → HasRecMode false p.2.2.2.2.1.en →
    HintBasesUnpacked p.2.2.2.2.1.en.t.scope.hints →
    TwinPhys own (fun o => o.1 = p.2.1 ∧ CheckerTwinPhysPost rowMap p.2.2.2.2.1.en o.2.1.en) start res finish
  have hlp : (inp1 = { s with t := tRem } ∧ CheckerTwinPhysPost rowMap ckStart.en ck1.en) ∧
      AllReplies (LegalReply pureClosures own) midLp := by
    refine Body.mutual_spec (spec := spec) _ ?_ ()
      (nst, { s with t := tRem }, stRem, s.context, ckStart, it0, alloc.sync.Arc.deref s.context,
       ck0.en.packed, ck0.en.extra, ck0.en.decl_meta, ck0.en.env, ck0.en.context,
       ck0.en.packed, ck0.en.extra, ck0.en.decl_meta, ck0.en.env, ck0.en.context)
      _ (inp1, ck1, res1) _ lpRun hwfStart hphysStart.terms hmodeStart hhintsStart leg3
    intro _ ⟨n0, i0, st0', ctx0', c0', it, ca, sa, sb, sc, ea, cb, sd, se, sf, eb, cc⟩ calls hcalls
      start value finish lrun wf0 hp0 mode0 hints0
    refine (?_ : MBodySpec spec (TwinPhys own fun o => o.1 = i0 ∧ CheckerTwinPhysPost rowMap c0'.en o.2.1.en) _)
      calls hcalls start value finish lrun
    refine TwinPhys.lift_bind fun x _ => ?_
    rcases x with ⟨o, it1⟩
    cases o with
    | none =>
      refine TwinPhys.bind (Q := fun s6 => s6 = Sum.inl (c0', .Ok ()))
        (TwinPhys.lift fun z hz => by cases Result.ok_injective hz; rfl) fun s6 hs6 => ?_
      subst hs6
      exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨rfl, CheckerTwinPhysPost.refl wf0 hp0 mode0⟩
    | some pair =>
      rcases pair with ⟨_, occ⟩
      refine TwinPhys.bind
        (Q := fun s6 => match s6 with
          | Sum.inl p => CheckerTwinPhysPost rowMap c0'.en p.1.en
          | Sum.inr t => t.2.1 = i0 ∧ CheckerTwinPhysPost rowMap c0'.en t.2.2.2.2.1.en)
        (TwinPhys.bind (Q := fun o => CheckerTwinPhysPost rowMap c0'.en o.2.en)
          (TwinPhys.ofBody fun q0 w mid iRun leg => checker_infer_twin_phys wf0 hp0 mode0 hints0 leg iRun) fun w pw => ?_)
        fun s6 hs6 => ?_
      · rcases w with ⟨r', c1'⟩
        cases r' <;> exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          first | exact pw | exact ⟨rfl, pw⟩
      · cases s6 with
        | inl p =>
          exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨rfl, hs6⟩
        | inr t =>
          refine TwinPhys.call fun q0 w mid hspec leg => ?_
          obtain ⟨hieq, p1⟩ := hs6
          obtain ⟨⟨hi2, p2⟩, leg2⟩ := hspec p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints0) leg
          exact ⟨⟨hi2.trans hieq, p1.trans p2⟩, leg2⟩
  obtain ⟨hinp1, hpost⟩ := hlp.1
  subst hinp1
  obtain ⟨hgrow, hcore, hpack, hchk, hL, hM, _, _⟩ :=
    repStoreCore_of_checker_twin_phys hp (ck := ckStart) hct0 hcev0 hphysStart.names hpost hinto
  exact ⟨rfl, hgrow, hcore, hpack, hchk, hL, hM⟩

private theorem restored_types_twin_phys {own : Option InputId} {rowMap : U32 → Option env.Decl}
    {ck ck' : check.Checker} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q rest : Cursor pureSignature}
    (wf : EvalTransferWF ck.en) (hp : EngineTermsPhysOK ck.en) (mode : HasRecMode false ck.en)
    (hints : HintBasesUnpacked ck.en.t.scope.hints)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.restored_types ck d).eval
      (Twin.Body.Kernel.inductive.restored_types ck d).entry q = .ok ((r, ck'), rest)) :
    CheckerTwinPhysPost rowMap ck.en ck'.en ∧ AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.restored_types.eq_body] at run
  obtain ⟨⟨r1, ck1⟩, _, sRun, run⟩ := body_bind_ok run
  obtain ⟨p1, leg1⟩ := checker_infer_sort_twin_phys (rows := rowMap) wf hp mode hints legal sRun
  cases r1 with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨p1, leg1⟩
  | Ok _ =>
    cases hkind : d.kind with
    | Recursor _ _ _ _ rules _ _ =>
      rw [hkind] at run; dsimp only at run
      obtain ⟨it0, _, run⟩ := body_bind_lift_ok run
      obtain ⟨s1, mid1, lpRun, run⟩ := body_bind_ok run
      rw [Twin.Body.Kernel.inductive.restored_types_loop.eq_body] at lpRun
      let spec (_ : Unit) (p : core.slice.iter.Iter env.Rule × check.Checker)
          (start : Cursor pureSignature)
          (res : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker))
          (finish : Cursor pureSignature) : Prop :=
        EvalTransferWF p.2.en → EngineTermsPhysOK p.2.en → HasRecMode false p.2.en →
        HintBasesUnpacked p.2.en.t.scope.hints →
        TwinPhys own (fun s => match s with
          | Sum.inl c => CheckerTwinPhysPost rowMap p.2.en c.en
          | Sum.inr pair => CheckerTwinPhysPost rowMap p.2.en pair.2.en) start res finish
      let postRes := fun s : Sum check.Checker (core.result.Result Unit (error_ast.Error error.Diagnostic) × check.Checker) =>
        match s with
        | Sum.inl c => CheckerTwinPhysPost rowMap ck1.en c.en
        | Sum.inr pair => CheckerTwinPhysPost rowMap ck1.en pair.2.en
      have hlp : postRes s1 ∧ AllReplies (LegalReply pureClosures own) mid1 := by
        refine Body.mutual_spec (spec := spec) _ ?_ () (it0, ck1) _ s1 mid1 lpRun
          p1.term.wf p1.phys.1 p1.term.mode (p1.hints hints) leg1
        intro _ ⟨it, c⟩ calls hcalls start value finish lrun wf0 hp0 mode0 hints0
        refine (?_ : MBodySpec spec (TwinPhys own fun s => match s with
          | Sum.inl c' => CheckerTwinPhysPost rowMap c.en c'.en
          | Sum.inr pair => CheckerTwinPhysPost rowMap c.en pair.2.en) _) calls hcalls start value finish lrun
        refine TwinPhys.lift_bind fun x _ => ?_
        rcases x with ⟨o, it1⟩
        cases o with
        | none => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact CheckerTwinPhysPost.refl wf0 hp0 mode0
        | some rule =>
          refine TwinPhys.bind (Q := fun o => CheckerTwinPhysPost rowMap c.en o.2.en)
            (TwinPhys.ofBody fun q0 w mid iRun leg => checker_infer_twin_phys wf0 hp0 mode0 hints0 leg iRun) fun w pw => ?_
          rcases w with ⟨r2, c2⟩
          cases r2 with
          | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact pw
          | Ok _ =>
            refine TwinPhys.call fun q0 w mid hspec leg => ?_
            obtain ⟨p2, leg2⟩ := hspec pw.term.wf pw.phys.1 pw.term.mode (pw.hints hints0) leg
            refine ⟨?_, leg2⟩
            cases w with
            | inl c3 => exact pw.trans p2
            | inr pair => exact pw.trans p2
      cases s1 with
      | inl c =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨p1.trans hlp.1, hlp.2⟩
      | inr pair =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨p1.trans hlp.1, hlp.2⟩
    | _ =>
      rw [hkind] at run; dsimp only at run
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨p1, leg1⟩

/-- Twin polling physical frame for `inductive::check_all_restored`: preserves the input shape,
`ArenasExtend`, `RepStoreCore`, `BlockPackedFrame`, and checker store invariants on both
verdicts, cancellation included. -/
theorem check_all_restored_twin_frame {cfg : limits.Config} {s s' : parse.Input} {rowMap : U32 → Option env.Decl}
    {checks checks' : nbe.Store} {restored : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore s rowMap) (htrack : CacheTracked s)
    (hrecs : ∀ d ∈ restored.val, DeclNamesIn (arenaLen s.env.names) d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_all_restored s cfg checks restored).eval
      (Twin.Body.Kernel.inductive.check_all_restored s cfg checks restored).entry q =
        .ok ((r, s', checks'), rest)) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ RepStoreCore s' rowMap ∧
      BlockPackedFrame s s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
      ArenaWF checks'.u.levels ∧ Layered.Nbe.LevelMapFlatOK checks'.u := by
  have hctx := cacheTracked_contextNamesIn hp htrack
  have hsingle : ∀ {inp out1 : parse.Input} {chk chk1 : nbe.Store} {d : env.Decl}
      {r1 : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q0 q1 : Cursor pureSignature},
      RepStoreCore inp rowMap → ContextNamesIn inp.context inp.env.names →
      DeclNamesIn (arenaLen inp.env.names) d →
      StorePhysOK chk inp.t.scope inp.env.names → ArenaWF chk.u.levels → Layered.Nbe.LevelMapFlatOK chk.u →
      AllReplies (LegalReply pureClosures own) q0 →
      (Twin.Body.Kernel.inductive.check_restored inp cfg chk d).eval
        (Twin.Body.Kernel.inductive.check_restored inp cfg chk d).entry q0 = .ok ((r1, out1, chk1), q1) →
      (out1 = { inp with t := out1.t } ∧ ArenasExtend inp out1 ∧ RepStoreCore out1 rowMap ∧
        BlockPackedFrame inp out1 ∧ StorePhysOK chk1 out1.t.scope out1.env.names ∧
        ArenaWF chk1.u.levels ∧ Layered.Nbe.LevelMapFlatOK chk1.u) ∧
      AllReplies (LegalReply pureClosures own) q1 := by
    intro inp out1 chk chk1 d r1 q0 q1 hp0 hctx0 hd0 hst0 hL0 hM0 leg0 rRun
    rw [Twin.Body.Kernel.inductive.check_restored.eq_body] at rRun
    obtain ⟨ctx0, hctxEq, rRun⟩ := body_bind_lift_ok rRun
    obtain ⟨c0, hc0, rRun⟩ := body_bind_lift_ok rRun
    unfold parse.views.Input.context at hctxEq; cases Result.ok_injective hctxEq
    simp only [lift] at hc0; cases Result.ok_injective hc0
    obtain ⟨⟨st0, _⟩, _, stRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨_, hstP, hstL, hstM, leg1⟩ := stage_store_step_core hst0 hL0 hM0 leg0 stRun
    obtain ⟨⟨t0, _⟩, _, tRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 tRun
    obtain ⟨c1, hc1, rRun⟩ := body_bind_lift_ok rRun
    simp only [lift] at hc1; cases Result.ok_injective hc1
    obtain ⟨v0, hv0, rRun⟩ := body_bind_lift_ok rRun
    rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
    cases Result.ok_injective hv0
    obtain ⟨ck0, _, ckRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨hwf0, hphys0, _, hmode0, hhints0, hct0, hcev0, leg3⟩ :=
      checker_with_safety_entry_core hp0 hctx0 hstP hstL hstM hd0.2.1 leg2 ckRun
    obtain ⟨⟨r2, ck1⟩, _, rtRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨p1, leg4⟩ := restored_types_twin_phys (rowMap := rowMap) hwf0 hphys0.terms hmode0 hhints0 leg3 rtRun
    obtain ⟨hret, rfl⟩ := body_lift_ok rRun
    obtain ⟨⟨t1, st1⟩, hinto, hret⟩ := bind_eq_ok hret
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    obtain ⟨hgrow, hcore, hpack, hchk, hL, hM, _, _⟩ :=
      repStoreCore_of_checker_twin_phys hp0 hct0 hcev0 hphys0.names p1 hinto
    exact ⟨⟨rfl, hgrow, hcore, hpack, hchk, hL, hM⟩, leg4⟩
  rw [Twin.Body.Kernel.inductive.check_all_restored.eq_body] at run
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  have hit0Rest : sliceRest it0 = restored.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit0
    cases Result.ok_injective hit0; simp [sliceRest]
  rw [Twin.Body.Kernel.inductive.check_all_restored_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × limits.Config × nbe.Store)
      (start : Cursor pureSignature)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    cfg = p.2.2.1 →
    RepStoreCore p.2.1 rowMap → ContextNamesIn p.2.1.context p.2.1.env.names →
    (∀ d ∈ sliceRest p.1, DeclNamesIn (arenaLen p.2.1.env.names) d) →
    StorePhysOK p.2.2.2 p.2.1.t.scope p.2.1.env.names →
    ArenaWF p.2.2.2.u.levels → Layered.Nbe.LevelMapFlatOK p.2.2.2.u →
    TwinPhys own (fun o => o.2.1 = { p.2.1 with t := o.2.1.t } ∧ ArenasExtend p.2.1 o.2.1 ∧
      RepStoreCore o.2.1 rowMap ∧ BlockPackedFrame p.2.1 o.2.1 ∧
      StorePhysOK o.2.2 o.2.1.t.scope o.2.1.env.names ∧
      ArenaWF o.2.2.u.levels ∧ Layered.Nbe.LevelMapFlatOK o.2.2.u) start res finish
  refine (Body.mutual_spec (spec := spec) _ ?_ () (it0, s, cfg, checks) q (r, s', checks') rest run
    rfl hp hctx (by rw [hit0Rest]; exact hrecs) hstore storeLevels storeMap legal).1
  intro _ ⟨it, inp, cf, chk⟩ calls hcalls start value finish lrun hcf hp0 hctx0 hds0 hst0 hL0 hM0
  subst hcf
  refine (?_ : MBodySpec spec (TwinPhys own fun o => o.2.1 = { inp with t := o.2.1.t } ∧ ArenasExtend inp o.2.1 ∧
    RepStoreCore o.2.1 rowMap ∧ BlockPackedFrame inp o.2.1 ∧
    StorePhysOK o.2.2 o.2.1.t.scope o.2.1.env.names ∧
    ArenaWF o.2.2.u.levels ∧ Layered.Nbe.LevelMapFlatOK o.2.2.u) _) calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hx => ?_
  rcases x with ⟨o, it1⟩
  obtain ⟨ho, hrest1⟩ := slice_next_rest hx
  cases o with
  | none =>
    exact TwinPhys.lift fun z hz => by
      cases Result.ok_injective hz
      exact ⟨rfl, ArenasExtend.refl _, hp0, BlockPackedFrame.refl _, hst0, hL0, hM0⟩
  | some d =>
    have hd0 := hds0 d (List.mem_of_mem_head? ho.symm)
    refine TwinPhys.bind
      (Q := fun o => o.2.1 = { inp with t := o.2.1.t } ∧ ArenasExtend inp o.2.1 ∧
        RepStoreCore o.2.1 rowMap ∧ BlockPackedFrame inp o.2.1 ∧
        StorePhysOK o.2.2 o.2.1.t.scope o.2.1.env.names ∧
        ArenaWF o.2.2.u.levels ∧ Layered.Nbe.LevelMapFlatOK o.2.2.u)
      (TwinPhys.ofBody fun q0 w mid sRun leg => hsingle hp0 hctx0 hd0 hst0 hL0 hM0 leg sRun) fun w => ?_
    rcases w with ⟨r1, inp1, chk1⟩
    rintro ⟨hsh1, hgrow1, hp1, hpack1, hst1, hL1, hM1⟩
    cases r1 with
    | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨hsh1, hgrow1, hp1, hpack1, hst1, hL1, hM1⟩
    | Ok _ =>
      refine TwinPhys.call fun q0 w mid hspec leg => ?_
      dsimp only at hsh1 hgrow1 hp1 hpack1 hst1 hL1 hM1
      have hctx1 : ContextNamesIn inp1.context inp1.env.names := by rw [hsh1]; exact hctx0
      have hds1 : ∀ x ∈ sliceRest it1, DeclNamesIn (arenaLen inp1.env.names) x := by
        rw [hsh1]; exact fun x hx => hds0 x (sliceRest_tail_mem hrest1 hx)
      obtain ⟨⟨hsh2, hgrow2, hp2, hpack2, hst2, hL2, hM2⟩, leg2⟩ := hspec rfl hp1 hctx1 hds1 hst1 hL1 hM1 leg
      exact ⟨⟨by rw [hsh2, hsh1], hgrow1.trans hgrow2, hp2, hpack1.trans hpack2, hst2, hL2, hM2⟩, leg2⟩

/-- Twin polling physical frame for `inductive::check_computation_rules`: preserves the input
shape, `ArenasExtend`, `RepStoreCore`, `BlockPackedFrame`, and checker store physical
invariants on both verdicts, cancellation included. -/
theorem check_computation_rules_twin_frame {cfg : limits.Config} {s s' : parse.Input} {rowMap : U32 → Option env.Decl}
    {checks checks' : nbe.Store} {recs : Slice env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore s rowMap) (htrack : CacheTracked s)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.check_computation_rules s cfg checks recs).eval
      (Twin.Body.Kernel.inductive.check_computation_rules s cfg checks recs).entry q =
        .ok ((r, s', checks'), rest)) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ RepStoreCore s' rowMap ∧
      BlockPackedFrame s s' ∧ StorePhysOK checks' s'.t.scope s'.env.names := by
  have hctx := cacheTracked_contextNamesIn hp htrack
  have hsingle : ∀ {inp out1 : parse.Input} {chk chk1 : nbe.Store} {d : env.Decl}
      {r1 : core.result.Result Unit (error_ast.Error error.Diagnostic)} {q0 q1 : Cursor pureSignature},
      RepStoreCore inp rowMap → ContextNamesIn inp.context inp.env.names →
      DeclHandlesIn inp.t d ∧ DeclNamesIn (arenaLen inp.env.names) d →
      StorePhysOK chk inp.t.scope inp.env.names → ArenaWF chk.u.levels → Layered.Nbe.LevelMapFlatOK chk.u →
      AllReplies (LegalReply pureClosures own) q0 →
      (Twin.Body.Kernel.inductive.check_recursor_rules inp cfg chk d).eval
        (Twin.Body.Kernel.inductive.check_recursor_rules inp cfg chk d).entry q0 = .ok ((r1, out1, chk1), q1) →
      (out1 = { inp with t := out1.t } ∧ ArenasExtend inp out1 ∧ RepStoreCore out1 rowMap ∧
        BlockPackedFrame inp out1 ∧ StorePhysOK chk1 out1.t.scope out1.env.names ∧
        ArenaWF chk1.u.levels ∧ Layered.Nbe.LevelMapFlatOK chk1.u) ∧
      AllReplies (LegalReply pureClosures own) q1 := by
    intro inp out1 chk chk1 d r1 q0 q1 hp0 hctx0 hd0 hst0 hL0 hM0 leg0 rRun
    rw [Twin.Body.Kernel.inductive.check_recursor_rules.eq_body] at rRun
    obtain ⟨ctx0, hctxEq, rRun⟩ := body_bind_lift_ok rRun
    obtain ⟨c0, hc0, rRun⟩ := body_bind_lift_ok rRun
    unfold parse.views.Input.context at hctxEq; cases Result.ok_injective hctxEq
    simp only [lift] at hc0; cases Result.ok_injective hc0
    obtain ⟨⟨st0, _⟩, _, stRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨_, hstP, hstL, hstM, leg1⟩ := stage_store_step_core hst0 hL0 hM0 leg0 stRun
    obtain ⟨⟨t0, _⟩, _, tRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 tRun
    obtain ⟨c1, hc1, rRun⟩ := body_bind_lift_ok rRun
    simp only [lift] at hc1; cases Result.ok_injective hc1
    obtain ⟨v0, hv0, rRun⟩ := body_bind_lift_ok rRun
    rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
    cases Result.ok_injective hv0
    obtain ⟨ck0, _, ckRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨hwf0, hphys0, hhh0, hmode0, hhints0, hct0, hcev0, leg3⟩ :=
      checker_with_safety_entry_core hp0 hctx0 hstP hstL hstM hd0.2.2.1 leg2 ckRun
    obtain ⟨⟨r2, ck1⟩, _, recRun, rRun⟩ := body_bind_ok rRun
    obtain ⟨p1, leg4⟩ := recursor_rules_preserve_types_twin_phys (rows := rowMap) hwf0 hphys0 hhh0 hmode0 hhints0
      (by rw [hct0, hcev0]; exact hd0) leg3 recRun
    obtain ⟨hret, rfl⟩ := body_lift_ok rRun
    obtain ⟨⟨t1, st1⟩, hinto, hret⟩ := bind_eq_ok hret
    obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    obtain ⟨hgrow, hcore, hpack, hchk, hL, hM, _, _⟩ :=
      repStoreCore_of_checker_twin_phys hp0 hct0 hcev0 hphys0.names p1 hinto
    exact ⟨⟨rfl, hgrow, hcore, hpack, hchk, hL, hM⟩, leg4⟩
  rw [Twin.Body.Kernel.inductive.check_computation_rules.eq_body] at run
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  have hit0Rest : sliceRest it0 = recs.val := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit0
    cases Result.ok_injective hit0; simp [sliceRest]
  rw [Twin.Body.Kernel.inductive.check_computation_rules_loop.eq_body] at run
  let spec (_ : Unit) (p : core.slice.iter.Iter env.Decl × parse.Input × limits.Config × nbe.Store)
      (start : Cursor pureSignature)
      (res : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × nbe.Store)
      (finish : Cursor pureSignature) : Prop :=
    cfg = p.2.2.1 →
    RepStoreCore p.2.1 rowMap → ContextNamesIn p.2.1.context p.2.1.env.names →
    (∀ d ∈ sliceRest p.1, DeclHandlesIn p.2.1.t d ∧ DeclNamesIn (arenaLen p.2.1.env.names) d) →
    StorePhysOK p.2.2.2 p.2.1.t.scope p.2.1.env.names →
    ArenaWF p.2.2.2.u.levels → Layered.Nbe.LevelMapFlatOK p.2.2.2.u →
    TwinPhys own (fun o => o.2.1 = { p.2.1 with t := o.2.1.t } ∧ ArenasExtend p.2.1 o.2.1 ∧
      RepStoreCore o.2.1 rowMap ∧ BlockPackedFrame p.2.1 o.2.1 ∧
      StorePhysOK o.2.2 o.2.1.t.scope o.2.1.env.names) start res finish
  refine (Body.mutual_spec (spec := spec) _ ?_ () (it0, s, cfg, checks) q (r, s', checks') rest run
    rfl hp hctx (by rw [hit0Rest]; exact hrecs) hstore storeLevels storeMap legal).1
  intro _ ⟨it, inp, cf, chk⟩ calls hcalls start value finish lrun hcf hp0 hctx0 hds0 hst0 hL0 hM0
  subst hcf
  refine (?_ : MBodySpec spec (TwinPhys own fun o => o.2.1 = { inp with t := o.2.1.t } ∧ ArenasExtend inp o.2.1 ∧
    RepStoreCore o.2.1 rowMap ∧ BlockPackedFrame inp o.2.1 ∧
    StorePhysOK o.2.2 o.2.1.t.scope o.2.1.env.names) _) calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hx => ?_
  rcases x with ⟨o, it1⟩
  obtain ⟨ho, hrest1⟩ := slice_next_rest hx
  cases o with
  | none =>
    exact TwinPhys.lift fun z hz => by
      cases Result.ok_injective hz
      exact ⟨rfl, ArenasExtend.refl _, hp0, BlockPackedFrame.refl _, hst0⟩
  | some d =>
    have hd0 := hds0 d (List.mem_of_mem_head? ho.symm)
    refine TwinPhys.bind
      (Q := fun o => o.2.1 = { inp with t := o.2.1.t } ∧ ArenasExtend inp o.2.1 ∧
        RepStoreCore o.2.1 rowMap ∧ BlockPackedFrame inp o.2.1 ∧
        StorePhysOK o.2.2 o.2.1.t.scope o.2.1.env.names ∧
        ArenaWF o.2.2.u.levels ∧ Layered.Nbe.LevelMapFlatOK o.2.2.u)
      (TwinPhys.ofBody fun q0 w mid sRun leg => hsingle hp0 hctx0 hd0 hst0 hL0 hM0 leg sRun) fun w => ?_
    rcases w with ⟨r1, inp1, chk1⟩
    rintro ⟨hsh1, hgrow1, hp1, hpack1, hst1, hL1, hM1⟩
    cases r1 with
    | Err _ => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; exact ⟨hsh1, hgrow1, hp1, hpack1, hst1⟩
    | Ok _ =>
      refine TwinPhys.call fun q0 w mid hspec leg => ?_
      dsimp only at hsh1 hgrow1 hp1 hpack1 hst1 hL1 hM1
      have hctx1 : ContextNamesIn inp1.context inp1.env.names := by rw [hsh1]; exact hctx0
      have hds1 : ∀ x ∈ sliceRest it1, DeclHandlesIn inp1.t x ∧ DeclNamesIn (arenaLen inp1.env.names) x :=
        fun x hx => ⟨declHandlesIn_of_prefix (hds0 x (sliceRest_tail_mem hrest1 hx)).1
            hp0.terms hp1.terms hgrow1.1,
          by rw [hsh1]; exact (hds0 x (sliceRest_tail_mem hrest1 hx)).2⟩
      obtain ⟨⟨hsh2, hgrow2, hp2, hpack2, hst2⟩, leg2⟩ := hspec rfl hp1 hctx1 hds1 hst1 hL1 hM1 leg
      exact ⟨⟨by rw [hsh2, hsh1], hgrow1.trans hgrow2, hp2, hpack1.trans hpack2, hst2⟩, leg2⟩

/-- Twin polling physical frame for `inductive::Nested::new`: preserves `ArenasExtend`,
`BlockStageCore`, and checker universe invariants on both verdicts, and builds `NestedWF`
on success. -/
theorem nested_new_twin_frame {cfg : limits.Config} {s₀ s s' : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {ds : List env.Decl} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.new s cfg checks inds ctors).eval
      (Twin.Body.Kernel.inductive.Nested.new s cfg checks inds ctors).entry q =
        .ok ((r, s', checks'), rest)) :
    ArenasExtend s s' ∧ BlockStageCore s₀ g rows ds s' checks' ∧
      ArenaWF checks'.u.levels ∧ Layered.Nbe.LevelMapFlatOK checks'.u ∧
      ∀ nst, r = .Ok nst → NestedWF nst s' := by
  rw [Twin.Body.Kernel.inductive.Nested.new.eq_body,
    Twin.Body.Kernel.inductive.Nested.new_inner.eq_body] at run
  obtain ⟨i0, hi0, run⟩ := body_bind_lift_ok run
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (hi0.symm.trans hi1)
  have hi0Mem : i0 ∈ inds.val := slice_index_usize_mem hi0
  obtain ⟨ps, hps, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hps
  cases Result.ok_injective hps
  obtain ⟨⟨levels, t1⟩, _, plRun, run⟩ := body_bind_ok run
  have hplSrc := term.Terms.param_levels_src hstage.store.terms.levels.mem hstage.store.levelMap legal plRun
  obtain ⟨_, prePl⟩ := body_prefix _ _ plRun
  have leg1 := allReplies_suffix (prePl ▸ legal)
  obtain ⟨ht1, htn1, hpre1, hls1⟩ := terms_param_levels_frame hstage.store.terms hstage.store.termNames
    (ps := alloc.vec.Vec.deref i0.d.params)
    (fun p hp => (hwf.1 i0 hi0Mem).2.1.2.1 p (by simpa [alloc.vec.Vec.deref] using hp)) hplSrc
  have hback1 := termsParamLevelsFrame checkerBackingFrame hplSrc
  have hbases1 : Layered.Session.TermsFlatBasesKept s.t t1 := termsParamLevelsPackedBacking hplSrc
  have hscope1 : t1.scope = s.t.scope := by
    unfold term.Terms.param_levels at hplSrc
    obtain ⟨⟨_, _⟩, _, hplSrc⟩ := bind_eq_ok hplSrc
    cases Result.ok_injective hplSrc; rfl
  have hutf81 : StrsUtf8 s.t → StrsUtf8 t1 := fun old i v r' => old i v (by rwa [hscope1] at r')
  have hgrow1 := arenasExtend_terms_of_prefix (s := s) hstage.store.terms ht1 hpre1
  have hpack1 := BlockPackedFrame.of_terms_growth (s := s) hstage.store.terms ht1 hpre1 hback1 hbases1 hutf81
  have hcore1 := hstage.store.of_terms_growth ht1 htn1 hpre1 hback1 hbases1.2.2.2.2.2.2.2.2
  have hchk1 : StorePhysOK checks t1.scope s.env.names := by rw [hscope1]; exact hstage.checksPhys
  obtain ⟨i2, hi2, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (hi0.symm.trans hi2)
  obtain ⟨ctx0, hctx0, run⟩ := body_bind_lift_ok run
  obtain ⟨c0, hc0, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx0; cases Result.ok_injective hctx0
  simp only [lift] at hc0; cases Result.ok_injective hc0
  obtain ⟨⟨st0, _⟩, _, stRun, run⟩ := body_bind_ok run
  obtain ⟨_, hstP, hstL, hstM, leg2⟩ := stage_store_step_core (s := { s with t := t1 }) hchk1 storeLevels storeMap leg1 stRun
  obtain ⟨⟨t1Taken, _⟩, _, tRun, run⟩ := body_bind_ok run
  obtain ⟨ht1Eq, leg3⟩ := save_take_terms_step leg2 tRun
  subst t1Taken
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc1; cases Result.ok_injective hc1
  obtain ⟨v0, hv0, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
  cases Result.ok_injective hv0
  obtain ⟨ck0, _, ckRun, run⟩ := body_bind_ok run
  have hctx1 : ContextNamesIn s.context s.env.names :=
    cached_context_names_in_core hstage.context hstage.store.envRows hstage.store.keys.tables
      hstage.nameMapTotal hstage.spellingRoute
  obtain ⟨hwf0, hphys0, _, hmode0, hhints0, hct0, hcev0, leg4⟩ :=
    checker_with_safety_entry_core (s := { s with t := t1 }) hcore1 hctx1 hstP hstL hstM
      (hwf.1 i0 hi0Mem).2.1.2.1 leg3 ckRun
  obtain ⟨i3, hi3, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (hi0.symm.trans hi3)
  have hty0 : i0.d.ty.val < termLen ck0.en.t.scope := by
    rw [hct0, hscope1]; exact (hwf.1 i0 hi0Mem).1.1
  obtain ⟨⟨r1, ck1⟩, _, plocRun, run⟩ := body_bind_ok run
  obtain ⟨p1, hps1, _⟩ := param_locals_twin_phys (rowMap := rowsAfter g.rows ds) hwf0 hphys0.terms hmode0 hhints0 hty0 leg4 plocRun
  obtain ⟨hret, _⟩ := body_lift_ok run
  obtain ⟨s1, hs1, hret⟩ := bind_eq_ok hret
  obtain ⟨locs, hlocs, hret⟩ := bind_eq_ok hret
  obtain ⟨lbs, hlbs, hret⟩ := bind_eq_ok hret
  obtain ⟨⟨t2, st2⟩, hinto, hret⟩ := bind_eq_ok hret
  have hlocsEq : locs.val = ck1.en.locals.val := by
    unfold nbe.Engine.impl.locals at hs1; cases Result.ok_injective hs1
    have := slice_to_vec_id (inst := BuiltinClone (U32 × Option U32)) (fun _ => rfl) hlocs
    simpa [alloc.vec.Vec.deref] using this
  obtain ⟨hgrow2, hcore2, hpack2, hchk2, hL2, hM2, ht2Eq, hst2Eq⟩ :=
    repStoreCore_of_checker_twin_phys (s := { s with t := t1 }) hcore1 hct0 hcev0 hphys0.names p1 hinto
  have hgrow12 := hgrow1.trans hgrow2
  have hstage2 : BlockStageCore s₀ g rows ds { s with t := t2 } st2 :=
    hstage.of_terms_growth hcore2 (hpack1.trans hpack2) rfl hgrow12 hchk2
  cases r1 with
  | Err _ =>
    obtain ⟨hErr, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨hgrow12, hstage2, hL2, hM2, fun _ hc => by cases hErr.trans hc⟩
  | Ok params =>
    obtain ⟨v1, hv1, hret⟩ := bind_eq_ok hret
    obtain ⟨itI, hitI, hret⟩ := bind_eq_ok hret
    obtain ⟨mI, hmI, hret⟩ := bind_eq_ok hret
    obtain ⟨v2, hv2, hret⟩ := bind_eq_ok hret
    obtain ⟨v3, hv3, hret⟩ := bind_eq_ok hret
    obtain ⟨hm, hhm, hret⟩ := bind_eq_ok hret
    obtain ⟨hOk, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    refine ⟨hgrow12, hstage2, hL2, hM2, fun nst hnstEq => ?_⟩
    have hNst := core.result.Result.Ok.inj (hOk.trans hnstEq)
    subst hNst
    have hv1Val : v1.val = inds.val := sliceCloneFromEq (fun _ _ => cloneIndEq) hv1
    have hv3Val : v3.val = ctors.val := sliceCloneFromEq (fun _ _ => cloneCtorEq) hv3
    have hv2Val : ∀ n ∈ v2.val, n.val < arenaLen s.env.names := by
      unfold core.slice.Slice.iter at hitI; cases Result.ok_injective hitI
      unfold core.iter.traits.iterator.Iterator.map.default at hmI; cases Result.ok_injective hmI
      have hmap : v2.val = inds.val.map (fun i => i.d.name) := by
        have := Layered.Check.collect_map_slice (g := fun i : inductive.Ind => i.d.name)
          (fun _ _ => ⟨(), rfl⟩) hv2
        simpa [sliceRest] using this
      rw [hmap]
      intro n hn
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
      exact (hwf.1 i hi).2.1.1
    have hlvLe12 := arenaLen_le_of_extends ht1.levels.mem hcore2.terms.levels.mem hgrow2.2.2.2.1
    have hwf2 := hwf.extend hstage.store hcore2 hgrow12
    have hhmEmpty : hm.contents.entries = [] := by
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
      obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
      cases Result.ok_injective hhm; rfl
    exact
      { terms :=
          { locals := fun p hp' => by
              rw [hlocsEq] at hp'; rw [ht2Eq]; exact p1.phys.1.locals p hp'
            params := fun p hp' => by rw [ht2Eq]; exact hps1 params rfl p hp'
            levels := fun l hl => (hls1 l hl).trans_le hlvLe12
            inds := fun i hi => (hwf2.1 i (hv1Val ▸ hi)).1
            ctors := fun c hc => (hwf2.2 c (hv3Val ▸ hc)).1
            mapping := by simp [alloc.vec.Vec.new]
            groups := by simp [alloc.vec.Vec.new]
            replaced := by simp [hhmEmpty] }
        noLocalNames := rfl
        ps := (hwf.1 i0 hi0Mem).2.1.2.1
        inds := fun i hi => (hwf.1 i (hv1Val ▸ hi)).2
        indNames := hv2Val
        ctors := fun c hc => (hwf.2 c (hv3Val ▸ hc)).2
        mappingNames := by simp [alloc.vec.Vec.new]
        ctorMapping := by simp [alloc.vec.Vec.new]
        skipNames := by simp [alloc.vec.Vec.new] }

private theorem terms_param_levels_name_blind {t t' : term.Terms} {ps : Slice U32}
    {levels : alloc.vec.Vec U32} (ht : TermsPhysOK t)
    (hpl : term.Terms.param_levels t ps = .ok (levels, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧ TermsMetaKept t t' ∧
      t'.scope = t.scope ∧ ∀ l ∈ levels.val, l.val < arenaLen t'.u.levels := by
  obtain ⟨hscEq, hst', hlv', hinst', hlvExt⟩ := (terms_param_levels_steps hpl).ok ht.store ht.levels ht.inst
  have ht' : TermsPhysOK t' := ⟨hst', hlv', hinst'⟩
  have hpre : TermsPrefix t t' :=
    ⟨by rw [hscEq], by rw [hscEq], by rw [hscEq], by rw [hscEq], by rw [hscEq], by rw [hscEq],
     arenaVals_prefix_of_extends ht.levels.mem ht'.levels.mem hlvExt⟩
  have hback := termsParamLevelsFrame checkerBackingFrame hpl
  have hflat := termsParamLevelsPackedBacking hpl
  have hmeta := termsMetaKept_of_backing_bases hback hflat
  have hfor := terms_param_levels_lvl hpl ht.levels
  have hls : ∀ l ∈ levels.val, l.val < arenaLen t'.u.levels := by
    have haux : ∀ xs ys, List.Forall₂ (fun l u => Layered.Nbe.LvlEval (arenaCell t'.u.levels) l u) xs ys →
        ∀ l ∈ xs, l.val < arenaLen t'.u.levels := by
      intro xs ys h2
      induction h2 with
      | nil => intro _ h; cases h
      | @cons a b xs' ys' hab _ ih =>
        intro l hl
        rcases List.mem_cons.mp hl with rfl | htl
        · cases hab with
          | zero hc | param hc | succ hc _ | max hc _ _ | imax hc _ _ => exact ht'.levels.mem.some_lt hc
        · exact ih l htl
    exact haux _ _ hfor
  exact ⟨ht', hpre, hmeta, hscEq, hls⟩

private theorem env_get_ok_handles {ev : env.Environment} {t : term.Terms}
    {rowMap : U32 → Option env.Decl} {n : U32} {val : env.Decl}
    (hrows : EnvRows ev rowMap) (hhandles : EnvHandlesIn t rowMap)
    (h : env.Environment.get ev n = .ok (.Ok val)) : DeclHandlesIn t val := by
  unfold env.Environment.get at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  rw [env_get_opt_rows hrows n] at ho
  cases Result.ok_injective ho
  cases hrow : rowMap n with
  | none =>
    rw [hrow] at h; unfold core.option.Option.ok_or_else at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h; cases Result.ok_injective h
  | some d =>
    rw [hrow] at h; unfold core.option.Option.ok_or_else at h
    cases core.result.Result.Ok.inj (Result.ok_injective h)
    exact hhandles n val hrow

private theorem store_default_terms_ok {sc : scope_backend.Storage} {nm : verified_arena.Arena (alloc.sync.Arc Str)} :
    ∀ st, nbe.Store.Insts.CoreDefaultDefault.default = .ok st →
      StoreTermsIn st sc ∧ ArenaWF st.u.levels ∧ Layered.Nbe.LevelMapFlatOK st.u := by
  intro st hdef
  have hphys : StorePhysOK st sc nm := storePhysOK_default hdef
  have hu0 := store_default_universes hdef
  exact ⟨hphys.termsIn, (Layered.Nbe.Physical.universes_default_spec hu0).1.mem, Layered.Nbe.universes_default_uFlat hu0⟩

private theorem store_keep_verdicts_terms_in {st st' : nbe.Store} {k : nbe.Known}
    {sc : scope_backend.Storage} (h : StoreTermsIn st sc)
    (hk : nbe.Store.keep_verdicts_for st k = .ok st') : StoreTermsIn st' sc := by
  unfold nbe.Store.keep_verdicts_for at hk
  obtain ⟨b, _, hk⟩ := bind_eq_ok hk
  cases b with
  | true =>
    simp only [↓reduceIte] at hk
    obtain ⟨_, _, hk⟩ := bind_eq_ok hk
    cases Result.ok_injective hk; exact h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    cases Result.ok_injective hk; exact h

private theorem nested_new_template_twin_terms_frame {cfg : limits.Config} {s inp out : parse.Input}
    {rowMap : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {skip : alloc.vec.Vec U32}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore s rowMap)
    (hinp : inp = { s with t := inp.t })
    (ht : TermsPhysOK inp.t) (hmeta : TermsMetaKept s.t inp.t)
    (hinds : ∀ i ∈ inds.val, IndHandlesIn inp.t i)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn inp.t c)
    (hstore : StoreTermsIn checks inp.t.scope)
    (storeLevels : ArenaWF checks.u.levels) (storeMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.new_template inp cfg checks inds ctors skip).eval
      (Twin.Body.Kernel.inductive.Nested.new_template inp cfg checks inds ctors skip).entry q =
        .ok ((r, out, checks'), rest)) :
    out = { inp with t := out.t } ∧ TermsPhysOK out.t ∧ TermsPrefix inp.t out.t ∧
      TermsMetaKept inp.t out.t ∧
      (∀ nst, r = .Ok nst → NestedTermsWF nst out.t ∧ nst.local_names.isSome) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have henv : inp.env = s.env := by rw [hinp]
  have hlm : Layered.Nbe.LevelMapFlatOK inp.t.u := fun fm hfm =>
    hp.levelMap fm (hmeta.mapFlat.symm.trans hfm)
  have hhintsIn : HintBasesUnpacked inp.t.scope.hints := hmeta.hintBasesUnpacked hp.hintBasesUnpacked
  rw [Twin.Body.Kernel.inductive.Nested.new_template.eq_body,
    Twin.Body.Kernel.inductive.Nested.new_inner.eq_body] at run
  obtain ⟨i0, hi0, run⟩ := body_bind_lift_ok run
  obtain ⟨i1, hi1, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (hi0.symm.trans hi1)
  have hi0Mem : i0 ∈ inds.val := slice_index_usize_mem hi0
  obtain ⟨ps, hps, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hps
  cases Result.ok_injective hps
  obtain ⟨⟨levels, t1⟩, _, plRun, run⟩ := body_bind_ok run
  have hplSrc := term.Terms.param_levels_src ht.levels.mem hlm legal plRun
  obtain ⟨_, prePl⟩ := body_prefix _ _ plRun
  have leg1 := allReplies_suffix (prePl ▸ legal)
  obtain ⟨ht1, hpre1, hmeta1, hsc1, hls1⟩ := terms_param_levels_name_blind ht hplSrc
  have hlm1 : Layered.Nbe.LevelMapFlatOK t1.u := fun fm hfm => hlm fm (hmeta1.mapFlat.symm.trans hfm)
  have hhints1 : HintBasesUnpacked t1.scope.hints := hmeta1.hintBasesUnpacked hhintsIn
  obtain ⟨i2, hi2, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (hi0.symm.trans hi2)
  obtain ⟨ctx0, hctx0, run⟩ := body_bind_lift_ok run
  obtain ⟨c0, hc0, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx0; cases Result.ok_injective hctx0
  simp only [lift] at hc0; cases Result.ok_injective hc0
  obtain ⟨⟨st0, _⟩, _, stRun, run⟩ := body_bind_ok run
  have hstSrc := stage_store_replayP leg1 stRun
  obtain ⟨selected, -, hsel, hstShape⟩ := Layered.Check.stage_store_fields hstSrc
  have hst0Terms : StoreTermsIn st0 t1.scope := by
    rw [hstShape, hsc1]
    have h1 : StoreTermsIn selected inp.t.scope := by
      unfold nbe.Store.for_context at hsel
      obtain ⟨b, _, hsel⟩ := bind_eq_ok hsel
      cases b with
      | true =>
        simp only [↓reduceIte] at hsel
        obtain ⟨_, _, hsel⟩ := bind_eq_ok hsel
        obtain ⟨sDef, hsDef, hsel⟩ := bind_eq_ok hsel
        obtain ⟨k, _, hsel⟩ := bind_eq_ok hsel
        obtain ⟨s1, hs1, hsel⟩ := bind_eq_ok hsel
        cases Result.ok_injective hsel
        have hdefT := (store_default_terms_ok (sc := inp.t.scope) (nm := s.env.names) sDef hsDef).1
        have hs1T := store_keep_verdicts_terms_in (st := { sDef with native := _, verdict_known := checks.verdict_known })
          ⟨hdefT.1, hdefT.2⟩ hs1
        exact ⟨hs1T.1, hs1T.2⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hsel
        obtain ⟨k, _, hsel⟩ := bind_eq_ok hsel
        obtain ⟨s1, hs1, hsel⟩ := bind_eq_ok hsel
        cases Result.ok_injective hsel
        have hs1T := store_keep_verdicts_terms_in hstore hs1
        exact ⟨hs1T.1, hs1T.2⟩
    exact ⟨h1.1, h1.2⟩
  obtain ⟨hstL, hstM⟩ := stage_store_universes storeLevels storeMap hstSrc
  obtain ⟨_, cutSt⟩ := body_prefix _ _ stRun
  have leg2 := allReplies_suffix (cutSt ▸ leg1)
  obtain ⟨⟨t1Taken, _⟩, _, tRun, run⟩ := body_bind_ok run
  obtain ⟨ht1Eq, leg3⟩ := save_take_terms_step leg2 tRun
  subst t1Taken
  obtain ⟨c1, hc1, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc1; cases Result.ok_injective hc1
  obtain ⟨v0, hv0, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
  cases Result.ok_injective hv0
  obtain ⟨ck0, _, ckRun, run⟩ := body_bind_ok run
  obtain ⟨tok, hckSrc, hwf0, hrec0⟩ := checker_with_safety_entry
    (t := t1) ⟨ht1.store.terms.store, ht1.levels.mem⟩ hlm1 (henv.symm ▸ hp.keys.tables.1)
    (fun fm hfm => hp.declMap fm (henv ▸ hfm)) (fun fm hfm => hp.nameMap fm (henv ▸ hfm))
    hstL hstM leg3 ckRun
  have hck0Fields : EngineTermsPhysOK ck0.en ∧ ck0.en.t = t1 ∧ HasRecMode false ck0.en ∧
      HintBasesUnpacked ck0.en.t.scope.hints := by
    have hsrc0 := hckSrc
    unfold check.Checker.with_safety at hsrc0
    obtain ⟨sel1, hnl, hsrc0⟩ := bind_eq_ok hsrc0
    obtain ⟨en0, hnew, hsrc0⟩ := bind_eq_ok hsrc0
    have heq : { en := en0, gadgets := none } = withTokenChecker tok ck0 := Result.ok_injective hsrc0
    have hckEn : en0 = withToken tok ck0.en := congrArg check.Checker.en heq
    have hselTerms : StoreTermsIn sel1 t1.scope := by
      unfold nbe.Store.new_local_context at hnl
      iterate 3 obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
      cases Result.ok_injective hnl
      exact ⟨hst0Terms.1, hst0Terms.2⟩
    have hphys0 : EngineTermsPhysOK en0 :=
      engine_new_terms_phys_ok ht1 hselTerms (fun _ hc => by cases hc) hnew
    obtain ⟨het0, -, -⟩ := engine_new_fields hnew
    have het : ck0.en.t = t1 := by
      have := congrArg nbe.Engine.t hckEn; simpa [withToken] using this.symm.trans het0
    have hpCk : EngineTermsPhysOK ck0.en := by
      rw [hckEn] at hphys0
      exact ⟨hphys0.terms, hphys0.storeTerms, hphys0.locals, hphys0.frozen, hphys0.failureExpr⟩
    exact ⟨hpCk, het, ⟨hrec0.2.1, hrec0.2.2.1, fun hc => by cases hc⟩, het.symm ▸ hhints1⟩
  obtain ⟨hphys0, hct0, hmode0, hhints0⟩ := hck0Fields
  obtain ⟨_, cutCk⟩ := body_prefix _ _ ckRun
  have leg4 := allReplies_suffix (cutCk ▸ leg3)
  obtain ⟨i3, hi3, run⟩ := body_bind_lift_ok run
  cases Result.ok_injective (hi0.symm.trans hi3)
  have hty0 : i0.d.ty.val < termLen ck0.en.t.scope := by
    rw [hct0, hsc1]; exact (hinds i0 hi0Mem).1
  obtain ⟨⟨r1, ck1⟩, _, plocRun, run⟩ := body_bind_ok run
  obtain ⟨p1, hps1, leg5⟩ := param_locals_twin_phys (rowMap := rowMap) hwf0 hphys0 hmode0 hhints0 hty0 leg4 plocRun
  obtain ⟨hret, rfl⟩ := body_lift_ok run
  obtain ⟨s1, hs1, hret⟩ := bind_eq_ok hret
  obtain ⟨locs, hlocs, hret⟩ := bind_eq_ok hret
  obtain ⟨lbs, _, hret⟩ := bind_eq_ok hret
  obtain ⟨⟨t2, st2⟩, hinto, hret⟩ := bind_eq_ok hret
  unfold check.Checker.into_parts at hinto; cases Result.ok_injective hinto
  have hpre2 : TermsPrefix t1 ck1.en.t := hct0 ▸ p1.phys.2.1
  have hmeta2 : TermsMetaKept t1 ck1.en.t := termsMetaKept_of_backing_bases (hct0 ▸ p1.term.backing) (hct0 ▸ p1.term.kept)
  have hpre12 := hpre1.trans hpre2
  have hmeta12 := hmeta1.trans hmeta2
  cases r1 with
  | Err _ =>
    obtain ⟨hErr, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨rfl, p1.phys.1.terms, hpre12, hmeta12, (fun _ hc => by cases hErr.trans hc), leg5⟩
  | Ok params =>
    obtain ⟨v1, hv1, hret⟩ := bind_eq_ok hret
    obtain ⟨_, _, hret⟩ := bind_eq_ok hret
    obtain ⟨_, _, hret⟩ := bind_eq_ok hret
    obtain ⟨_, _, hret⟩ := bind_eq_ok hret
    obtain ⟨v3, hv3, hret⟩ := bind_eq_ok hret
    obtain ⟨hm, hhm, hret⟩ := bind_eq_ok hret
    obtain ⟨hOk, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    refine ⟨rfl, p1.phys.1.terms, hpre12, hmeta12, fun nst hnstEq => ?_, leg5⟩
    have hNst := core.result.Result.Ok.inj (hOk.trans hnstEq); subst hNst
    have hlocsEq : locs.val = ck1.en.locals.val := by
      unfold nbe.Engine.impl.locals at hs1; cases Result.ok_injective hs1
      have := slice_to_vec_id (inst := BuiltinClone (U32 × Option U32)) (fun _ => rfl) hlocs
      simpa [alloc.vec.Vec.deref] using this
    have hv1Val : v1.val = inds.val := sliceCloneFromEq (fun _ _ => cloneIndEq) hv1
    have hv3Val : v3.val = ctors.val := sliceCloneFromEq (fun _ _ => cloneCtorEq) hv3
    have hhmEmpty : hm.contents.entries = [] := by
      unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
      obtain ⟨_, _, hhm⟩ := bind_eq_ok hhm
      cases Result.ok_injective hhm; rfl
    have hlvLe12 := (terms_prefix_lens ht1 p1.phys.1.terms hpre2).2
    exact ⟨⟨fun p hp' => by rw [hlocsEq] at hp'; exact p1.phys.1.locals p hp',
      hps1 params rfl, fun l hl => (hls1 l hl).trans_le hlvLe12,
      fun i hi => declHandlesIn_of_prefix (hinds i (hv1Val ▸ hi)) ht p1.phys.1.terms hpre12,
      fun c hc => declHandlesIn_of_prefix (hctors c (hv3Val ▸ hc)) ht p1.phys.1.terms hpre12,
      by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new], by simp [hhmEmpty]⟩, rfl⟩

private theorem zero_rank_nested_family_loop0_loop0_twin_frame {s inp : parse.Input}
    {rowMap : U32 → Option env.Decl} {k_all g_auxs us p_args : Slice U32}
    {iter : core.slice.iter.Iter (U32 × U32)} {nst0 : inductive.Nested} {ip : parse.Input}
    {kn0 : Usize} {tm : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {ki : alloc.vec.Vec inductive.Ind} {kc : alloc.vec.Vec inductive.Ctor} {tc : nbe.Store}
    {n0 : inductive.Nested} {fp : alloc.vec.Vec (U32 × U32)} {own : Option InputId}
    {q0 q1 : Cursor pureSignature}
    {res : Sum (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor) × parse.Input ×
        std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
        (error_ast.Error error.Diagnostic) × parse.Input ×
        std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)}
    (hp : RepStoreCore s rowMap)
    (hinp : inp = { s with t := inp.t })
    (ht : TermsPhysOK inp.t) (hmeta : TermsMetaKept s.t inp.t)
    (hpArgs : ∀ p ∈ p_args.val, p.val < termLen inp.t.scope)
    (hip : ip = { inp with t := ip.t }) (ht0 : TermsPhysOK ip.t)
    (hpre0 : TermsPrefix inp.t ip.t) (hmeta0 : TermsMetaKept inp.t ip.t)
    (hn0 : NestedTermsWF n0 ip.t) (hiter0 : ∀ p ∈ sliceRest iter, p.2.val < termLen ip.t.scope)
    (leg0 : AllReplies (LegalReply pureClosures own) q0)
    (l00Run : (Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop0 k_all g_auxs us p_args
      iter nst0 ip kn0 tm ki kc tc n0 fp).eval
    (Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop0 k_all g_auxs us p_args
      iter nst0 ip kn0 tm ki kc tc n0 fp).entry q0 = .ok (res, q1)) :
    (let oIp := Sum.elim (fun x => x.2.1) (fun x => x.2.1) res
     oIp = { ip with t := oIp.t } ∧ TermsPhysOK oIp.t ∧ TermsPrefix ip.t oIp.t ∧ TermsMetaKept ip.t oIp.t) ∧
    inductive.Nested.zero_rank_nested_family_loop0_loop0 k_all g_auxs us p_args
      iter nst0 ip kn0 tm ki kc tc n0 fp = .ok res ∧
    AllReplies (LegalReply pureClosures own) q1 := by
  have henv : inp.env = s.env := by rw [hinp]
  have hdeclMap : ∀ fm, (alloc.sync.Arc.deref inp.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hfm => hp.declMap fm (henv ▸ hfm)
  have hnameMap : NameMapFlatOK inp.env := fun fm hfm => hp.nameMap fm (henv ▸ hfm)
  have hnamesWF : ArenaWF inp.env.names := henv.symm ▸ hp.keys.tables.1
  rw [Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop0.eq_body] at l00Run
  let spec (_ : Unit)
      (p : Slice U32 × Slice U32 × Slice U32 × Slice U32 ×
        core.slice.iter.Iter (U32 × U32) × inductive.Nested × parse.Input × Usize ×
        std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
        alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor × nbe.Store ×
        inductive.Nested × alloc.vec.Vec (U32 × U32))
      (start : Cursor pureSignature)
      (val : Sum (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor) × parse.Input ×
          std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
        (core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
          (error_ast.Error error.Diagnostic) × parse.Input ×
          std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global))
      (finish : Cursor pureSignature) : Prop :=
    p.2.2.2.1 = p_args →
    p.2.2.2.2.2.2.1 = { inp with t := p.2.2.2.2.2.2.1.t } → TermsPhysOK p.2.2.2.2.2.2.1.t →
    TermsPrefix inp.t p.2.2.2.2.2.2.1.t → TermsMetaKept inp.t p.2.2.2.2.2.2.1.t →
    NestedTermsWF p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.1.t →
    (∀ x ∈ sliceRest p.2.2.2.2.1, x.2.val < termLen p.2.2.2.2.2.2.1.t.scope) →
    TwinPhys own (fun v =>
      (let oIp := Sum.elim (fun x => x.2.1) (fun x => x.2.1) v
       oIp = { p.2.2.2.2.2.2.1 with t := oIp.t } ∧ TermsPhysOK oIp.t ∧
         TermsPrefix p.2.2.2.2.2.2.1.t oIp.t ∧ TermsMetaKept p.2.2.2.2.2.2.1.t oIp.t) ∧
      inductive.Nested.zero_rank_nested_family_loop0_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2 = .ok v) start val finish
  have hret := Body.mutual_spec (spec := spec) _ ?_ ()
    (k_all, g_auxs, us, p_args, iter, nst0, ip, kn0, tm, ki, kc, tc, n0, fp) q0 res q1 l00Run
    rfl hip ht0 hpre0 hmeta0 hn0 hiter0 leg0
  · exact ⟨hret.1.1, hret.1.2, hret.2⟩
  intro _ ⟨kaA, gaA, usA, paA, it, nstA, ipA, knA, tmA, kiA, kcA, tcA, nA, fpA⟩ calls hcalls
    start value finish lrun hpaA hipA htA hpreA hmetaA hnA hiterA
  dsimp only at hpaA hipA htA hpreA hmetaA hnA hiterA
  subst paA
  refine (?_ : MBodySpec spec (TwinPhys own fun v =>
    (let oIp := Sum.elim (fun x => x.2.1) (fun x => x.2.1) v
     oIp = { ipA with t := oIp.t } ∧ TermsPhysOK oIp.t ∧ TermsPrefix ipA.t oIp.t ∧ TermsMetaKept ipA.t oIp.t) ∧
    inductive.Nested.zero_rank_nested_family_loop0_loop0 kaA gaA usA p_args
      it nstA ipA knA tmA kiA kcA tcA nA fpA = .ok v) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hx => ?_
  rcases x with ⟨o, it1⟩
  obtain ⟨ho, hrest1⟩ := slice_next_rest hx
  cases o with
  | none =>
    exact TwinPhys.lift fun z hz => by
      have hsrc : inductive.Nested.zero_rank_nested_family_loop0_loop0 kaA gaA usA p_args
          it nstA ipA knA tmA kiA kcA tcA nA fpA = .ok z := by
        rw [inductive.Nested.zero_rank_nested_family_loop0_loop0.eq_def, hx, bind_ok]
        exact hz
      obtain ⟨_, _, hz⟩ := bind_eq_ok hz
      obtain ⟨_, _, hz⟩ := bind_eq_ok hz
      obtain ⟨_, _, hz⟩ := bind_eq_ok hz
      obtain ⟨_, _, hz⟩ := bind_eq_ok hz
      cases Result.ok_injective hz
      exact ⟨⟨rfl, htA, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩, hsrc⟩
  | some pair =>
    rcases pair with ⟨t_aux, t_occ⟩
    have hoccA : t_occ.val < termLen ipA.t.scope := hiterA (t_aux, t_occ) (List.mem_of_mem_head? ho.symm)
    have hlmA : Layered.Nbe.LevelMapFlatOK ipA.t.u := fun fm hfm =>
      hp.levelMap fm (hmeta.mapFlat.symm.trans (hmetaA.mapFlat.symm.trans hfm))
    refine TwinPhys.bind
      (Q := fun w => inductive.copy_levels ipA.t t_occ nA.ps.deref usA = .ok w ∧
        TermsPhysOK w.2 ∧ TermsPrefix ipA.t w.2 ∧ TermsMetaKept ipA.t w.2 ∧
        ∀ e', w.1 = .Ok e' → e'.val < termLen w.2.scope)
      (TwinPhys.ofBody fun qA w mid cpRun leg => by
        have hcp := inductive.copy_levels_src htA.store.terms.store htA.levels.mem hlmA leg cpRun
        obtain ⟨_, cut⟩ := body_prefix _ _ cpRun
        exact ⟨⟨hcp, copy_levels_terms_frame htA hoccA hcp⟩, allReplies_suffix (cut ▸ leg)⟩) fun w => ?_
    rcases w with ⟨rcp, t1⟩
    rintro ⟨hcpSrc, ht1, hpre1, hmeta1, hok1⟩
    refine TwinPhys.bind
      (Q := fun s1 =>
        match s1 with
        | Sum.inl p1 =>
            (p1.2 = { ipA with t := p1.2.t } ∧ TermsPhysOK p1.2.t ∧
              TermsPrefix ipA.t p1.2.t ∧ TermsMetaKept ipA.t p1.2.t) ∧
            inductive.Nested.zero_rank_nested_family_loop0_loop0 kaA gaA usA p_args it nstA ipA knA tmA kiA kcA tcA nA fpA =
              .ok (Sum.inr (p1.1, p1.2, tmA))
        | Sum.inr t1' =>
            (t1'.2.1 = { ipA with t := t1'.2.1.t } ∧ TermsPhysOK t1'.2.1.t ∧
              TermsPrefix ipA.t t1'.2.1.t ∧ TermsMetaKept ipA.t t1'.2.1.t ∧
              t1'.2.2.2.2.2.2.2.1 = nA ∧ t1'.2.2.2.2.2.2.2.2.2 = it1) ∧
            ∀ v, inductive.Nested.zero_rank_nested_family_loop0_loop0 kaA gaA usA p_args
              t1'.2.2.2.2.2.2.2.2.2 t1'.1 t1'.2.1 t1'.2.2.1 t1'.2.2.2.1 t1'.2.2.2.2.1
              t1'.2.2.2.2.2.1 t1'.2.2.2.2.2.2.1 t1'.2.2.2.2.2.2.2.1 t1'.2.2.2.2.2.2.2.2.1 = .ok v →
              inductive.Nested.zero_rank_nested_family_loop0_loop0 kaA gaA usA p_args it nstA ipA knA tmA kiA kcA tcA nA fpA = .ok v)
      ?_ fun s1 hs1 => ?_
    · cases rcp with
      | Err _ =>
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          refine ⟨⟨rfl, ht1, hpre1, hmeta1⟩, ?_⟩
          rw [inductive.Nested.zero_rank_nested_family_loop0_loop0.eq_def]
          simp only [hx, hcpSrc, bind_ok, Aeneas.Std.uncurry_apply_pair]
      | Ok val =>
        have hval1 := hok1 val rfl
        have hlm1 : Layered.Nbe.LevelMapFlatOK t1.u := fun fm hfm => hlmA fm (hmeta1.mapFlat.symm.trans hfm)
        have hn1 : NestedTermsWF nA t1 := nestedTermsWF_grow hnA htA ht1 hpre1
        refine TwinPhys.bind
          (Q := fun w => inductive.Nested.bind nA { ipA with t := t1 } val false = .ok w ∧
            w.2 = { ipA with t := w.2.t } ∧ TermsPhysOK w.2.t ∧
            TermsPrefix t1 w.2.t ∧ TermsMetaKept t1 w.2.t ∧ w.1.val < termLen w.2.t.scope)
          (TwinPhys.ofBody fun qB w mid bRun leg => by
            have henvA : ({ ipA with t := t1 } : parse.Input).env = inp.env := by dsimp only; rw [hipA]
            have hb := inductive_nested_bind_src (input := { ipA with t := t1 })
              ⟨ht1.store.terms.store, ht1.levels.mem⟩ hlm1
              (by rw [henvA]; exact hnamesWF) (fun fm hfm => hdeclMap fm (by rw [← henvA]; exact hfm))
              (by rw [henvA]; exact hnameMap) leg bRun
            obtain ⟨_, cut⟩ := body_prefix _ _ bRun
            obtain ⟨hsh, ht2, hpre2, hmeta2, hcl⟩ := nested_bind_terms_frame (s := { ipA with t := t1 }) ht1 hn1 hval1 hb
            exact ⟨⟨hb, by rw [hsh], ht2, hpre2, hmeta2, hcl⟩, allReplies_suffix (cut ▸ leg)⟩) fun w => ?_
        rcases w with ⟨closed, inp1⟩
        rintro ⟨hbSrc, hsh1, ht2, hpre2, hmeta2, hcl2⟩
        dsimp only at hsh1 ht2 hpre2 hmeta2 hcl2
        refine TwinPhys.lift_bind fun s2 hs2 => ?_
        have hs2Bound : ∀ p ∈ s2.val, p.val < termLen inp1.t.scope := by
          intro p hp'
          have hpMem : p ∈ p_args.val := by
            unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeToUsizeSlice at hs2
            dsimp only at hs2
            unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hs2
            split at hs2
            · cases Result.ok_injective hs2
              simp only [Slice.from_val, List.slice, List.drop_zero] at hp'
              exact List.mem_of_mem_take hp'
            · simp at hs2
          exact (hpArgs p hpMem).trans_le (termLen_le_of_prefix ht.store.terms.store ht2.store.terms.store
            (hpreA.trans (hpre1.trans hpre2)))
        refine TwinPhys.bind
          (Q := fun w => inductive.Nested.instantiate_params nstA inp1 closed s2 = .ok w ∧
            w.2 = { inp1 with t := w.2.t } ∧ TermsPhysOK w.2.t ∧
            TermsPrefix inp1.t w.2.t ∧ TermsMetaKept inp1.t w.2.t)
          (TwinPhys.ofBody fun qC w mid ipRun leg => by
            have hipSrc := inductive.Nested.instantiate_params_src ht2.store.terms.store leg ipRun
            obtain ⟨_, cut⟩ := body_prefix _ _ ipRun
            obtain ⟨hsh3, ht3, hpre3, hmeta3, _⟩ := nested_instantiate_params_frame ht2 hcl2 hs2Bound hipSrc
            exact ⟨⟨hipSrc, hsh3, ht3, hpre3, hmeta3⟩, allReplies_suffix (cut ▸ leg)⟩) fun w => ?_
        rcases w with ⟨rip, inp2⟩
        rintro ⟨hipSrc, hsh2, ht3, hpre3, hmeta3⟩
        dsimp only at hsh2 ht3 hpre3 hmeta3
        have hshAll : inp2 = { ipA with t := inp2.t } := by rw [hsh2, hsh1]
        have hpreAll := hpre1.trans (hpre2.trans hpre3)
        have hmetaAll := hmeta1.trans (hmeta2.trans hmeta3)
        refine TwinPhys.bind
          (Q := fun s3 =>
            match s3 with
            | Sum.inl p1 =>
                (p1.2 = { ipA with t := p1.2.t } ∧ TermsPhysOK p1.2.t ∧
                  TermsPrefix ipA.t p1.2.t ∧ TermsMetaKept ipA.t p1.2.t) ∧
                inductive.Nested.zero_rank_nested_family_loop0_loop0 kaA gaA usA p_args it nstA ipA knA tmA kiA kcA tcA nA fpA =
                  .ok (Sum.inr (p1.1, p1.2, tmA))
            | Sum.inr t1' =>
                (t1'.2.1 = { ipA with t := t1'.2.1.t } ∧ TermsPhysOK t1'.2.1.t ∧
                  TermsPrefix ipA.t t1'.2.1.t ∧ TermsMetaKept ipA.t t1'.2.1.t ∧
                  t1'.2.2.2.2.2.2.2.1 = nA ∧ t1'.2.2.2.2.2.2.2.2.2 = it1) ∧
                ∀ v, inductive.Nested.zero_rank_nested_family_loop0_loop0 kaA gaA usA p_args
                  t1'.2.2.2.2.2.2.2.2.2 t1'.1 t1'.2.1 t1'.2.2.1 t1'.2.2.2.1 t1'.2.2.2.2.1
                  t1'.2.2.2.2.2.1 t1'.2.2.2.2.2.2.1 t1'.2.2.2.2.2.2.2.1 t1'.2.2.2.2.2.2.2.2.1 = .ok v →
                  inductive.Nested.zero_rank_nested_family_loop0_loop0 kaA gaA usA p_args it nstA ipA knA tmA kiA kcA tcA nA fpA = .ok v)
          ?_ fun s3 hs3 => by
            cases s3 <;> exact TwinPhys.lift fun z hz => by
              cases Result.ok_injective hz
              exact hs3
        cases rip with
        | Err _ =>
          exact TwinPhys.lift fun z hz => by
            cases Result.ok_injective hz
            refine ⟨⟨hshAll, ht3, hpreAll, hmetaAll⟩, ?_⟩
            rw [inductive.Nested.zero_rank_nested_family_loop0_loop0.eq_def]
            simp only [hx, hcpSrc, hbSrc, hs2, hipSrc, bind_ok, Aeneas.Std.uncurry_apply_pair]
        | Ok val1 =>
          refine TwinPhys.bind (Q := fun o1 => inductive.find_nested_key nstA.mapping.deref inp2.t val1 = .ok o1)
            (TwinPhys.ofBody fun qD o1 mid fRun leg => by
              obtain ⟨_, cut⟩ := body_prefix _ _ fRun
              exact ⟨inductive.find_nested_key_src ht3.store.terms.store.packed.base ht3.store.terms.store.extra.base
                ht3.store.terms.store.level_args.base ht3.store.terms.store.nats.base ht3.store.terms.store.strs.base
                ht3.levels.mem.base leg fRun, allReplies_suffix (cut ▸ leg)⟩) fun o1 ho1 => ?_
          cases o1 with
          | none =>
            exact TwinPhys.lift fun z hz => by
              obtain ⟨e, he, hz⟩ := bind_eq_ok hz
              cases Result.ok_injective hz
              refine ⟨⟨hshAll, ht3, hpreAll, hmetaAll⟩, ?_⟩
              rw [inductive.Nested.zero_rank_nested_family_loop0_loop0.eq_def]
              simp only [hx, hcpSrc, hbSrc, hs2, hipSrc, ho1, he, bind_ok, Aeneas.Std.uncurry_apply_pair]
          | some _ =>
            exact TwinPhys.lift fun z hz => by
              obtain ⟨⟨_, tm1⟩, htm1, hz⟩ := bind_eq_ok hz
              obtain ⟨fp1, hfp1, hz⟩ := bind_eq_ok hz
              cases Result.ok_injective hz
              refine ⟨⟨hshAll, ht3, hpreAll, hmetaAll, rfl, rfl⟩, fun v hv => ?_⟩
              rw [inductive.Nested.zero_rank_nested_family_loop0_loop0.eq_def]
              simp only [hx, hcpSrc, hbSrc, hs2, hipSrc, ho1, htm1, hfp1, bind_ok, Aeneas.Std.uncurry_apply_pair]
              exact hv
    · cases s1 with
      | inl p1 =>
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          exact hs1
      | inr t1' =>
        obtain ⟨⟨hshB, htB, hpreB, hmetaB, hnEq, hitEq⟩, hstep⟩ := hs1
        refine TwinPhys.call fun qD w mid hspec leg => ?_
        have hpreInB := hpreA.trans hpreB
        have hmetaInB := hmetaA.trans hmetaB
        have hnB : NestedTermsWF t1'.2.2.2.2.2.2.2.1 t1'.2.1.t := by
          rw [hnEq]; exact nestedTermsWF_grow hnA htA htB hpreB
        have hiterB : ∀ x ∈ sliceRest t1'.2.2.2.2.2.2.2.2.2, x.2.val < termLen t1'.2.1.t.scope := by
          rw [hitEq]
          intro x hx
          exact (hiterA x (sliceRest_tail_mem hrest1 hx)).trans_le
            (termLen_le_of_prefix htA.store.terms.store htB.store.terms.store hpreB)
        have hshB' : t1'.2.1 = { inp with t := t1'.2.1.t } := by rw [hshB, hipA]
        obtain ⟨⟨⟨hshC, htC, hpreC, hmetaC⟩, hrecSrc⟩, legC⟩ :=
          hspec rfl hshB' htB hpreInB hmetaInB hnB hiterB leg
        dsimp only at hshC htC hpreC hmetaC
        exact ⟨⟨⟨by rw [hshC, hshB], htC, hpreB.trans hpreC, hmetaB.trans hmetaC⟩, hstep _ hrecSrc⟩, legC⟩
private theorem zero_rank_nested_family_loop0_loop1_twin_frame {inp : parse.Input}
    {rowMap : U32 → Option env.Decl} {k_all : Slice U32}
    {rIt : core.ops.range.Range Usize} {nstA : inductive.Nested} {knpA : Usize}
    {tmapA : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {ki : alloc.vec.Vec inductive.Ind}
    {kc : alloc.vec.Vec inductive.Ctor} {j j1 i1 i2 : U32} {it1 : core.slice.iter.Iter U32}
    {v v1 cs : alloc.vec.Vec U32} {params indices i3 params1 indices1 : Usize}
    {ctorsV : alloc.vec.Vec U32} {b b1 b2 b3 : Bool} {i4 i5 : U32}
    {o : Option (alloc.sync.Arc env.Identity)} {own : Option InputId} {q0 q1 : Cursor pureSignature}
    {res : Sum (parse.Input × alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor)
      (core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
        (error_ast.Error error.Diagnostic) × parse.Input)}
    (hdeclMap : ∀ fm, (alloc.sync.Arc.deref inp.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnamesWF : ArenaWF inp.env.names)
    (hrows : EnvRows inp.env rowMap) (hhandles : EnvHandlesIn inp.t rowMap)
    (hd0 : DeclHandlesIn inp.t (env.Decl.mk i1 v i2
      (env.Kind.Inductive params indices ctorsV b b1 i3 v1 i4 i5) b2 b3 o))
    (hki0 : ∀ i ∈ ki.val, IndHandlesIn inp.t i) (hkc0 : ∀ c ∈ kc.val, CtorHandlesIn inp.t c)
    (leg0 : AllReplies (LegalReply pureClosures own) q0)
    (l01Run : (Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop1 k_all rIt nstA inp knpA tmapA
      ki kc j it1 j1 i1 v i2 params indices ctorsV b b1 i3 v1 i4 i5 b2 b3 o params1 indices1 cs).eval
    (Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop1 k_all rIt nstA inp knpA tmapA
      ki kc j it1 j1 i1 v i2 params indices ctorsV b b1 i3 v1 i4 i5 b2 b3 o params1 indices1 cs).entry q0 =
      .ok (res, q1)) :
    (Sum.elim (fun p => p.1 = inp ∧ (∀ i ∈ p.2.1.val, IndHandlesIn inp.t i) ∧ (∀ c ∈ p.2.2.val, CtorHandlesIn inp.t c))
      (fun p => p.2 = inp) res) ∧
    inductive.Nested.zero_rank_nested_family_loop0_loop1 k_all rIt nstA inp knpA tmapA
      ki kc j it1 j1 i1 v i2 params indices ctorsV b b1 i3 v1 i4 i5 b2 b3 o params1 indices1 cs = .ok res ∧
    AllReplies (LegalReply pureClosures own) q1 := by
  rw [Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family_loop0_loop1.eq_body] at l01Run
  let postL01 := Sum.elim
    (fun p : parse.Input × alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor =>
      p.1 = inp ∧ (∀ i ∈ p.2.1.val, IndHandlesIn inp.t i) ∧ (∀ c ∈ p.2.2.val, CtorHandlesIn inp.t c))
    (fun p : core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
        (error_ast.Error error.Diagnostic) × parse.Input => p.2 = inp)
  let spec (_ : Unit)
      (p : Slice U32 × core.ops.range.Range Usize × inductive.Nested × parse.Input × Usize ×
        std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
        alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor × U32 ×
        core.slice.iter.Iter U32 × U32 × U32 × alloc.vec.Vec U32 × U32 ×
        Usize × Usize × alloc.vec.Vec U32 × Bool × Bool × Usize × alloc.vec.Vec U32 × U32 × U32 ×
        Bool × Bool × Option (alloc.sync.Arc env.Identity) × Usize × Usize × alloc.vec.Vec U32)
      (start : Cursor pureSignature)
      (val : Sum (parse.Input × alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor)
        (core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
          (error_ast.Error error.Diagnostic) × parse.Input))
      (finish : Cursor pureSignature) : Prop :=
    p.2.2.2.1 = inp →
    DeclHandlesIn inp.t (env.Decl.mk p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (env.Kind.Inductive p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) →
    (∀ i ∈ p.2.2.2.2.2.2.1.val, IndHandlesIn inp.t i) →
    (∀ c ∈ p.2.2.2.2.2.2.2.1.val, CtorHandlesIn inp.t c) →
    TwinPhys own (fun v => postL01 v ∧
      inductive.Nested.zero_rank_nested_family_loop0_loop1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
        p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = .ok v) start val finish
  have hret := Body.mutual_spec (spec := spec) _ ?_ ()
    (k_all, rIt, nstA, inp, knpA, tmapA, ki, kc, j, it1, j1, i1, v, i2, params, indices, ctorsV,
     b, b1, i3, v1, i4, i5, b2, b3, o, params1, indices1, cs) q0 res q1 l01Run rfl hd0 hki0 hkc0 leg0
  · exact ⟨hret.1.1, hret.1.2, hret.2⟩
  intro _ ⟨kaA, itA, nstB, ipA, knpB, tmapB, kiA, kcA, jB, it1B, j1B, i1A, vA, i2A, pA, idxA, csA, bA, b1A, i3A, v1A, i4A, i5A, b2A, b3A, oA, p1A, idx1A, cs1A⟩
    calls hcalls start value finish lrun hipA hdA hkiA hkcA
  dsimp only at hipA hdA hkiA hkcA
  refine (?_ : MBodySpec spec (TwinPhys own fun v => postL01 v ∧
    inductive.Nested.zero_rank_nested_family_loop0_loop1 kaA itA nstB ipA knpB tmapB kiA kcA jB it1B j1B i1A vA i2A pA idxA csA bA b1A i3A v1A i4A i5A b2A b3A oA p1A idx1A cs1A = .ok v) _)
    calls hcalls start value finish lrun
  subst ipA
  refine TwinPhys.lift_bind fun x hx => ?_
  rcases x with ⟨oC, itB⟩
  cases oC with
  | none =>
    exact TwinPhys.lift fun z hz => by
      have hsrc : inductive.Nested.zero_rank_nested_family_loop0_loop1 kaA itA nstB inp knpB tmapB kiA kcA jB it1B j1B i1A vA i2A pA idxA csA bA b1A i3A v1A i4A i5A b2A b3A oA p1A idx1A cs1A = .ok z := by
        rw [inductive.Nested.zero_rank_nested_family_loop0_loop1.eq_def, hx, bind_ok]
        exact hz
      obtain ⟨_, _, hz⟩ := bind_eq_ok hz
      obtain ⟨ki1, hpush, hz⟩ := bind_eq_ok hz
      cases Result.ok_injective hz
      refine ⟨⟨rfl, fun x hx => ?_, hkcA⟩, hsrc⟩
      unfold alloc.vec.Vec.push at hpush; dsimp only at hpush
      split at hpush
      · cases Result.ok_injective hpush
        rcases (by simpa using hx : x ∈ kiA.val ∨ _) with h1 | rfl
        · exact hkiA x h1
        · exact hdA
      · simp at hpush
  | some cidx =>
    refine TwinPhys.lift_bind fun cn hcn => ?_
    refine TwinPhys.bind (Q := fun rG => env.Environment.get inp.env cn = .ok rG)
      (TwinPhys.ofBody fun qG w mid gRun leg => by
        obtain ⟨_, cut⟩ := body_prefix _ _ gRun
        exact ⟨env.Environment.get_src hdeclMap hnamesWF leg gRun, allReplies_suffix (cut ▸ leg)⟩) fun rG hrG => ?_
    refine TwinPhys.bind
      (Q := fun sG =>
        match sG with
        | Sum.inl rErr =>
            inductive.Nested.zero_rank_nested_family_loop0_loop1 kaA itA nstB inp knpB tmapB kiA kcA jB it1B j1B
              i1A vA i2A pA idxA csA bA b1A i3A v1A i4A i5A b2A b3A oA p1A idx1A cs1A = .ok (Sum.inr (rErr, inp))
        | Sum.inr tG =>
            (tG.2.1 = inp ∧
              DeclHandlesIn inp.t (env.Decl.mk tG.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.1
                tG.2.2.2.2.2.2.2.2.2.2.2.1
                (env.Kind.Inductive tG.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
                tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
              (∀ i ∈ tG.2.2.2.2.1.val, IndHandlesIn inp.t i) ∧
              (∀ c ∈ tG.2.2.2.2.2.1.val, CtorHandlesIn inp.t c)) ∧
            ∀ v, inductive.Nested.zero_rank_nested_family_loop0_loop1 kaA tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              tG.1 tG.2.1 tG.2.2.1 tG.2.2.2.1 tG.2.2.2.2.1 tG.2.2.2.2.2.1 tG.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.1
              tG.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.1
              tG.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              tG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = .ok v →
              inductive.Nested.zero_rank_nested_family_loop0_loop1 kaA itA nstB inp knpB tmapB kiA kcA jB it1B j1B
                i1A vA i2A pA idxA csA bA b1A i3A v1A i4A i5A b2A b3A oA p1A idx1A cs1A = .ok v)
      ?_ fun sG hsG => ?_
    · cases rG with
      | Err _ =>
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          rw [inductive.Nested.zero_rank_nested_family_loop0_loop1.eq_def]
          simp only [hx, hcn, hrG, bind_ok, Aeneas.Std.uncurry_apply_pair]
      | Ok val =>
        exact TwinPhys.lift fun z hz => by
          obtain ⟨cnd, hcnd, hz⟩ := bind_eq_ok hz
          have hcndEq : cnd = val := decl_clone_eq hcnd
          subst cnd
          have hvalIn : DeclHandlesIn inp.t val := env_get_ok_handles hrows hhandles hrG
          cases hck : val.kind with
          | Constructor _ _ _ =>
            simp only [hck] at hz
            obtain ⟨kc1, hpush, hz⟩ := bind_eq_ok hz
            cases Result.ok_injective hz
            refine ⟨⟨rfl, hdA, hkiA, fun c hc => ?_⟩, fun v hv => ?_⟩
            · unfold alloc.vec.Vec.push at hpush; dsimp only at hpush
              split at hpush
              · cases Result.ok_injective hpush
                rcases (by simpa using hc : c ∈ kcA.val ∨ _) with h1 | rfl
                · exact hkcA c h1
                · exact hvalIn
              · simp at hpush
            · rw [inductive.Nested.zero_rank_nested_family_loop0_loop1.eq_def]
              simp only [hx, hcn, hrG, hcnd, hck, hpush, bind_ok, Aeneas.Std.uncurry_apply_pair]
              exact hv
          | _ =>
            simp only [hck] at hz
            obtain ⟨e, he, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz
            rw [inductive.Nested.zero_rank_nested_family_loop0_loop1.eq_def]
            simp only [hx, hcn, hrG, hcnd, hck, he, bind_ok, Aeneas.Std.uncurry_apply_pair]
    · cases sG with
      | inl _ =>
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          exact ⟨rfl, hsG⟩
      | inr tG =>
        obtain ⟨⟨h1, h2, h3, h4⟩, hstep⟩ := hsG
        refine TwinPhys.call fun qH w mid hspec leg => by
          obtain ⟨⟨hpost, hrecSrc⟩, legH⟩ := hspec h1 h2 h3 h4 leg
          exact ⟨⟨hpost, hstep _ hrecSrc⟩, legH⟩
private theorem zero_rank_nested_family_twin_terms_frame {s inp out : parse.Input}
    {rowMap : U32 → Option env.Decl} {nst : inductive.Nested} {k_np : Usize}
    {k_all g_auxs us p_args : Slice U32}
    {tmap tmap' : std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hp : RepStoreCore s rowMap)
    (hinp : inp = { s with t := inp.t })
    (ht : TermsPhysOK inp.t) (hpre : TermsPrefix s.t inp.t) (hmeta : TermsMetaKept s.t inp.t)
    (hpArgs : ∀ p ∈ p_args.val, p.val < termLen inp.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family nst inp k_np k_all g_auxs us p_args tmap).eval
      (Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family nst inp k_np k_all g_auxs us p_args tmap).entry q =
        .ok ((r, out, tmap'), rest)) :
    out = { inp with t := out.t } ∧ TermsPhysOK out.t ∧ TermsPrefix inp.t out.t ∧
      TermsMetaKept inp.t out.t ∧
      (∀ v, r = .Ok v → inductive.Nested.zero_rank_nested_family nst inp k_np k_all g_auxs us p_args tmap =
        .ok (.Ok v, out, tmap')) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  have henv : inp.env = s.env := by rw [hinp]
  have hdeclMap : ∀ fm, (alloc.sync.Arc.deref inp.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hfm => hp.declMap fm (henv ▸ hfm)
  have hnameMap : NameMapFlatOK inp.env := fun fm hfm => hp.nameMap fm (henv ▸ hfm)
  have hnamesWF : ArenaWF inp.env.names := henv.symm ▸ hp.keys.tables.1
  have hkeysBase : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord inp.env.name_keys.base :=
    henv.symm ▸ hp.keys.tables.2.1.base
  have hintern : ∀ fm, inp.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hfm => hp.nameIntern fm (henv ▸ hfm)
  have hrows : EnvRows inp.env rowMap := henv.symm ▸ hp.envRows
  have hhandles : EnvHandlesIn inp.t rowMap := fun n d hr =>
    declHandlesIn_of_prefix (hp.envHandles n d hr) hp.terms ht hpre
  rw [Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family.eq_body] at run
  obtain ⟨it0, hit0, run⟩ := body_bind_lift_ok run
  rw [Twin.Body.Kernel.inductive.Nested.zero_rank_nested_family_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : Slice U32 × Slice U32 × Slice U32 × Slice U32 ×
        core.slice.iter.Iter U32 × inductive.Nested × parse.Input × Usize ×
        std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
        alloc.vec.Vec inductive.Ind × alloc.vec.Vec inductive.Ctor)
      (start : Cursor pureSignature)
      (val : core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
        (error_ast.Error error.Diagnostic) × parse.Input ×
        std.collections.hash.map.HashMap U32 U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (finish : Cursor pureSignature) : Prop :=
    p.1 = k_all → p.2.1 = g_auxs → p.2.2.1 = us → p.2.2.2.1 = p_args →
    p.2.2.2.2.2.2.1 = inp →
    (∀ i ∈ p.2.2.2.2.2.2.2.2.2.1.val, IndHandlesIn inp.t i) →
    (∀ c ∈ p.2.2.2.2.2.2.2.2.2.2.val, CtorHandlesIn inp.t c) →
    TwinPhys own (fun o =>
      (o.2.1 = { inp with t := o.2.1.t } ∧ TermsPhysOK o.2.1.t ∧
        TermsPrefix inp.t o.2.1.t ∧ TermsMetaKept inp.t o.2.1.t) ∧
      (∀ v, o.1 = .Ok v → inductive.Nested.zero_rank_nested_family_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.1
        p.2.2.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2.2.2 = .ok (.Ok v, o.2.1, o.2.2))) start val finish
  have hmain : ((out = { inp with t := out.t } ∧ TermsPhysOK out.t ∧
        TermsPrefix inp.t out.t ∧ TermsMetaKept inp.t out.t) ∧
      (∀ v, r = .Ok v → inductive.Nested.zero_rank_nested_family_loop0 k_all g_auxs us p_args it0 nst inp k_np tmap
        (alloc.vec.Vec.with_capacity inductive.Ind (Slice.len k_all))
        (alloc.vec.Vec.new inductive.Ctor) = .ok (.Ok v, out, tmap'))) ∧
      AllReplies (LegalReply pureClosures own) rest := by
    refine Body.mutual_spec (spec := spec) _ ?_ ()
      (k_all, g_auxs, us, p_args, it0, nst, inp, k_np, tmap,
       alloc.vec.Vec.with_capacity inductive.Ind (Slice.len k_all),
       alloc.vec.Vec.new inductive.Ctor) q (r, out, tmap') rest run
      rfl rfl rfl rfl rfl (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.new]) legal
    intro _ ⟨kaA, gaA, usA, paA, itA, nstA, ipA, knpA, tmapA, kiA, kcA⟩ calls hcalls start value finish lrun
      hkaA hgaA husA hpaA hipA hkiA hkcA
    dsimp only at hkaA hgaA husA hpaA hipA hkiA hkcA
    subst kaA; subst gaA; subst usA; subst paA
    refine (?_ : MBodySpec spec (TwinPhys own fun o =>
      (o.2.1 = { inp with t := o.2.1.t } ∧ TermsPhysOK o.2.1.t ∧
        TermsPrefix inp.t o.2.1.t ∧ TermsMetaKept inp.t o.2.1.t) ∧
      (∀ v, o.1 = .Ok v → inductive.Nested.zero_rank_nested_family_loop0 k_all g_auxs us p_args itA nstA ipA knpA tmapA
        kiA kcA = .ok (.Ok v, o.2.1, o.2.2))) _)
      calls hcalls start value finish lrun
    subst ipA
    refine TwinPhys.lift_bind fun x hx => ?_
    rcases x with ⟨oJ, it1⟩
    cases oJ with
    | none =>
      refine TwinPhys.bind (Q := fun tc => nbe.Store.Insts.CoreDefaultDefault.default = .ok tc)
        (TwinPhys.ofBody fun _ tc _ defRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ defRun
          exact ⟨nbe.Store.Insts.CoreDefaultDefault.default_src leg defRun, allReplies_suffix (cut ▸ leg)⟩)
        fun tc htc => ?_
      obtain ⟨htcTerms, htcL, htcM⟩ := store_default_terms_ok (sc := inp.t.scope) (nm := s.env.names) tc htc
      refine TwinPhys.lift_bind fun vSkip hvSkip => ?_
      have hlm0 : Layered.Nbe.LevelMapFlatOK inp.t.u := fun fm hfm =>
        hp.levelMap fm (hmeta.mapFlat.symm.trans hfm)
      refine TwinPhys.bind
        (Q := fun w => w.2.1 = { inp with t := w.2.1.t } ∧ TermsPhysOK w.2.1.t ∧
          TermsPrefix inp.t w.2.1.t ∧ TermsMetaKept inp.t w.2.1.t ∧
          ∀ n1, w.1 = .Ok n1 → NestedTermsWF n1 w.2.1.t ∧ n1.local_names.isSome ∧
            inductive.Nested.new_template inp nstA.config tc kiA.deref kcA.deref vSkip = .ok (.Ok n1, w.2.1, w.2.2))
        (TwinPhys.ofBody fun qT w mid tRun leg => by
          obtain ⟨hsh1, ht1, hpre1, hmeta1, hok1, leg1⟩ :=
            nested_new_template_twin_terms_frame hp hinp ht hmeta
              (fun i hi => hkiA i (by simpa [alloc.vec.Vec.deref] using hi))
              (fun c hc => hkcA c (by simpa [alloc.vec.Vec.deref] using hc))
              htcTerms htcL htcM leg tRun
          refine ⟨⟨hsh1, ht1, hpre1, hmeta1, fun n1 hn1 => ?_⟩, leg1⟩
          rcases w with ⟨rt0, ip0, tc0⟩
          dsimp only at hn1; subst hn1
          obtain ⟨hntSrc, _⟩ := inductive_nested_new_template_accepted ⟨ht.store.terms.store, ht.levels.mem⟩ hlm0
            hnamesWF hdeclMap hnameMap htcL htcM leg tRun
          exact ⟨(hok1 n1 rfl).1, (hok1 n1 rfl).2, hntSrc⟩) fun w => ?_
      rcases w with ⟨rt, inp1, tc1⟩
      rintro ⟨hsh1, ht1, hpre1, hmeta1, hok1⟩
      dsimp only at hsh1 ht1 hpre1 hmeta1 hok1
      cases rt with
      | Err _ =>
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          exact ⟨⟨hsh1, ht1, hpre1, hmeta1⟩, fun _ hc => by cases hc⟩
      | Ok n1 =>
        obtain ⟨hn1, hloc1, hntSrc⟩ := hok1 n1 rfl
        have hlm1 : Layered.Nbe.LevelMapFlatOK inp1.t.u := fun fm hfm =>
          hp.levelMap fm (hmeta.mapFlat.symm.trans (hmeta1.mapFlat.symm.trans hfm))
        have henv1 : inp1.env = inp.env := by rw [hsh1]
        have hrows1 : EnvRows inp1.env rowMap := by rw [henv1]; exact hrows
        have hhandles1 : EnvHandlesIn inp1.t rowMap := fun n d hr =>
          declHandlesIn_of_prefix (hhandles n d hr) ht ht1 hpre1
        refine TwinPhys.bind
          (Q := fun w => inductive.Nested.replace_ctors n1 inp1 = .ok w ∧
            w.2.2 = { inp1 with t := w.2.2.t } ∧ TermsPhysOK w.2.2.t ∧
            TermsPrefix inp1.t w.2.2.t ∧ TermsMetaKept inp1.t w.2.2.t ∧ NestedTermsWF w.2.1 w.2.2.t)
          (TwinPhys.ofBody fun qR w mid rcRun leg => by
            have hrc := inductive_nested_replace_ctors_src ⟨ht1.store.terms.store, ht1.levels.mem⟩ hlm1
              (by rw [henv1]; exact hnamesWF) (by rw [henv1]; exact hkeysBase)
              (fun fm hfm => hintern fm (by rw [← henv1]; exact hfm))
              (fun fm hfm => hdeclMap fm (by rw [← henv1]; exact hfm))
              (by rw [henv1]; exact hnameMap) leg rcRun
            obtain ⟨_, cut⟩ := body_prefix _ _ rcRun
            obtain ⟨hsh2, ht2, hpre2, hmeta2, hn2, _⟩ :=
              nested_replace_ctors_terms_frame ht1 hrows1 hhandles1 hn1 hloc1 hrc
            exact ⟨⟨hrc, hsh2, ht2, hpre2, hmeta2, hn2⟩, allReplies_suffix (cut ▸ leg)⟩) fun w => ?_
        rcases w with ⟨rrc, n2, inp2⟩
        rintro ⟨hrcSrc, hsh2, ht2, hpre2, hmeta2, hn2⟩
        dsimp only at hsh2 ht2 hpre2 hmeta2 hn2
        have hsh12 : inp2 = { inp with t := inp2.t } := by rw [hsh2, hsh1]
        have hpre12 := hpre1.trans hpre2
        have hmeta12 := hmeta1.trans hmeta2
        cases rrc with
        | Err _ =>
          exact TwinPhys.lift fun z hz => by
            cases Result.ok_injective hz
            exact ⟨⟨hsh12, ht2, hpre12, hmeta12⟩, fun _ hc => by cases hc⟩
        | Ok _ =>
          refine TwinPhys.lift_bind fun it2 hit2 => ?_
          have hit2Rest : sliceRest it2 = n2.mapping.val := by
            unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter core.slice.Slice.iter at hit2
            cases Result.ok_injective hit2; rfl
          refine TwinPhys.bind
            (Q := fun s2 =>
              inductive.Nested.zero_rank_nested_family_loop0_loop0 k_all g_auxs us p_args it2 nstA inp2 knpA tmapA
                kiA kcA tc1 n2 (alloc.vec.Vec.with_capacity (U32 × U32) (alloc.vec.Vec.len n2.mapping)) = .ok s2 ∧
              match s2 with
              | Sum.inl p2 => p2.2.1 = { inp2 with t := p2.2.1.t } ∧ TermsPhysOK p2.2.1.t ∧
                  TermsPrefix inp2.t p2.2.1.t ∧ TermsMetaKept inp2.t p2.2.1.t
              | Sum.inr p2 => p2.2.1 = { inp2 with t := p2.2.1.t } ∧ TermsPhysOK p2.2.1.t ∧
                  TermsPrefix inp2.t p2.2.1.t ∧ TermsMetaKept inp2.t p2.2.1.t)
            (TwinPhys.ofBody fun qL w mid l00Run leg => by
              obtain ⟨hw, hl00Src, legW⟩ := zero_rank_nested_family_loop0_loop0_twin_frame hp hinp ht hmeta hpArgs
                hsh12 ht2 hpre12 hmeta12 hn2 (by rw [hit2Rest]; exact hn2.mapping) leg l00Run
              cases w with
              | inl _ => exact ⟨⟨hl00Src, hw⟩, legW⟩
              | inr _ => exact ⟨⟨hl00Src, hw⟩, legW⟩) fun s2 hs2 => ?_
          obtain ⟨hl00Src, hs2⟩ := hs2
          cases s2 with
          | inl p2 =>
            exact TwinPhys.lift fun z hz => by
              cases Result.ok_injective hz
              refine ⟨⟨by rw [hs2.1, hsh12], hs2.2.1, hpre12.trans hs2.2.2.1, hmeta12.trans hs2.2.2.2⟩, fun v hv => ?_⟩
              cases core.result.Result.Ok.inj hv
              rcases p2 with ⟨v1, input3, target_map1⟩
              rw [inductive.Nested.zero_rank_nested_family_loop0.eq_def]
              simp only [hx, htc, hvSkip, hntSrc, hrcSrc, hit2, hl00Src, bind_ok, Aeneas.Std.uncurry_apply_pair]
          | inr p2 =>
            exact TwinPhys.lift fun z hz => by
              cases Result.ok_injective hz
              refine ⟨⟨by rw [hs2.1, hsh12], hs2.2.1, hpre12.trans hs2.2.2.1, hmeta12.trans hs2.2.2.2⟩, fun v hv => ?_⟩
              rcases p2 with ⟨r2p, i2p, t2p⟩
              dsimp only at hv; subst hv
              rw [inductive.Nested.zero_rank_nested_family_loop0.eq_def]
              simp only [hx, htc, hvSkip, hntSrc, hrcSrc, hit2, hl00Src, bind_ok, Aeneas.Std.uncurry_apply_pair]
    | some j =>
      refine TwinPhys.bind (Q := fun rG => env.Environment.get inp.env j = .ok rG)
        (TwinPhys.ofBody fun qG w mid gRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ gRun
          exact ⟨env.Environment.get_src hdeclMap hnamesWF leg gRun, allReplies_suffix (cut ▸ leg)⟩) fun rG hrG => ?_
      cases rG with
      | Err _ =>
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          exact ⟨⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩, fun _ hc => by cases hc⟩
      | Ok val =>
        refine TwinPhys.lift_bind fun jd hjd => ?_
        have hjdEq : jd = val := decl_clone_eq hjd
        subst jd
        have hvalIn : DeclHandlesIn inp.t val := env_get_ok_handles hrows hhandles hrG
        cases hvk : val.kind with
        | Inductive pA idxA csA bA b1A i3A v1A i4A i5A =>
          refine TwinPhys.lift_bind fun csC hcsC => ?_
          refine TwinPhys.bind
            (Q := fun sL =>
              inductive.Nested.zero_rank_nested_family_loop0_loop1 k_all { start := 0#usize, «end» := alloc.vec.Vec.len csC }
                nstA inp knpA tmapA kiA kcA j it1 j val.name val.params val.ty pA idxA csA bA b1A i3A v1A i4A i5A
                val.unsafe_ val.partial val.identity pA idxA csC = .ok sL ∧
              Sum.elim (fun p => p.1 = inp ∧ (∀ i ∈ p.2.1.val, IndHandlesIn inp.t i) ∧ (∀ c ∈ p.2.2.val, CtorHandlesIn inp.t c))
                (fun p => p.2 = inp) sL)
            (TwinPhys.ofBody fun qL w mid l01Run leg => by
              have hvalEq : val = env.Decl.mk val.name val.params val.ty
                  (env.Kind.Inductive pA idxA csA bA b1A i3A v1A i4A i5A) val.unsafe_ val.partial val.identity := by
                cases val; dsimp only at hvk; rw [hvk]
              obtain ⟨hpost, hl01Src, legL⟩ := zero_rank_nested_family_loop0_loop1_twin_frame hdeclMap hnamesWF hrows hhandles
                (hvalEq ▸ hvalIn) hkiA hkcA leg l01Run
              exact ⟨⟨hl01Src, hpost⟩, legL⟩) fun sL hsL => ?_
          obtain ⟨hl01Src, hsL⟩ := hsL
          cases sL with
          | inr pR =>
            exact TwinPhys.lift fun z hz => by
              cases Result.ok_injective hz; rw [hsL]
              refine ⟨⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩, fun v hv => ?_⟩
              rcases pR with ⟨rRp, iRp⟩
              dsimp only at hv hsL; subst hv; subst hsL
              rw [inductive.Nested.zero_rank_nested_family_loop0.eq_def]
              simp only [hx, hrG, hjd, hvk, hcsC, hl01Src, bind_ok, Aeneas.Std.uncurry_apply_pair]
          | inl tL =>
            refine TwinPhys.call fun qN w mid hspec leg => by
              obtain ⟨⟨hpost, hrecSrc⟩, legN⟩ := hspec rfl rfl rfl rfl hsL.1 hsL.2.1 hsL.2.2 leg
              refine ⟨⟨hpost, fun v hv => ?_⟩, legN⟩
              rw [inductive.Nested.zero_rank_nested_family_loop0.eq_def]
              simp only [hx, hrG, hjd, hvk, hcsC, hl01Src, bind_ok, Aeneas.Std.uncurry_apply_pair]
              exact hrecSrc v hv
        | _ =>
          exact TwinPhys.lift fun z hz => by
            obtain ⟨_, _, hz⟩ := bind_eq_ok hz
            cases Result.ok_injective hz
            exact ⟨⟨rfl, ht, Layered.Check.TermsPrefix.refl _, TermsMetaKept.refl _⟩, fun _ hc => by cases hc⟩
  refine ⟨hmain.1.1.1, hmain.1.1.2.1, hmain.1.1.2.2.1, hmain.1.1.2.2.2, fun v hv => ?_, hmain.2⟩
  unfold inductive.Nested.zero_rank_nested_family
  exact EvalPollSim.bind_ok_of hit0 (hmain.1.2 v hv)

private theorem zero_rank_ordinary_family_src {nst : inductive.Nested} {inp : parse.Input}
    {k_np : Usize} {k_all g_auxs : Slice U32}
    {res : core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hdeclMap : ∀ fm, (alloc.sync.Arc.deref inp.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnamesWF : ArenaWF inp.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.zero_rank_ordinary_family nst inp k_np k_all g_auxs).eval
      (Twin.Body.Kernel.inductive.Nested.zero_rank_ordinary_family nst inp k_np k_all g_auxs).entry q =
        .ok (res, rest)) :
    inductive.Nested.zero_rank_ordinary_family nst inp k_np k_all g_auxs = .ok res := by
  have hinner : ∀ (it : alloc.vec.into_iter.IntoIter U32) (tys : alloc.vec.Vec U32) (q0 q1 : Cursor pureSignature)
      (r0 : Sum (parse.Input × alloc.vec.Vec U32)
        (core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
          (error_ast.Error error.Diagnostic))),
      AllReplies (LegalReply pureClosures own) q0 →
      (Twin.Body.Kernel.inductive.Nested.zero_rank_ordinary_family_loop0_loop0 it inp tys).eval
        (Twin.Body.Kernel.inductive.Nested.zero_rank_ordinary_family_loop0_loop0 it inp tys).entry q0 = .ok (r0, q1) →
      (Sum.elim (fun p => p.1 = inp) (fun _ => True) r0) ∧
      inductive.Nested.zero_rank_ordinary_family_loop0_loop0 it inp tys = .ok r0 ∧
      AllReplies (LegalReply pureClosures own) q1 := by
    intro it tys q0 q1 r0 leg0 run0
    rw [Twin.Body.Kernel.inductive.Nested.zero_rank_ordinary_family_loop0_loop0.eq_body] at run0
    let spec (_ : Unit) (p : alloc.vec.into_iter.IntoIter U32 × parse.Input × alloc.vec.Vec U32)
        (start : Cursor pureSignature)
        (val : Sum (parse.Input × alloc.vec.Vec U32)
          (core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
            (error_ast.Error error.Diagnostic)))
        (finish : Cursor pureSignature) : Prop :=
      p.2.1 = inp →
      TwinPhys own (fun v => Sum.elim (fun x => x.1 = inp) (fun _ => True) v ∧
        inductive.Nested.zero_rank_ordinary_family_loop0_loop0 p.1 p.2.1 p.2.2 = .ok v) start val finish
    have h := Body.mutual_spec (spec := spec) _ ?_ () (it, inp, tys) q0 r0 q1 run0 rfl leg0
    · exact ⟨h.1.1, h.1.2, h.2⟩
    intro _ ⟨itA, ipA, tysA⟩ calls hcalls start value finish lrun hipA
    dsimp only at hipA; subst ipA
    refine (?_ : MBodySpec spec (TwinPhys own fun v => Sum.elim (fun x => x.1 = inp) (fun _ => True) v ∧
      inductive.Nested.zero_rank_ordinary_family_loop0_loop0 itA inp tysA = .ok v) _) calls hcalls start value finish lrun
    refine TwinPhys.lift_bind fun x hx => ?_
    rcases x with ⟨_ | cn, it1⟩
    · exact TwinPhys.lift fun z hz => by
        cases Result.ok_injective hz
        exact ⟨rfl, by rw [inductive.Nested.zero_rank_ordinary_family_loop0_loop0.eq_def]; simp only [hx, bind_ok, Aeneas.Std.uncurry_apply_pair]⟩
    · refine TwinPhys.bind (Q := fun rG => env.Environment.get inp.env cn = .ok rG)
        (TwinPhys.ofBody fun _ w _ gRun leg => by
          obtain ⟨_, cut⟩ := body_prefix _ _ gRun
          exact ⟨env.Environment.get_src hdeclMap hnamesWF leg gRun, allReplies_suffix (cut ▸ leg)⟩) fun rG hrG => ?_
      cases rG with
      | Err _ =>
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          exact ⟨trivial, by rw [inductive.Nested.zero_rank_ordinary_family_loop0_loop0.eq_def]; simp only [hx, hrG, bind_ok, Aeneas.Std.uncurry_apply_pair]⟩
      | Ok val =>
        refine TwinPhys.lift_bind fun tys1 htys1 => ?_
        refine TwinPhys.call fun _ _ _ hspec leg => by
          obtain ⟨⟨h1, h2⟩, leg1⟩ := hspec rfl leg
          exact ⟨⟨h1, by rw [inductive.Nested.zero_rank_ordinary_family_loop0_loop0.eq_def]; simp only [hx, hrG, htys1, bind_ok, Aeneas.Std.uncurry_apply_pair]; exact h2⟩, leg1⟩
  rw [Twin.Body.Kernel.inductive.Nested.zero_rank_ordinary_family.eq_body] at run
  unfold inductive.Nested.zero_rank_ordinary_family
  rw [Twin.Body.Kernel.inductive.Nested.zero_rank_ordinary_family_loop0.eq_body] at run
  let spec (_ : Unit)
      (p : Slice U32 × Slice U32 × core.ops.range.Range Usize × inductive.Nested × parse.Input × Usize ×
        alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
      (start : Cursor pureSignature)
      (val : core.result.Result (alloc.vec.Vec (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor))
        (error_ast.Error error.Diagnostic))
      (finish : Cursor pureSignature) : Prop :=
    p.2.2.2.2.1 = inp →
    TwinPhys own (fun v => inductive.Nested.zero_rank_ordinary_family_loop0 p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = .ok v) start val finish
  refine (Body.mutual_spec (spec := spec) _ ?_ ()
    (k_all, g_auxs, { start := 0#usize, «end» := Slice.len k_all }, nst, inp, k_np,
      alloc.vec.Vec.with_capacity (Usize × alloc.vec.Vec U32 × alloc.vec.Vec inductive.Ctor) (Slice.len k_all))
    q res rest run rfl legal).1
  intro _ ⟨kaA, gaA, itA, nstA, ipA, knpA, famA⟩ calls hcalls start value finish lrun hipA
  dsimp only at hipA; subst ipA
  refine (?_ : MBodySpec spec (TwinPhys own fun v =>
    inductive.Nested.zero_rank_ordinary_family_loop0 kaA gaA itA nstA inp knpA famA = .ok v) _)
    calls hcalls start value finish lrun
  refine TwinPhys.lift_bind fun x hx => ?_
  rcases x with ⟨_ | pos, it1⟩
  · exact TwinPhys.lift fun z hz => by
      cases Result.ok_injective hz
      rw [inductive.Nested.zero_rank_ordinary_family_loop0.eq_def]
      simp only [hx, bind_ok, Aeneas.Std.uncurry_apply_pair]
  · refine TwinPhys.lift_bind fun j hj => ?_
    refine TwinPhys.lift_bind fun bAux hbAux => ?_
    refine TwinPhys.bind (Q := fun rG => env.Environment.get inp.env j = .ok rG)
      (TwinPhys.ofBody fun _ w _ gRun leg => by
        obtain ⟨_, cut⟩ := body_prefix _ _ gRun
        exact ⟨env.Environment.get_src hdeclMap hnamesWF leg gRun, allReplies_suffix (cut ▸ leg)⟩) fun rG hrG => ?_
    cases rG with
    | Err _ =>
      exact TwinPhys.lift fun z hz => by
        cases Result.ok_injective hz
        rw [inductive.Nested.zero_rank_ordinary_family_loop0.eq_def]
        simp only [hx, hj, hbAux, hrG, bind_ok, Aeneas.Std.uncurry_apply_pair]
    | Ok val =>
      refine TwinPhys.lift_bind fun jd hjd => ?_
      cases hvk : jd.kind with
      | Inductive _ _ cs _ _ _ _ _ _ =>
        refine TwinPhys.lift_bind fun it2 hit2 => ?_
        refine TwinPhys.bind
          (Q := fun s => Sum.elim (fun p => p.1 = inp) (fun _ => True) s ∧
            inductive.Nested.zero_rank_ordinary_family_loop0_loop0 it2 inp
              (alloc.vec.Vec.with_capacity U32 (alloc.vec.Vec.len cs)) = .ok s)
          (TwinPhys.ofBody fun _ w _ iRun leg => by
            obtain ⟨h1, h2, leg1⟩ := hinner _ _ _ _ _ leg iRun
            exact ⟨⟨h1, h2⟩, leg1⟩) fun s hs => ?_
        obtain ⟨hsEq, hsSrc⟩ := hs
        cases s with
        | inr r1 =>
          exact TwinPhys.lift fun z hz => by
            cases Result.ok_injective hz
            rw [inductive.Nested.zero_rank_ordinary_family_loop0.eq_def]
            simp only [hx, hj, hbAux, hrG, hjd, hvk, hit2, hsSrc, bind_ok, Aeneas.Std.uncurry_apply_pair]
        | inl p =>
          rcases p with ⟨i1, tmplTys1⟩
          subst hsEq
          refine TwinPhys.lift_bind fun bCtors hbCtors => ?_
          refine TwinPhys.lift_bind fun fam1 hfam1 => ?_
          refine TwinPhys.call fun _ _ _ hspec leg => by
            obtain ⟨hrec, leg1⟩ := hspec rfl leg
            refine ⟨?_, leg1⟩
            rw [inductive.Nested.zero_rank_ordinary_family_loop0.eq_def]
            simp only [hx, hj, hbAux, hrG, hjd, hvk, hit2, hsSrc, hbCtors, hfam1, bind_ok, Aeneas.Std.uncurry_apply_pair]
            exact hrec
      | _ =>
        exact TwinPhys.lift fun z hz => by
          obtain ⟨e, he, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz
          rw [inductive.Nested.zero_rank_ordinary_family_loop0.eq_def]
          simp only [hx, hj, hbAux, hrG, hjd, hvk, he, bind_ok, Aeneas.Std.uncurry_apply_pair]

private theorem check_zero_rank_loop_src {s₀ s i1 : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {ds : List env.Decl} {checks : nbe.Store}
    {nst n1 : inductive.Nested} {result : U32} {hasNC : Bool}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_zero_rank_loop nst s result 0#usize).eval
      (Twin.Body.Kernel.inductive.Nested.check_zero_rank_loop nst s result 0#usize).entry q =
        .ok ((n1, i1, hasNC), rest)) :
    nst = n1 ∧ s = i1 ∧
      inductive.Nested.check_zero_rank_loop nst s result 0#usize = .ok (n1, i1, hasNC) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.Nested.check_zero_rank_loop.eq_body] at run
  let spec (_ : Unit) (p : inductive.Nested × parse.Input × U32 × Usize) (start : Cursor pureSignature)
      (val : inductive.Nested × parse.Input × Bool) (finish : Cursor pureSignature) : Prop :=
    p.2.1 = s →
    TwinPhys own (fun o => (o.1 = p.1 ∧ o.2.1 = p.2.1) ∧
      inductive.Nested.check_zero_rank_loop p.1 p.2.1 p.2.2.1 p.2.2.2 = .ok o) start val finish
  have h := Body.mutual_spec (spec := spec) _ ?_ () (nst, s, result, 0#usize) q (n1, i1, hasNC) rest run rfl legal
  · exact ⟨h.1.1.1.symm, h.1.1.2.symm, h.1.2, h.2⟩
  · intro _ ⟨n0, ip0, res0, g0⟩ calls hcalls start value finish lrun hip0
    dsimp only at hip0; subst ip0
    refine (?_ : MBodySpec spec (TwinPhys own fun o => (o.1 = n0 ∧ o.2.1 = s) ∧
      inductive.Nested.check_zero_rank_loop n0 s res0 g0 = .ok o) _) calls hcalls start value finish lrun
    refine TwinPhys.bind
      (Q := fun s0 =>
        match s0 with
        | Sum.inl b => inductive.Nested.check_zero_rank_loop n0 s res0 g0 = .ok (n0, s, b)
        | Sum.inr t => (t.1 = n0 ∧ t.2.1 = s) ∧
            ∀ o, inductive.Nested.check_zero_rank_loop t.1 t.2.1 t.2.2.1 t.2.2.2 = .ok o →
              inductive.Nested.check_zero_rank_loop n0 s res0 g0 = .ok o) ?_ fun s0 hs0 => ?_
    · by_cases hlt : g0 < alloc.vec.Vec.len n0.groups
      · dsimp only; rw [dite_eq_left hlt]
        refine TwinPhys.lift_bind fun i2 hi2 => TwinPhys.lift_bind fun pr hpr => ?_
        rcases pr with ⟨_, occ⟩
        refine TwinPhys.bind (Q := fun sp => term.Terms.spine s.t occ = .ok sp)
          (TwinPhys.ofBody fun _ w _ spRun leg => by
            obtain ⟨_, c⟩ := body_prefix _ _ spRun
            exact ⟨term.Terms.spine_src hstage.store.terms.store.terms.store.packed.base
              hstage.store.terms.store.terms.store.extra.base leg spRun, allReplies_suffix (c ▸ leg)⟩) fun sp hsp => ?_
        rcases sp with ⟨head, _⟩
        refine TwinPhys.lift_bind fun s1 hs1 => ?_
        refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node s1 head = .ok nv)
          (TwinPhys.ofBody fun _ w _ vRun leg => by
            obtain ⟨_, c⟩ := body_prefix _ _ vRun
            change Result.ok s.t.scope = Result.ok s1 at hs1
            cases Result.ok_injective hs1
            exact ⟨scope_backend.Storage.view_node_src hstage.store.terms.store.terms.store.packed
              hstage.store.terms.store.terms.store.extra leg vRun, allReplies_suffix (c ▸ leg)⟩) fun nv hnv => ?_
        refine TwinPhys.bind
          (Q := fun s2 =>
            match s2 with
            | Sum.inl _ => ∀ g1, lift (Std.Usize.wrapping_add g0 1#usize) = .ok g1 →
                ∀ o, inductive.Nested.check_zero_rank_loop n0 s res0 g1 = .ok o →
                  inductive.Nested.check_zero_rank_loop n0 s res0 g0 = .ok o
            | Sum.inr b => inductive.Nested.check_zero_rank_loop n0 s res0 g0 = .ok (n0, s, b)) ?_ fun s2 hs2 => ?_
        · cases nv with
          | Const c _ =>
            refine TwinPhys.lift_bind fun m hm => ?_
            refine TwinPhys.bind
              (Q := fun o => storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
                PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m c = .ok o)
              (TwinPhys.ofBody fun _ w _ gRun leg => by
                obtain ⟨_, cut⟩ := body_prefix _ _ gRun
                change Result.ok (alloc.sync.Arc.deref s.env.decls) = Result.ok m at hm
                cases Result.ok_injective hm
                exact ⟨Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl
                  hstage.store.declMap leg gRun, allReplies_suffix (cut ▸ leg)⟩) fun o ho => ?_
            exact TwinPhys.lift fun z hz => by
              cases o with
              | none =>
                obtain ⟨s3, hs3, hz⟩ := bind_eq_ok hz
                cases Result.ok_injective hs3
                cases Result.ok_injective hz
                intro g1 hg1 o' ho'
                rw [inductive.Nested.check_zero_rank_loop.eq_def]
                simp only [hlt, ite_true, hi2, hpr, hsp, hs1, hnv, hm, ho, hg1, bind_ok,
                  Aeneas.Std.uncurry_apply_pair]
                exact ho'
              | some d =>
                obtain ⟨s3, hs3, hz⟩ := bind_eq_ok hz
                obtain ⟨d1, hd1, hs3⟩ := bind_eq_ok hs3
                obtain ⟨b, hb, hs3⟩ := bind_eq_ok hs3
                cases b with
                | false =>
                  cases Result.ok_injective hs3
                  cases Result.ok_injective hz
                  intro g1 hg1 o' ho'
                  rw [inductive.Nested.check_zero_rank_loop.eq_def]
                  simp only [hlt, ite_true, hi2, hpr, hsp, hs1, hnv, hm, ho, hd1, hb, hg1,
                    Bool.false_eq_true, ite_false, bind_ok, Aeneas.Std.uncurry_apply_pair]
                  exact ho'
                | true =>
                  cases Result.ok_injective hs3
                  cases Result.ok_injective hz
                  rw [inductive.Nested.check_zero_rank_loop.eq_def]
                  simp only [hlt, ite_true, hi2, hpr, hsp, hs1, hnv, hm, ho, hd1, hb,
                    ite_true, bind_ok, Aeneas.Std.uncurry_apply_pair]
          | _ =>
            exact TwinPhys.lift fun z hz => by
              cases Result.ok_injective hz
              intro g1 hg1 o' ho'
              rw [inductive.Nested.check_zero_rank_loop.eq_def]
              simp only [hlt, ite_true, hi2, hpr, hsp, hs1, hnv, hg1, bind_ok,
                Aeneas.Std.uncurry_apply_pair]
              exact ho'
        · cases s2 with
          | inl _ =>
            exact TwinPhys.lift fun z hz => by
              obtain ⟨g1, hg1, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz
              exact ⟨⟨rfl, rfl⟩, hs2 g1 hg1⟩
          | inr _ =>
            exact TwinPhys.lift fun z hz => by
              cases Result.ok_injective hz
              exact hs2
      · dsimp only; rw [dite_eq_right hlt]
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          rw [inductive.Nested.check_zero_rank_loop.eq_def]
          simp only [hlt, ite_false, bind_ok]
    · cases s0 with
      | inl _ =>
        exact TwinPhys.lift fun z hz => by
          cases Result.ok_injective hz
          exact ⟨⟨rfl, rfl⟩, hs0⟩
      | inr t =>
        obtain ⟨⟨h1, h2⟩, hstep⟩ := hs0
        refine TwinPhys.call fun qA w mid hspec leg => by
          obtain ⟨⟨⟨h3, h4⟩, hrecSrc⟩, legA⟩ := hspec h2 leg
          exact ⟨⟨⟨h3.trans h1, h4.trans h2⟩, hstep _ hrecSrc⟩, legA⟩

private theorem check_zero_rank_inner_twin_core {s₀ s input1 : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {ds : List env.Decl} {checks : nbe.Store}
    {nst : inductive.Nested}
    {resIn : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (hnst : NestedTermsWF nst s.t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (inRun : (Twin.Body.Kernel.inductive.Nested.check_zero_rank_inner nst s).eval
      (Twin.Body.Kernel.inductive.Nested.check_zero_rank_inner nst s).entry q =
        .ok ((resIn, input1), rest)) :
    ((input1 = { s with t := input1.t } ∧ TermsPhysOK input1.t ∧
          TermsPrefix s.t input1.t ∧ TermsMetaKept s.t input1.t) ∧
        (resIn = core.result.Result.Ok () →
          inductive.Nested.check_zero_rank_inner nst s = .ok (core.result.Result.Ok (), input1))) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  rw [Twin.Body.Kernel.inductive.Nested.check_zero_rank_inner.eq_body] at inRun
  obtain ⟨go0, hgo0, inRun⟩ := body_bind_lift_ok inRun
  obtain ⟨go1, hgo1, inRun⟩ := body_bind_lift_ok inRun
  obtain ⟨ed0, hed0, inRun⟩ := body_bind_lift_ok inRun
  rw [Twin.Body.Kernel.inductive.Nested.check_zero_rank_inner_loop1.eq_body] at inRun
  let spec (_ : Unit)
      (p : core.ops.range.Range Usize × inductive.Nested × parse.Input × Usize ×
        std.collections.hash.map.HashMap U32 Usize rustc_hash.FxBuildHasher alloc.alloc.Global ×
        std.collections.hash.set.HashSet (Usize × Usize) rustc_hash.FxBuildHasher alloc.alloc.Global)
      (start : Cursor pureSignature)
      (val : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)
      (finish : Cursor pureSignature) : Prop :=
    p.2.1 = nst → p.2.2.1 = { s with t := p.2.2.1.t } →
    TermsPhysOK p.2.2.1.t → TermsPrefix s.t p.2.2.1.t → TermsMetaKept s.t p.2.2.1.t →
    TwinPhys own (fun o =>
      (o.2 = { s with t := o.2.t } ∧ TermsPhysOK o.2.t ∧
        TermsPrefix s.t o.2.t ∧ TermsMetaKept s.t o.2.t) ∧
      (o.1 = core.result.Result.Ok () → inductive.Nested.check_zero_rank_inner_loop1 p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2 = .ok (core.result.Result.Ok (), o.2))) start val finish
  have hmain := Body.mutual_spec (spec := spec) _ ?_ ()
    ({ start := 0#usize, «end» := alloc.vec.Vec.len nst.groups }, nst, s, alloc.vec.Vec.len nst.groups, go1, ed0)
    _ (resIn, input1) rest inRun
    rfl rfl hstage.store.terms (Layered.Check.TermsPrefix.refl _) (TermsMetaKept.refl _) legal
  · refine ⟨⟨hmain.1.1, fun hok => ?_⟩, hmain.2⟩
    unfold inductive.Nested.check_zero_rank_inner
    exact EvalPollSim.bind_ok_of hgo0 (EvalPollSim.bind_ok_of hgo1 (EvalPollSim.bind_ok_of hed0 (hmain.1.2 hok)))
  intro _ ⟨itA, nA, ipA, ngA, goA, edA⟩ calls hcalls start value finish lrun hnA hipA htA hpreA hmetaA
  refine (?_ : MBodySpec spec (TwinPhys own fun o =>
    (o.2 = { s with t := o.2.t } ∧ TermsPhysOK o.2.t ∧
      TermsPrefix s.t o.2.t ∧ TermsMetaKept s.t o.2.t) ∧
    (o.1 = core.result.Result.Ok () → inductive.Nested.check_zero_rank_inner_loop1 itA nA ipA ngA goA edA =
      .ok (core.result.Result.Ok (), o.2))) _)
    calls hcalls start value finish lrun
  dsimp only at hnA hipA htA hpreA hmetaA
  subst nA
  have henvA : ipA.env = s.env := by rw [hipA]
  have hdeclMapA : ∀ fm, (alloc.sync.Arc.deref ipA.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries :=
    fun fm hfm => hstage.store.declMap fm (henvA ▸ hfm)
  have hnamesA : ArenaWF ipA.env.names := henvA.symm ▸ hstage.store.keys.tables.1
  refine TwinPhys.lift_bind fun x hx => ?_
  rcases x with ⟨oG, it1⟩
  cases oG with
  | none =>
    exact TwinPhys.lift fun z hz => by
      obtain ⟨rZ, hrZ, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz
      refine ⟨⟨hipA, htA, hpreA, hmetaA⟩, fun hok => ?_⟩
      dsimp only at hok; rw [hok] at hrZ
      rw [inductive.Nested.check_zero_rank_inner_loop1.eq_def]
      simp only [hx, hrZ, bind_ok, Aeneas.Std.uncurry_apply_pair]
  | some gIdx =>
    refine TwinPhys.lift_bind fun mIdx hmIdx => ?_
    refine TwinPhys.lift_bind fun pair hpair => ?_
    rcases pair with ⟨auxM, occM⟩
    have hoccMem : (auxM, occM) ∈ nst.mapping.val := by
      unfold alloc.vec.Vec.index core.slice.index.SliceIndexUsizeSlice at hpair
      dsimp only at hpair
      exact slice_index_usize_mem hpair
    have hoccBound : occM.val < termLen ipA.t.scope :=
      (hnst.mapping _ hoccMem).trans_le (termLen_le_of_prefix hstage.store.terms.store.terms.store htA.store.terms.store hpreA)
    refine TwinPhys.bind (Q := fun w => term.Terms.spine ipA.t occM = .ok w)
      (TwinPhys.ofBody fun _ w _ spRun leg => by
        obtain ⟨_, c⟩ := body_prefix _ _ spRun
        exact ⟨term.Terms.spine_src htA.store.terms.store.packed.base htA.store.terms.store.extra.base leg spRun,
          allReplies_suffix (c ▸ leg)⟩) fun w hsp => ?_
    rcases w with ⟨head, pArgsBuf⟩
    refine TwinPhys.lift_bind fun pSlice hpSlice => ?_
    refine TwinPhys.lift_bind fun pArgs hpArgs => ?_
    have hpArgsBound : ∀ p ∈ pArgs.val, p.val < termLen ipA.t.scope := by
      obtain ⟨raw, hraw⟩ := htA.store.terms.decodes occM hoccBound
      obtain ⟨hArgsOK, _, hargsB⟩ :=
        terms_spine_spec htA.store.terms.store.packed htA.store.terms.store.extra hraw hsp
      have h1 := slice_to_vec_id (inst := core.clone.CloneU32) (fun _ => rfl) hpArgs
      rw [h1]
      intro p hp'
      have hpIn : p ∈ argsVal pArgsBuf := by
        rw [← args_as_slice hArgsOK hpSlice]; exact hp'
      have hmem : ∀ xs ys, List.Forall₂ (RawTermDenotes (termCell ipA.t.scope)) xs ys →
          ∀ x ∈ xs, x.val < termLen ipA.t.scope := by
        intro xs ys h2
        induction h2 with
        | nil => intro _ hm; cases hm
        | @cons a b xs' ys' hab _ ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · obtain ⟨_, hc⟩ := rawTermDenotes_cell hab
            obtain ⟨_, hp⟩ := termCell_packed hc
            exact htA.store.terms.store.packed.some_lt hp
          · exact ih x htl
      exact hmem _ _ hargsB p hpIn
    refine TwinPhys.lift_bind fun s1 hs1 => ?_
    refine TwinPhys.bind (Q := fun nv => scope_backend.Storage.view_node s1 head = .ok nv)
      (TwinPhys.ofBody fun _ w _ vRun leg => by
        obtain ⟨_, c⟩ := body_prefix _ _ vRun
        change Result.ok ipA.t.scope = Result.ok s1 at hs1
        cases Result.ok_injective hs1
        exact ⟨scope_backend.Storage.view_node_src htA.store.terms.store.packed htA.store.terms.store.extra leg vRun,
          allReplies_suffix (c ▸ leg)⟩) fun nv hnv => ?_
    cases nv with
    | Const container empty =>
      refine TwinPhys.bind
        (Q := fun us =>
          (if empty then Result.ok (alloc.vec.Vec.new U32)
          else do
            let s2 ← term.Terms.Insts.CoreOpsDerefDerefStorage.deref ipA.t
            let sv ← scope_backend.Storage.const_universe_args s2 head
            let s3 ← smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref (ArrayT4.Insts.SmallvecArray U32) sv
            alloc.slice.Slice.to_vec core.clone.CloneU32 s3) = .ok us) ?_ fun us hus => ?_
      · cases empty with
        | true => exact TwinPhys.lift fun z hz => by cases Result.ok_injective hz; rfl
        | false =>
          refine TwinPhys.lift_bind fun s2 hs2 =>
            TwinPhys.bind (Q := fun sv => scope_backend.Storage.const_universe_args s2 head = .ok sv)
              (TwinPhys.ofBody fun _ w _ cRun leg => by
                obtain ⟨_, c⟩ := body_prefix _ _ cRun
                change Result.ok ipA.t.scope = Result.ok s2 at hs2
                cases Result.ok_injective hs2
                exact ⟨scope_backend.Storage.const_universe_args_src htA.store.terms.store.packed
                  htA.store.terms.store.level_args leg cRun, allReplies_suffix (c ▸ leg)⟩) fun sv hsv =>
            TwinPhys.lift fun z hz => EvalPollSim.bind_ok_of hs2 (EvalPollSim.bind_ok_of hsv hz)
      · refine TwinPhys.bind (Q := fun rG => env.Environment.get ipA.env container = .ok rG)
          (TwinPhys.ofBody fun _ w _ gRun leg => by
            obtain ⟨_, c⟩ := body_prefix _ _ gRun
            exact ⟨env.Environment.get_src hdeclMapA hnamesA leg gRun, allReplies_suffix (c ▸ leg)⟩) fun rG hrG => ?_
        cases rG with
        | Err _ =>
          exact TwinPhys.lift fun z hz => by
            cases Result.ok_injective hz
            exact ⟨⟨hipA, htA, hpreA, hmetaA⟩, fun hc => by cases hc⟩
        | Ok val =>
          refine TwinPhys.lift_bind fun cd hcd => ?_
          cases hcdk : cd.kind with
          | Inductive k_np _ _ _ _ k_nested k_all _ _ =>
            dsimp only
            by_cases hlt : alloc.vec.Vec.len pArgs < k_np
            · rw [dite_eq_left hlt]
              exact TwinPhys.lift fun z hz => by
                obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz
                exact ⟨⟨hipA, htA, hpreA, hmetaA⟩, fun hc => by cases hc⟩
            · rw [dite_eq_right hlt]
              refine TwinPhys.lift_bind fun tm0 htm0 => TwinPhys.lift_bind fun prG hprG => ?_
              rcases prG with ⟨gAuxs1, tmap1⟩
              have hus' := hus
              simp only [hs1, bind_ok] at hus'
              refine TwinPhys.bind
                (Q := fun s2 =>
                  match s2 with
                  | Sum.inl (ipB, tmB, famB) =>
                      (ipB = { s with t := ipB.t } ∧ TermsPhysOK ipB.t ∧
                        TermsPrefix s.t ipB.t ∧ TermsMetaKept s.t ipB.t) ∧
                      ∀ ed1, inductive.zero_rank_scan_family ipB.t nst.np gIdx famB.deref tmB goA edA =
                          .ok (core.result.Result.Ok (), ed1) →
                        ∀ out, inductive.Nested.check_zero_rank_inner_loop1 it1 nst ipB ngA goA ed1 =
                            .ok (core.result.Result.Ok (), out) →
                          inductive.Nested.check_zero_rank_inner_loop1 itA nst ipA ngA goA edA =
                            .ok (core.result.Result.Ok (), out)
                  | Sum.inr (rErr, ipB) =>
                      (ipB = { s with t := ipB.t } ∧ TermsPhysOK ipB.t ∧
                        TermsPrefix s.t ipB.t ∧ TermsMetaKept s.t ipB.t) ∧
                      rErr ≠ core.result.Result.Ok ())
                ?_ fun s2 hs2 => ?_
              · by_cases hzero : k_nested = 0#usize
                · rw [dite_eq_left hzero]
                  refine TwinPhys.bind
                    (Q := fun ro => inductive.Nested.zero_rank_ordinary_family nst ipA k_np k_all.deref gAuxs1.deref = .ok ro)
                    (TwinPhys.ofBody fun _ w _ oRun leg => by
                      obtain ⟨_, c⟩ := body_prefix _ _ oRun
                      exact ⟨zero_rank_ordinary_family_src hdeclMapA hnamesA leg oRun, allReplies_suffix (c ▸ leg)⟩) fun ro hro => ?_
                  cases ro with
                  | Err _ =>
                    exact TwinPhys.lift fun z hz => by
                      cases Result.ok_injective hz
                      exact ⟨⟨hipA, htA, hpreA, hmetaA⟩, fun hc => by cases hc⟩
                  | Ok val1 =>
                    exact TwinPhys.lift fun z hz => by
                      cases Result.ok_injective hz
                      refine ⟨⟨hipA, htA, hpreA, hmetaA⟩, fun ed1 hsc out hrec => ?_⟩
                      rw [inductive.Nested.check_zero_rank_inner_loop1.eq_def]
                      simp only [hx, hmIdx, hpair, hsp, hpSlice, hpArgs, hs1, hnv, hus', hrG, hcd, hcdk,
                        hlt, ite_false, htm0, hprG, hzero, ite_true, hro, hsc, bind_ok,
                        Aeneas.Std.uncurry_apply_pair]
                      exact hrec
                · rw [dite_eq_right hzero]
                  refine TwinPhys.bind
                    (Q := fun w => (w.2.1 = { s with t := w.2.1.t } ∧ TermsPhysOK w.2.1.t ∧
                      TermsPrefix s.t w.2.1.t ∧ TermsMetaKept s.t w.2.1.t) ∧
                      (∀ val1, w.1 = core.result.Result.Ok val1 → inductive.Nested.zero_rank_nested_family nst ipA k_np
                        k_all.deref gAuxs1.deref us.deref pArgs.deref tmap1 =
                          .ok (core.result.Result.Ok val1, w.2.1, w.2.2)))
                    (TwinPhys.ofBody fun _ w _ nfRun leg => by
                      obtain ⟨hshN, htN, hpreN, hmetaN, hnfSrc, legN⟩ :=
                        zero_rank_nested_family_twin_terms_frame hstage.store hipA htA hpreA hmetaA
                          (fun p hp' => hpArgsBound p (by simpa [alloc.vec.Vec.deref] using hp')) leg nfRun
                      exact ⟨⟨⟨by rw [hshN, hipA], htN, hpreA.trans hpreN, hmetaA.trans hmetaN⟩, hnfSrc⟩, legN⟩) fun w hw => ?_
                  rcases w with ⟨rn, ipN, tmN⟩
                  cases rn with
                  | Err _ =>
                    exact TwinPhys.lift fun z hz => by
                      cases Result.ok_injective hz
                      exact ⟨hw.1, fun hc => by cases hc⟩
                  | Ok val1 =>
                    exact TwinPhys.lift fun z hz => by
                      cases Result.ok_injective hz
                      refine ⟨hw.1, fun ed1 hsc out hrec => ?_⟩
                      rw [inductive.Nested.check_zero_rank_inner_loop1.eq_def]
                      simp only [hx, hmIdx, hpair, hsp, hpSlice, hpArgs, hs1, hnv, hus', hrG, hcd, hcdk,
                        hlt, ite_false, htm0, hprG, hzero, hw.2 val1 rfl, hsc, bind_ok,
                        Aeneas.Std.uncurry_apply_pair]
                      exact hrec
              · cases s2 with
                | inr pR =>
                  exact TwinPhys.lift fun z hz => by
                    cases Result.ok_injective hz
                    exact ⟨hs2.1, fun hc => False.elim (hs2.2 hc)⟩
                | inl tL =>
                  rcases tL with ⟨ipB, tmB, famB⟩
                  obtain ⟨hs2Phys, hs2Step⟩ := hs2
                  refine TwinPhys.bind
                    (Q := fun w => inductive.zero_rank_scan_family ipB.t nst.np gIdx famB.deref tmB goA edA = .ok w)
                    (TwinPhys.ofBody fun _ w _ scRun leg => by
                      obtain ⟨_, c⟩ := body_prefix _ _ scRun
                      exact ⟨inductive.zero_rank_scan_family_src hs2Phys.2.1.store.terms.store.packed.base
                        hs2Phys.2.1.store.terms.store.extra.base leg scRun, allReplies_suffix (c ▸ leg)⟩) fun w hsc => ?_
                  rcases w with ⟨rSc, ed1⟩
                  cases rSc with
                  | Err _ =>
                    exact TwinPhys.lift fun z hz => by
                      cases Result.ok_injective hz
                      exact ⟨hs2Phys, fun hc => by cases hc⟩
                  | Ok _ =>
                    refine TwinPhys.call fun qN w mid hspec leg => by
                      obtain ⟨⟨hpost, hrecSrc⟩, legN⟩ := hspec rfl hs2Phys.1 hs2Phys.2.1 hs2Phys.2.2.1 hs2Phys.2.2.2 leg
                      exact ⟨⟨hpost, fun hok => hs2Step ed1 hsc _ (hrecSrc hok)⟩, legN⟩
          | _ =>
            exact TwinPhys.lift fun z hz => by
              obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz
              exact ⟨⟨hipA, htA, hpreA, hmetaA⟩, fun hc => by cases hc⟩
    | _ =>
      exact TwinPhys.lift fun z hz => by
        obtain ⟨_, _, hz⟩ := bind_eq_ok hz; cases Result.ok_injective hz
        exact ⟨⟨hipA, htA, hpreA, hmetaA⟩, fun hc => by cases hc⟩

private theorem nested_check_zero_rank_twin_core {s₀ s s' : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {ds : List env.Decl} {checks : nbe.Store}
    {nst : inductive.Nested} {result : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (hnst : NestedTermsWF nst s.t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_zero_rank nst s result).eval
      (Twin.Body.Kernel.inductive.Nested.check_zero_rank nst s result).entry q = .ok ((r, s'), rest)) :
    (ArenasExtend s s' ∧ BlockStageCore s₀ g rows ds s' checks) ∧
      (r = .Ok () → inductive.Nested.check_zero_rank nst s result = .ok (.Ok (), s')) := by
  rw [Twin.Body.Kernel.inductive.Nested.check_zero_rank.eq_body] at run
  obtain ⟨b, _, posRun, run⟩ := body_bind_ok run
  have hposSrc := term.Terms.positive_src hstage.store.terms.levels.mem legal posRun
  obtain ⟨_, prePos⟩ := body_prefix _ _ posRun
  have leg1 := allReplies_suffix (prePos ▸ legal)
  cases b with
  | true =>
    replace run := (body_dite_pos (rfl : true = true)).symm.trans run
    obtain ⟨hret, _⟩ := body_lift_ok run
    obtain ⟨hrEq, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    refine ⟨⟨ArenasExtend.refl _, hstage⟩, fun _ => ?_⟩
    unfold inductive.Nested.check_zero_rank
    rw [hposSrc, bind_ok, ite_eq_left rfl]
  | false =>
    replace run := (body_dite_neg (by decide : ¬ false = true)).symm.trans run
    obtain ⟨⟨n1, i1, hasNC⟩, midLp, lpRun, run⟩ := body_bind_ok run
    obtain ⟨hn1, hi1, hlpSrc, leg2⟩ := check_zero_rank_loop_src hstage leg1 lpRun
    subst n1; subst i1
    cases hasNC with
    | false =>
      replace run := (body_dite_neg (by decide : ¬ false = true)).symm.trans run
      obtain ⟨hret, _⟩ := body_lift_ok run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      refine ⟨⟨ArenasExtend.refl _, hstage⟩, fun _ => ?_⟩
      unfold inductive.Nested.check_zero_rank
      simp only [hposSrc, hlpSrc, Bool.false_eq_true, ite_false, bind_ok, Aeneas.Std.uncurry_apply_pair]
    | true =>
      replace run := (body_dite_pos (rfl : true = true)).symm.trans run
      obtain ⟨aNm, haNm, run⟩ := body_bind_lift_ok run
      obtain ⟨aLen, haLen, run⟩ := body_bind_lift_ok run
      obtain ⟨t_cp, hcp, run⟩ := body_bind_lift_ok run
      obtain ⟨⟨resIn, input1⟩, midIn, inRun, run⟩ := body_bind_ok run
      obtain ⟨tRew, _, rewRun, run⟩ := body_bind_ok run
      obtain ⟨hret, _⟩ := body_lift_ok run
      obtain ⟨hrEq, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      obtain ⟨⟨⟨hshIn, htIn, hpreIn, hmetaIn⟩, hinSrc⟩, legIn⟩ :=
        check_zero_rank_inner_twin_core hstage hnst leg2 inRun
      have hrew : term.Terms.rewind input1.t t_cp = .ok tRew :=
        term.Terms.rewind_src htIn.store.terms.store
          (fun fm hfm => hstage.store.levelMap fm (hmetaIn.mapFlat.symm.trans hfm)) legIn rewRun
      obtain ⟨_, _, hpreFwd, _, _, hgrowOut, _, hcoreOut, hpackOut⟩ :=
        zero_rank_rewind_restores_phys hstage.store hstage.arenas hcp htIn hpreIn hmetaIn hrew
      have htmLe := termLen_le_of_prefix hstage.store.terms.store.terms.store hcoreOut.terms.store.terms.store hpreFwd
      have hchkOut : StorePhysOK checks tRew.scope s.env.names :=
        ⟨hstage.checksPhys.termsIn.mono htmLe, hstage.checksPhys.names⟩
      have hshFinal : { input1 with t := tRew } = { s with t := tRew } := by rw [hshIn]
      refine ⟨?_, fun hok => ?_⟩
      · rw [hshFinal]
        exact ⟨hgrowOut, hstage.of_terms_growth hcoreOut hpackOut rfl hgrowOut hchkOut⟩
      · subst hrEq
        unfold inductive.Nested.check_zero_rank
        simp only [hposSrc, hlpSrc, haNm, haLen, hcp, hinSrc hok, hrew,
          Bool.false_eq_true, ite_false, ite_true, bind_ok, Aeneas.Std.uncurry_apply_pair]

/-- Twin polling physical frame for `inductive::Nested::check_zero_rank`: restores the
checkpointed term store and preserves `ArenasExtend` and `BlockStageCore` on both verdicts,
cancellation included. -/
theorem nested_check_zero_rank_twin_frame {s₀ s s' : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {ds : List env.Decl} {checks : nbe.Store}
    {nst : inductive.Nested} {result : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (hnst : NestedTermsWF nst s.t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_zero_rank nst s result).eval
      (Twin.Body.Kernel.inductive.Nested.check_zero_rank nst s result).entry q = .ok ((r, s'), rest)) :
    ArenasExtend s s' ∧ BlockStageCore s₀ g rows ds s' checks :=
  (nested_check_zero_rank_twin_core hstage hnst legal run).1

/-- Accepted legal run of `inductive::Nested::check_zero_rank` replays to the source function. -/
theorem nested_check_zero_rank_accepted {s₀ s s' : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {ds : List env.Decl} {checks : nbe.Store}
    {nst : inductive.Nested} {result : U32}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows ds s checks)
    (hnst : NestedTermsWF nst s.t)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.Nested.check_zero_rank nst s result).eval
      (Twin.Body.Kernel.inductive.Nested.check_zero_rank nst s result).entry q = .ok ((.Ok (), s'), rest)) :
    inductive.Nested.check_zero_rank nst s result = .ok (.Ok (), s') :=
  (nested_check_zero_rank_twin_core hstage hnst legal run).2 rfl

/-- Successful `inductive::declare_inductives` inserts every former in `inds` into the declaration map
(given `indexLevels.val.length = inds.val.length`) and preserves all pre-existing rows. -/
theorem declare_inductives_formers_present {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    (table : EnvRows s.env rows)
    (hlen : indexLevels.val.length = inds.val.length)
    (hcall : inductive.declare_inductives s inds recursive result indexLevels = .ok (.Ok (), s')) :
    InsertedRows rows s'.env ∧
      ∀ ind ∈ inds.val, ∃ x, lookupDeclInMap s'.env.decls ind.d.«name» = .ok (some x) := by
  have hloop (names : alloc.vec.Vec U32) :
      ∀ (it : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
        (inp out : parse.Input) (rowsM : U32 → Option env.Decl),
        inductive.declare_inductives_loop inds it inp recursive result names = .ok (.Ok (), out) →
        EnvRows inp.env rowsM →
        (sliceRest it.snd).length = (sliceRest it.fst).length →
        InsertedRows rowsM out.env ∧
          ∀ ind ∈ sliceRest it.fst, ∃ x, lookupDeclInMap out.env.decls ind.d.«name» = .ok (some x) := by
    partial_induct inductive.declare_inductives_loop
    intro loop ih it inp out rowsM run htab hlenI
    obtain ⟨⟨o, it'⟩, hnext, run⟩ := bind_eq_ok run
    rcases zip_slice_next hnext with ⟨rfl, hEmpty⟩ | ⟨ind, idxL, rfl, hra, hrb⟩
    · cases Result.ok_injective run
      have hfstNil : sliceRest it.fst = [] := by
        rcases hEmpty with h1 | h2
        · exact h1
        · rw [h2] at hlenI; exact List.eq_nil_of_length_eq_zero hlenI.symm
      exact ⟨⟨rowsM, htab, fun _ _ h => h⟩, fun ind h => by rw [hfstNil] at h; cases h⟩
    · obtain ⟨dCl, cloneDecl, run⟩ := bind_eq_ok run
      iterate 6 obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨⟨r1, nxt⟩, hins, runTail⟩ := bind_eq_ok run
      cases r1 with
      | Err _ => cases Result.ok_injective runTail
      | Ok u =>
        cases u
        cases decl_clone_eq cloneDecl
        have hstep : ∀ {d : env.Decl}, env.Environment.insert inp.env d = .ok (.Ok (), nxt.env) →
            d.name = ind.d.«name» →
            ∃ rows1, EnvRows nxt.env rows1 ∧
              (∀ n d0, rowsM n = some d0 → rows1 n = some d0) ∧
              ∃ x, rows1 ind.d.«name» = some x := fun {d} hdi hdn => by
          obtain ⟨habs1, htab1, _, _, _, _⟩ := env_insert_rows htab hdi
          exact ⟨Function.update rowsM d.name (some d), htab1, fun n d0 hd0 => by
            have hne : n ≠ d.name := fun he => by rw [he, habs1] at hd0; cases hd0
            simpa only [Function.update_of_ne hne] using hd0,
            d, by rw [hdn]; simp⟩
        obtain ⟨rows1, htab1, hkeep1, ⟨x0, hx0⟩⟩ := hstep (insert_decl_env hins) rfl
        have hlen' : (sliceRest it'.snd).length = (sliceRest it'.fst).length := by
          rw [hra, hrb] at hlenI; simpa using hlenI
        obtain ⟨⟨rows2, htab2, hkeep2⟩, hrest⟩ := ih it' nxt out rows1 runTail htab1 hlen'
        refine ⟨⟨rows2, htab2, fun n d hd => hkeep2 n d (hkeep1 n d hd)⟩, fun x hx => ?_⟩
        rw [hra] at hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨x0, (htab2.map x.d.«name»).trans (congrArg Result.ok (hkeep2 _ _ hx0))⟩
        · exact hrest x htl
  unfold inductive.declare_inductives at hcall
  obtain ⟨i, hi, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.Slice.iter at hi; cases Result.ok_injective hi
  obtain ⟨m, hm, hcall⟩ := bind_eq_ok hcall
  simp only [core.iter.traits.iterator.Iterator.map.default] at hm; cases Result.ok_injective hm
  obtain ⟨names, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.Slice.iter at hi1; cases Result.ok_injective hi1
  obtain ⟨zip, hzip, hcall⟩ := bind_eq_ok hcall
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hzip
  cases Result.ok_injective hzip
  have := hloop names _ s s' rows hcall table (by simpa [sliceRest] using hlen)
  exact ⟨this.1, fun ind hi => this.2 ind (by simpa [sliceRest] using hi)⟩

private structure FlatGenState (s₀ : parse.Input) (g : RepGhost) (rows : List Model.Row)
    (rowsMid : U32 → Option env.Decl) (cur : parse.Input) (checks : nbe.Store) : Prop where
  core : NeutralFailCore s₀ cur g rows
  store : RepStoreCore cur rowsMid
  packed : BlockPackedFrame s₀ cur
  views : BlockViewReads cur
  track : CacheTracked cur
  checksPhys : StorePhysOK checks cur.t.scope cur.env.names
  storeLevels : ArenaWF checks.u.levels
  storeMap : Layered.Nbe.LevelMapFlatOK checks.u
  keptEntry : ∀ n d, g.rows n = some d → rowsMid n = some d

private theorem FlatGenState.of_stage {s₀ s : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {checks : nbe.Store} (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hL : ArenaWF checks.u.levels) (hM : Layered.Nbe.LevelMapFlatOK checks.u) :
    FlatGenState s₀ g rows g.rows s checks :=
  { core := hstage.neutralFailCore
    store := hstage.store
    packed := hstage.packed
    views := hstage.views
    track := ⟨s, CacheTrack.start hstage.context hstage.spellingRoute hstage.nameMapTotal
      hstage.store.envRows hstage.store.keys.tables⟩
    checksPhys := hstage.checksPhys
    storeLevels := hL
    storeMap := hM
    keptEntry := fun _ _ h => h }

private theorem FlatGenState.termsFlat {s₀ cur : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    (h : FlatGenState s₀ g rows rowsMid cur checks) : TermsFlatWF cur.t :=
  ⟨h.store.terms.store.terms.store, h.store.terms.levels.mem⟩

private theorem FlatGenState.ctxNames {s₀ cur : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    (h : FlatGenState s₀ g rows rowsMid cur checks) : ContextNamesIn cur.context cur.env.names :=
  cached_context_names_in_core h.track.cached h.store.envRows h.store.keys.tables h.track.total h.track.route

private theorem FlatGenState.stage_store_step {s₀ cur : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {rowsMid : U32 → Option env.Decl} {checks st stRem : nbe.Store}
    {own : Option InputId} {q mid : Cursor pureSignature}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (stRun : (Twin.Body.Kernel.parse.Input.stage_store cur checks (alloc.sync.Arc.deref cur.context)).eval
      (Twin.Body.Kernel.parse.Input.stage_store cur checks (alloc.sync.Arc.deref cur.context)).entry q =
        .ok ((st, stRem), mid)) :
    parse.Input.stage_store cur checks (alloc.sync.Arc.deref cur.context) = .ok (st, stRem) ∧
      StorePhysOK st cur.t.scope cur.env.names ∧
      ArenaWF st.u.levels ∧ Layered.Nbe.LevelMapFlatOK st.u ∧
      AllReplies (LegalReply pureClosures own) mid := by
  have hst := stage_store_replayP legal stRun
  obtain ⟨selected, -, hsel, hshape⟩ := Layered.Check.stage_store_fields hst
  have hs := storePhysOK_for_context h.checksPhys hsel
  have hphys : StorePhysOK st cur.t.scope cur.env.names := by
    rw [hshape]; exact ⟨⟨hs.1.1, hs.1.2⟩, ⟨hs.2.1, hs.2.2⟩⟩
  obtain ⟨hL, hM⟩ := stage_store_universes h.storeLevels h.storeMap hst
  obtain ⟨_, cut⟩ := body_prefix _ _ stRun
  exact ⟨hst, hphys, hL, hM, allReplies_suffix (cut ▸ legal)⟩

private theorem FlatGenState.checker_with_safety_entry {cfg : limits.Config} {s₀ cur : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {rowsMid : U32 → Option env.Decl} {checks st : nbe.Store}
    {ps : alloc.vec.Vec U32} {unsafe_ : Bool} {ck : check.Checker}
    {own : Option InputId} {q mid : Cursor pureSignature}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hstP : StorePhysOK st cur.t.scope cur.env.names)
    (hstL : ArenaWF st.u.levels) (hstM : Layered.Nbe.LevelMapFlatOK st.u)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ckRun : (Twin.Body.Kernel.check.Checker.with_safety cfg cur.t cur.env cur.context.deref st ps unsafe_).eval
      (Twin.Body.Kernel.check.Checker.with_safety cfg cur.t cur.env cur.context.deref st ps unsafe_).entry q =
        .ok (ck, mid)) :
    EvalTransferWF ck.en ∧ EnginePhysOK rowsMid ck.en ∧ EnvHandlesIn ck.en.t rowsMid ∧
      HasRecMode false ck.en ∧ HintBasesUnpacked ck.en.t.scope.hints ∧
      ck.en.t = cur.t ∧ ck.en.env = cur.env ∧ AllReplies (LegalReply pureClosures own) mid :=
  checker_with_safety_entry_core h.store h.ctxNames hstP hstL hstM hps legal ckRun

private theorem FlatGenState.checker_continuing_entry {cfg : limits.Config} {s₀ cur : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {rowsMid : U32 → Option env.Decl} {checks st : nbe.Store}
    {ps : alloc.vec.Vec U32} {unsafe_ : Bool}
    {savedLocals : alloc.vec.Vec (U32 × Option U32)} {savedBinders : alloc.vec.Vec (U32 × U32)}
    {ck : check.Checker} {own : Option InputId} {q mid : Cursor pureSignature}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hstP : StorePhysOK st cur.t.scope cur.env.names)
    (hstL : ArenaWF st.u.levels) (hstM : Layered.Nbe.LevelMapFlatOK st.u)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hlocs : ∀ p ∈ savedLocals.val, p.1.val < termLen cur.t.scope ∧ ∀ v, p.2 = some v → v.val < termLen cur.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (ckRun : (Twin.Body.Kernel.check.Checker.continuing cfg cur.t cur.env cur.context.deref st ps unsafe_
        savedLocals savedBinders).eval
      (Twin.Body.Kernel.check.Checker.continuing cfg cur.t cur.env cur.context.deref st ps unsafe_
        savedLocals savedBinders).entry q = .ok (ck, mid)) :
    ∃ tok, check.Checker.continuing cfg cur.t cur.env cur.context.deref st ps unsafe_ savedLocals savedBinders =
        .ok (withTokenChecker tok ck) ∧
      EvalTransferWF ck.en ∧ EnginePhysOK rowsMid ck.en ∧ EnvHandlesIn ck.en.t rowsMid ∧
      HasRecMode false ck.en ∧ HintBasesUnpacked ck.en.t.scope.hints ∧
      ck.en.t = cur.t ∧ ck.en.env = cur.env ∧ AllReplies (LegalReply pureClosures own) mid := by
  obtain ⟨used, -, legalUsed, exact⟩ := eval_to_consumed _ legal ckRun
  obtain ⟨ck₀, src, heq, ready, htEq, henvEq⟩ := checker_continuing_sim (fun _ => h.store.nameMap) legalUsed exact
  have hsrc := src.trans (congrArg Result.ok (checkerEqModToken_eq_withToken heq))
  obtain ⟨hphys, sameU⟩ := engine_phys_of_continuing h.store.terms h.store.termNames
    h.store.envRows h.store.envNames h.store.keys h.ctxNames hstP hps hlocs hsrc
  have hwf : EvalTransferWF ck.en :=
    { storeWF := by rw [htEq]; exact h.termsFlat.storeWF
      termLevelsWF := by rw [htEq]; exact h.termsFlat.levelsWF
      termLevelMapFlat := by rw [htEq]; exact h.store.levelMap
      namesWF := by rw [henvEq]; exact h.store.keys.tables.1
      declsFlat := by rw [henvEq]; exact h.store.declMap
      nameMapFlat := by rw [henvEq]; exact h.store.nameMap
      storeLevelsWF := by rw [sameU]; exact hstL
      storeLevelMapFlat := by rw [sameU]; exact hstM }
  obtain ⟨_, cut⟩ := body_prefix _ _ ckRun
  exact ⟨ck₀.en.budget.cancel, hsrc, hwf, hphys, htEq.symm ▸ h.store.envHandles,
    ⟨ready.2.1, ready.2.2.1, fun hc => by cases hc⟩, htEq.symm ▸ h.store.hintBasesUnpacked,
    htEq, henvEq, allReplies_suffix (cut ▸ legal)⟩

private theorem FlatGenState.of_param_levels {s₀ cur : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {rowsMid : U32 → Option env.Decl} {checks : nbe.Store} {ps : Slice U32}
    {levels : alloc.vec.Vec U32} {t' : term.Terms}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hpl : term.Terms.param_levels cur.t ps = .ok (levels, t')) :
    FlatGenState s₀ g rows rowsMid { cur with t := t' } checks ∧
      ArenasExtend cur { cur with t := t' } ∧
      (∀ l ∈ levels.val, l.val < arenaLen t'.u.levels) := by
  obtain ⟨ht', htn', hpre, hls⟩ := terms_param_levels_frame h.store.terms h.store.termNames hps hpl
  obtain ⟨hscope, _, _, _, _⟩ := (terms_param_levels_steps hpl).ok h.store.terms.store h.store.terms.levels h.store.terms.inst
  have hback : TermsBackingKept cur.t t' := termsParamLevelsFrame checkerBackingFrame hpl
  have hbases : Layered.Session.TermsFlatBasesKept cur.t t' := termsParamLevelsPackedBacking hpl
  have hutf8 : StrsUtf8 cur.t → StrsUtf8 t' := fun old i v r => old i v (by rwa [hscope] at r)
  have hgrow := arenasExtend_terms_of_prefix (s := cur) h.store.terms ht' hpre
  have hpack := BlockPackedFrame.of_terms_growth (s := cur) h.store.terms ht' hpre hback hbases hutf8
  have hstore' := h.store.of_terms_growth ht' htn' hpre hback hbases.2.2.2.2.2.2.2.2
  have hcore' := h.core.of_terms_growth hstore' rfl rfl hgrow
  have hchk' : StorePhysOK checks t'.scope cur.env.names := by rw [hscope]; exact h.checksPhys
  exact ⟨⟨hcore', hstore', h.packed.trans hpack, ⟨h.views.closures⟩, h.track.congr rfl rfl rfl rfl,
    hchk', h.storeLevels, h.storeMap, h.keptEntry⟩, hgrow, hls⟩

private theorem FlatGenState.of_checker_twin_phys {s₀ cur : parse.Input} {g : RepGhost} {rows : List Model.Row}
    {rowsMid : U32 → Option env.Decl} {checks checks' : nbe.Store}
    {ck ck' : check.Checker} {t' : term.Terms}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (ht : ck.en.t = cur.t) (hev : ck.en.env = cur.env) (hnames0 : EngineNamesOK rowsMid ck.en)
    (hpost : CheckerTwinPhysPost rowsMid ck.en ck'.en)
    (hinto : ck'.into_parts = .ok (t', checks')) :
    FlatGenState s₀ g rows rowsMid { cur with t := t' } checks' ∧
      ArenasExtend cur { cur with t := t' } ∧ t' = ck'.en.t ∧ checks' = ck'.en.s := by
  obtain ⟨hgrow, hstore', hpack, hchk', hL, hM, htEq, hsEq⟩ :=
    repStoreCore_of_checker_twin_phys h.store ht hev hnames0 hpost hinto
  have hcore' := h.core.of_terms_growth hstore' rfl rfl hgrow
  exact ⟨⟨hcore', hstore', h.packed.trans hpack, ⟨h.views.closures⟩, h.track.congr rfl rfl rfl rfl,
    hchk', hL, hM, h.keptEntry⟩, hgrow, htEq, hsEq⟩

private theorem FlatGenState.of_declare_checked_inductives {s₀ cur cur' : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32}
    {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hnames : ∀ n ∈ names.val, n.val < arenaLen cur.env.names)
    (hres : result.val < arenaLen cur.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen cur.t.u.levels)
    (hidxLen : indexLevels.val.length = inds.val.length)
    (hcall : inductive.declare_checked_inductives cur inds ctors names recursive result indexLevels = .ok (r, cur')) :
    ∃ rows', FlatGenState s₀ g rows rows' cur' checks ∧
      cur'.t = cur.t ∧ cur'.env.names = cur.env.names ∧ ArenasExtend cur cur' ∧
      (r = .Ok () → ∀ ind ∈ inds.val, ∃ x, rows' ind.d.«name» = some x) := by
  have hloop : ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (inp : parse.Input) (out : Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      inductive.declare_checked_inductives_loop inds ctors names iter inp recursive result = .ok out →
      ∀ rowsM, FlatGenState s₀ g rows rowsM inp checks →
      (∀ ind ∈ sliceRest iter.fst, IndHandlesIn inp.t ind ∧ IndNamesIn (arenaLen inp.env.names) ind) →
      (∀ c ∈ ctors.val, CtorHandlesIn inp.t c ∧ CtorNamesIn (arenaLen inp.env.names) c) →
      (∀ n ∈ names.val, n.val < arenaLen inp.env.names) →
      result.val < arenaLen inp.t.u.levels →
      (∀ l ∈ sliceRest iter.snd, l.val < arenaLen inp.t.u.levels) →
      (sliceRest iter.snd).length = (sliceRest iter.fst).length →
      let outInp := match out with | .inl x => x | .inr p => p.2
      ∃ rows', FlatGenState s₀ g rows rows' outInp checks ∧
        outInp.t = inp.t ∧ outInp.env.names = inp.env.names ∧ ArenasExtend inp outInp ∧
        (∀ n d, rowsM n = some d → rows' n = some d) ∧
        (∀ u, out = .inl u → ∀ ind ∈ sliceRest iter.fst, ∃ x, rows' ind.d.«name» = some x) := by
    partial_induct inductive.declare_checked_inductives_loop
    intro loop ih iter inp out run rowsM hs hinds hctors hnm hr hl hlenI
    obtain ⟨⟨o, iter'⟩, hnext, run⟩ := bind_eq_ok run
    rcases zip_slice_next hnext with ⟨rfl, hEmpty⟩ | ⟨ind, idxL, rfl, hra, hrb⟩
    · cases Result.ok_injective run
      have hfstNil : sliceRest iter.fst = [] := by
        rcases hEmpty with h1 | h2
        · exact h1
        · rw [h2] at hlenI; exact List.eq_nil_of_length_eq_zero hlenI.symm
      exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _, fun _ _ h => h, fun _ _ ind hm => by rw [hfstNil] at hm; cases hm⟩
    · have hindOK := hinds ind (by rw [hra]; exact List.mem_cons_self ..)
      have hidxOK := hl idxL (by rw [hrb]; exact List.mem_cons_self ..)
      iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨branch, hbr, run⟩ := bind_eq_ok run
      split at hbr
      · obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
        cases Result.ok_injective hbr; cases Result.ok_injective run
        exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _, fun _ _ h => h, fun _ hc => by cases hc⟩
      · obtain ⟨d, cloneDecl, hbr⟩ := bind_eq_ok hbr
        iterate 2 obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
        obtain ⟨identity, _, hbr⟩ := bind_eq_ok hbr
        obtain ⟨first, _, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rowCtors, cloneCtors, hbr⟩ := bind_eq_ok hbr
        obtain ⟨rowNames, copyNames, hbr⟩ := bind_eq_ok hbr
        obtain ⟨⟨r1, nxt⟩, hins, hbr⟩ := bind_eq_ok hbr
        cases r1 with
        | Err _ =>
          cases Result.ok_injective hbr; cases Result.ok_injective run
          cases insert_decl_refused hins
          exact ⟨rowsM, hs, rfl, rfl, ArenasExtend.refl _, fun _ _ h => h, fun _ hc => by cases hc⟩
        | Ok u =>
          cases u; cases Result.ok_injective hbr
          cases decl_clone_eq cloneDecl
          rw [vec_clone_ok (fun _ => rfl)] at cloneCtors; cases Result.ok_injective cloneCtors
          let row : env.Decl := { ind.d with
            kind := .Inductive first.params ind.indices ind.ctors recursive ind.reflexive ind.nested rowNames result idxL,
            identity := some identity }
          have hdNames : DeclNamesIn (arenaLen inp.env.names) row :=
            ⟨hindOK.2.1.1, hindOK.2.1.2.1, hindOK.2.2.1, fun n mem =>
              hnm n (Layered.Session.slice_to_vec_u32 copyNames ▸ mem)⟩
          have hdHandles : DeclHandlesIn inp.t row := ⟨hindOK.1.1, hr, hidxOK⟩
          obtain ⟨hgrow1, ht1, hn1, hcore1, hpack1⟩ := hs.core.insert_decl hdNames hdHandles (fun q hc => by cases hc) hins
          obtain ⟨hstore1, _, _, habs1⟩ := insert_decl_core_phys hs.store hdNames hdHandles (fun q hc => by cases hc) hins
          have hviews1 : BlockViewReads nxt := by
            have hf := (insert_decl_frame hins).1; exact ⟨fun c => by rw [show nxt.views = inp.views by rw [hf]]; exact hs.views.closures c⟩
          have htrack1 : CacheTracked nxt := cacheTracked_trackPred.insert_decl hs.track hins
          have hkeep1 : ∀ n d0, rowsM n = some d0 → Function.update rowsM row.name (some row) n = some d0 := fun n d0 hd0 => by
            have hne : n ≠ row.name := fun he => by rw [he, habs1] at hd0; cases hd0
            simpa only [Function.update_of_ne hne] using hd0
          have hs1 : FlatGenState s₀ g rows (Function.update rowsM row.name (some row)) nxt checks :=
            ⟨hcore1, hstore1, hs.packed.trans hpack1, hviews1, htrack1, by rw [ht1, hn1]; exact hs.checksPhys,
             hs.storeLevels, hs.storeMap, fun n d0 hg => hkeep1 n d0 (hs.keptEntry n d0 hg)⟩
          have hlen' : (sliceRest iter'.snd).length = (sliceRest iter'.fst).length := by
            rw [hra, hrb] at hlenI; simpa using hlenI
          obtain ⟨rows', hs', ht', hn', hgrow', hkeepTail, hrest⟩ := ih _ _ _ run _ hs1
            (fun x hx => by rw [ht1, hn1]; exact hinds x (by rw [hra]; exact List.mem_cons_of_mem _ hx))
            (fun c hc => by rw [ht1, hn1]; exact hctors c hc)
            (fun n hn => by rw [hn1]; exact hnm n hn)
            (by rw [ht1]; exact hr)
            (fun l hlm => by rw [ht1]; exact hl l (by rw [hrb]; exact List.mem_cons_of_mem _ hlm)) hlen'
          refine ⟨rows', hs', ht'.trans ht1, hn'.trans hn1, hgrow1.trans hgrow',
            fun n d0 hd0 => hkeepTail n d0 (hkeep1 n d0 hd0), fun u hout x hx => ?_⟩
          rw [hra] at hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact ⟨row, hkeepTail row.name row (by simp)⟩
          · exact hrest u hout x htl
  unfold inductive.declare_checked_inductives at hcall
  obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
  obtain ⟨opt, _, hcall⟩ := bind_eq_ok hcall
  cases opt with
  | none =>
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    cases Result.ok_injective hcall
    exact ⟨rowsMid, h, rfl, rfl, ArenasExtend.refl _, fun hc => by cases hc⟩
  | some _ =>
    obtain ⟨it, hit, hcall⟩ := bind_eq_ok hcall
    unfold core.slice.Slice.iter at hit; cases Result.ok_injective hit
    obtain ⟨zip, hzip, hcall⟩ := bind_eq_ok hcall
    simp only [core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hzip
    cases Result.ok_injective hzip
    obtain ⟨out, step, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rows', hs', ht', hn', hgrow', _, hpres⟩ := hloop _ cur out step rowsMid h
      (by simpa [sliceRest] using hwf.1) hwf.2 hnames hres (by simpa [sliceRest] using hidx) (by simpa [sliceRest] using hidxLen)
    cases out with
    | inl _ =>
      cases Result.ok_injective hcall
      exact ⟨rows', hs', ht', hn', hgrow', fun _ ind hi => hpres cur' rfl ind (by simpa [sliceRest] using hi)⟩
    | inr p =>
      cases Result.ok_injective hcall
      refine ⟨rows', hs', ht', hn', hgrow', fun hc => ?_⟩
      exfalso
      have hne : ∀ it0 inp0 out0,
          inductive.declare_checked_inductives_loop inds ctors names it0 inp0 recursive result = .ok (.inr out0) →
          out0.1 ≠ .Ok () := by
        partial_induct inductive.declare_checked_inductives_loop
        intro lp ih it0 inp0 out0 hr
        obtain ⟨⟨o0, _⟩, _, hr⟩ := bind_eq_ok hr
        cases o0 with
        | none => cases Result.ok_injective hr
        | some _ =>
          iterate 2 obtain ⟨_, _, hr⟩ := bind_eq_ok hr
          obtain ⟨br, hbr, hr⟩ := bind_eq_ok hr
          split at hbr
          · obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
            cases Result.ok_injective hbr; cases Result.ok_injective hr; intro h0; cases h0
          · iterate 7 obtain ⟨_, _, hbr⟩ := bind_eq_ok hbr
            obtain ⟨⟨r1, _⟩, _, hbr⟩ := bind_eq_ok hbr
            cases r1 with
            | Err _ => cases Result.ok_injective hbr; cases Result.ok_injective hr; intro h0; cases h0
            | Ok _ => cases Result.ok_injective hbr; exact ih _ _ _ hr
      exact hne _ _ _ step hc

private theorem FlatGenState.of_declare_constructors {s₀ cur cur' : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn cur.t c ∧ CtorNamesIn (arenaLen cur.env.names) c)
    (hcall : inductive.declare_constructors cur ctors np = .ok (r, cur')) :
    ∃ rows', FlatGenState s₀ g rows rows' cur' checks ∧
      cur'.t = cur.t ∧ cur'.env.names = cur.env.names ∧ ArenasExtend cur cur' ∧
      (∀ n d, rowsMid n = some d → rows' n = some d) := by
  obtain ⟨hgrow, ht, hcore', hpack⟩ := declare_constructors_frame h.core hctors hcall
  obtain ⟨rows', hstore', _⟩ := hcore'.table
  obtain ⟨rowsE, htabE, hkeepE⟩ := declare_ctors_existing_rows h.store.envRows hcall
  have hkeep : ∀ n d, rowsMid n = some d → rows' n = some d := fun n d hd =>
    Result.ok_injective ((hstore'.envRows.map n).symm.trans ((htabE.map n).trans (congrArg Result.ok (hkeepE n d hd))))
  have htrack' := declare_constructors_trackP cacheTracked_trackPred hcall h.track
  have hviews' : BlockViewReads cur' ∧ cur'.env.names = cur.env.names := by
    have hloop : ∀ iter inp out rowsM, EnvRows inp.env rowsM →
        inductive.declare_constructors_loop iter inp np = .ok out →
        out.2.views = inp.views ∧ out.2.env.names = inp.env.names := by
      partial_induct inductive.declare_constructors_loop
      intro lp ih iter inp out rowsM hrowsM run
      obtain ⟨⟨o, _⟩, _, run⟩ := bind_eq_ok run
      cases o with
      | none => cases Result.ok_injective run; exact ⟨rfl, rfl⟩
      | some _ =>
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        obtain ⟨⟨r1, nxt⟩, hins, run⟩ := bind_eq_ok run
        cases r1 with
        | Err _ => cases Result.ok_injective run; cases insert_decl_refused hins; exact ⟨rfl, rfl⟩
        | Ok _ =>
          have hf := (insert_decl_frame hins).1
          obtain ⟨_, htab1, hn, _, _, _⟩ := env_insert_rows hrowsM (insert_decl_env hins)
          have h1 := ih _ _ _ _ htab1 run
          exact ⟨h1.1.trans (by rw [hf]), h1.2.trans hn⟩
    unfold inductive.declare_constructors at hcall
    obtain ⟨_, _, hcall⟩ := bind_eq_ok hcall
    have h1 := hloop _ _ _ _ h.store.envRows hcall
    exact ⟨⟨fun c => by rw [h1.1]; exact h.views.closures c⟩, h1.2⟩
  exact ⟨rows', ⟨hcore', hstore', h.packed.trans hpack, hviews'.1, htrack',
    by rw [ht, hviews'.2]; exact h.checksPhys, h.storeLevels, h.storeMap,
    fun n d hg => hkeep n d (h.keptEntry n d hg)⟩, ht, hviews'.2, hgrow, hkeep⟩

private theorem FlatGenState.of_fresh_universe_level {s₀ cur : parse.Input} {g : RepGhost}
    {rows : List Model.Row} {rowsMid : U32 → Option env.Decl} {checks : nbe.Store}
    {ps : Slice U32} {ev' : env.Environment} {n elim : U32} {t' : term.Terms}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hfresh : inductive.fresh_universe cur.env ps = .ok (n, ev'))
    (hlevel : term.Terms.level cur.t (.Param n) = .ok (elim, t')) :
    FlatGenState s₀ g rows rowsMid { cur with t := t', env := ev' } checks ∧
      ArenasExtend cur { cur with t := t', env := ev' } ∧
      n.val < arenaLen ev'.names ∧ elim.val < arenaLen t'.u.levels := by
  obtain ⟨hst1, hgrow1, hpack1, pass, hnBound⟩ := fresh_universe_store_core h.store hfresh
  have hj1 := pass.journaled _ h.core.marks.journaled
  have hnsLe := pass.growth.1
  have hwr1 := pass.written
  obtain ⟨hterms', htn', hpreT, hlBound⟩ := terms_level_phys_frame hst1.terms hst1.termNames (u := .Param n) hnBound hlevel
  obtain ⟨hscope, hbackT⟩ := terms_level_backing hlevel
  have hbasesT : Layered.Session.TermsFlatBasesKept cur.t t' := checkerPackedBases.level hlevel
  have hutf8T : StrsUtf8 cur.t → StrsUtf8 t' := fun old i v r => old i v (by rwa [hscope] at r)
  have hgrow2 := arenasExtend_terms_of_prefix (s := { cur with env := ev' }) hst1.terms hterms' hpreT
  have hpack2 := BlockPackedFrame.of_terms_growth (s := { cur with env := ev' }) hst1.terms hterms' hpreT hbackT hbasesT hutf8T
  have hgrowAll := hgrow1.trans hgrow2
  have hstore' := hst1.of_terms_growth hterms' htn' hpreT hbackT hbasesT.2.2.2.2.2.2.2.2
  have hrowsKept : RowsKept cur.env ev' := fun m row hr =>
    ⟨row, by rw [(fresh_universe_interns hfresh).1.1]; exact hr, .refl _⟩
  have hbase' : HolderOK t' ev' cur.base_verdicts.1 cur.base_verdicts.2 :=
    h.core.caches.baseHolder.grow hgrowAll.2.2.1 hgrowAll.2.2.2.1
      (IndexExtends.of_extends hgrowAll.2.2.2.2.2) (IndexExtends.of_extends hgrowAll.2.2.2.2.1) hrowsKept
  have hcore' : NeutralFailCore s₀ { cur with t := t', env := ev' } g rows := by
    obtain ⟨rows0, hst0, hfwd0⟩ := h.core.table
    refine ⟨h.core.unpoisoned, h.core.grow.trans hgrowAll, ⟨rowsMid, hstore', fun row hrow => ?_⟩,
      ⟨hbase', h.core.caches.constant.1, hwr1.trans h.core.caches.constant.2⟩,
      ⟨hstore'.unleased.1, hstore'.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hj1,
       h.core.marks.readers, h.core.marks.transaction, h.core.marks.depUndo, h.core.marks.outermost⟩,
      h.core.kept, h.core.frame⟩
    obtain ⟨hn, raw, hpres, hden⟩ := hfwd0 row hrow
    have heqR : rowsMid hn = some raw :=
      Result.ok_injective ((h.store.envRows.map hn).symm.trans ((hst0.envRows.map hn).trans (congrArg Result.ok hpres)))
    exact ⟨hn, raw, heqR, hden.mono hgrowAll⟩
  have htrack' : CacheTracked { cur with t := t', env := ev' } :=
    (h.track.fresh_universe h.store.compactNone hfresh).congr rfl rfl rfl rfl
  have hchk' : StorePhysOK checks t'.scope ev'.names := by
    rw [hscope]
    refine ⟨h.checksPhys.termsIn, ⟨fun i l hl => ?_, fun i v hv => ?_⟩⟩
    · have := h.checksPhys.names.lvlNames i l hl
      cases l with
      | Param p => exact this.trans_le hnsLe
      | _ => trivial
    · have := h.checksPhys.names.valNames i v hv
      cases hv0 : v.val with
      | Neutral hd args =>
        rw [hv0] at this
        cases hd with
        | Const nm _ _ => exact this.trans_le hnsLe
        | Proj nm _ _ => exact this.trans_le hnsLe
        | _ => trivial
      | _ => trivial
  exact ⟨⟨hcore', hstore', (h.packed.trans hpack1).trans hpack2, ⟨h.views.closures⟩, htrack',
    hchk', h.storeLevels, h.storeMap, h.keptEntry⟩, hgrowAll, hnBound, hlBound⟩

private theorem flat_generate_stage45_twin {cfg : limits.Config} {s₀ cur out : parse.Input}
    {g : RepGhost} {rows : List Model.Row} {rowsMid : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames : Slice U32} {recps1 levels0 : alloc.vec.Vec U32}
    {unsafe_ k rec1 refl1 : Bool} {res1' elim : U32} {idx1 : alloc.vec.Vec U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen cur.t.scope)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen cur.env.names)
    (hfreshR : ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName cur n row.name)
    (hformers : ∀ ind ∈ inds.val, ∃ x, rowsMid ind.d.«name» = some x)
    (hrecp : ∀ p ∈ recps1.val, p.val < arenaLen cur.env.names)
    (hls : ∀ l ∈ levels0.val, l.val < arenaLen cur.t.u.levels)
    (helim : elim.val < arenaLen cur.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (saveGenStage45Body cfg cur checks inds ctors shapes recnames recps1 levels0 unsafe_ k rec1 refl1 res1'
        elim idx1).eval
      (saveGenStage45Body cfg cur checks inds ctors shapes recnames recps1 levels0 unsafe_ k rec1 refl1 res1'
        elim idx1).entry q = .ok ((r, out, outStore), rest)) :
    ArenasExtend cur out ∧ NeutralFailCore s₀ out g rows ∧ BlockPackedFrame s₀ out ∧
      (∀ gen rec refl res idx, r = .Ok (gen, rec, refl, res, idx) →
        res = res1' ∧ idx = idx1 ∧
        CacheTracked out ∧
        (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap out.env.decls ind.d.«name» = .ok (some x)) ∧
        (∀ n d, g.rows n = some d → lookupDeclInMap out.env.decls n = .ok (some d)) ∧
        ∀ d ∈ gen.val, DeclNamesIn (arenaLen out.env.names) d ∧ DeclHandlesIn out.t d) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  dsimp only [saveGenStage45Body] at run
  obtain ⟨ctx3, hctx3, run⟩ := body_bind_lift_ok run
  obtain ⟨c6, hc6, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx3; cases Result.ok_injective hctx3
  simp only [lift] at hc6; cases Result.ok_injective hc6
  obtain ⟨⟨st3, _⟩, _, st3Run, run⟩ := body_bind_ok run
  obtain ⟨_, hst3P, hst3L, hst3M, leg1⟩ := h.stage_store_step legal st3Run
  obtain ⟨⟨t8, _⟩, _, t3Run, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 t3Run
  obtain ⟨c7, hc7, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc7; cases Result.ok_injective hc7
  obtain ⟨v3, hv3, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv3
  cases Result.ok_injective hv3
  obtain ⟨ck7, _, ck7Run, run⟩ := body_bind_ok run
  obtain ⟨hwf7, hphys7, _, hmode7, hhints7, hct7, hcev7, leg3⟩ :=
    h.checker_with_safety_entry hst3P hst3L hst3M hrecp leg2 ck7Run
  obtain ⟨⟨gen, ck8⟩, mid4, rec4Run, run⟩ := body_bind_ok run
  obtain ⟨⟨t9, checks4⟩, hinto4, run⟩ := body_bind_lift_ok run
  cases gen with
  | Err err =>
    obtain ⟨hpost4, leg4⟩ := recursor_declarations_err_twin_phys (rows := rowsMid) hwf7 hphys7 hmode7 hhints7
      (fun ind hi => ⟨by rw [hct7]; exact (hwf.1 ind hi).1.1, by rw [hcev7]; exact (hwf.1 ind hi).2.1.1⟩)
      (fun c hc => ⟨by rw [hct7]; exact (hwf.2 c hc).1.1, by rw [hcev7]; exact (hwf.2 c hc).2.1.1⟩)
      (fun sh hs o ho e n hn => by rw [hct7]; exact hsh sh (by simpa [alloc.vec.Vec.deref] using hs) o ho e n hn)
      (fun p hp => by rw [hcev7]; exact hrecp p (by simpa [alloc.vec.Vec.deref] using hp)) leg3 rec4Run
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    obtain ⟨h4, hgrow4, _, _⟩ := h.of_checker_twin_phys hct7 hcev7 hphys7.names (hpost4 err rfl) hinto4
    exact ⟨hgrow4, h4.core, h4.packed, (fun _ _ _ _ _ hc => by cases hc), leg4⟩
  | Ok val4 =>
    have sec4Run := body_bind_eval_of
      (g := fun ck => Twin.Body.Kernel.inductive.recursor_declarations ck inds ctors shapes.deref recnames recps1.deref
        levels0.deref k elim) ck7Run rec4Run
    obtain ⟨b4, hsec4, ⟨tok4, hb4, ck8WF⟩, -⟩ :=
      recursor_declarations_section_accepted h.termsFlat h.store.levelMap h.store.keys.tables.1
        h.store.declMap h.store.nameMap hst3L hst3M leg2 sec4Run ⟨val4, rfl⟩
    have hb4' : b4 = (.Ok val4, withTokenChecker tok4 ck8) := hb4
    subst hb4'
    obtain ⟨ck7s, hwsSrc, hrecSrc⟩ := bind_eq_ok hsec4
    have hck7sPhys : EnginePhysOK rowsMid ck7s.en ∧ ck7s.en.t = cur.t ∧ ck7s.en.env = cur.env := by
      have hws0 := hwsSrc
      unfold check.Checker.with_safety at hws0
      obtain ⟨sel, hnl, hws0⟩ := bind_eq_ok hws0
      obtain ⟨en, hnew, hws0⟩ := bind_eq_ok hws0
      cases Result.ok_injective hws0
      have hsel : StorePhysOK sel cur.t.scope cur.env.names := by
        unfold nbe.Store.new_local_context at hnl
        iterate 3 obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
        cases Result.ok_injective hnl
        exact ⟨⟨hst3P.termsIn.1, hst3P.termsIn.2⟩, ⟨hst3P.names.lvlNames, hst3P.names.valNames⟩⟩
      obtain ⟨ht0, he0, -⟩ := engine_new_fields hnew
      exact ⟨engine_new_phys_ok h.store.terms h.store.termNames h.store.envRows h.store.envNames
        h.store.keys h.ctxNames hsel hrecp (fun _ hc => by cases hc) hnew, ht0, he0⟩
    obtain ⟨hphys8s, hpre8, henv8, hgenOk⟩ := recursor_declarations_sim hck7sPhys.1
      (fun ind hi => by rw [hck7sPhys.2.1, hck7sPhys.2.2]; exact hwf.1 ind hi)
      (fun c hc => by rw [hck7sPhys.2.1, hck7sPhys.2.2]; exact hwf.2 c hc)
      (fun sh hs o ho e n hn => by rw [hck7sPhys.2.1]; exact hsh sh (by simpa [alloc.vec.Vec.deref] using hs) o ho e n hn)
      (fun n hn => by rw [hck7sPhys.2.2]; exact hrecn n hn)
      (fun p hp => by rw [hck7sPhys.2.2]; exact hrecp p (by simpa [alloc.vec.Vec.deref] using hp))
      (fun l hl => by rw [hck7sPhys.2.1]; exact hls l (by simpa [alloc.vec.Vec.deref] using hl))
      (by rw [hck7sPhys.2.1]; exact helim) hrecSrc
    have hback8 : TermsBackingKept cur.t ck8.en.t := by
      have := recursorDeclarationsBacking hrecSrc; simpa [hck7sPhys.2.1, withTokenChecker, withToken] using this
    have hpb8 : Layered.Session.TermsFlatBasesKept cur.t ck8.en.t ∧ (StrsUtf8 cur.t → StrsUtf8 ck8.en.t) := by
      have := recursorDeclarationsPackedBacking hrecSrc; simpa [hck7sPhys.2.1, withTokenChecker, withToken] using this
    have hbases8 := hpb8.1
    have hutf8_8 := hpb8.2
    have hphys8 : EnginePhysOK rowsMid ck8.en :=
      ⟨⟨hphys8s.terms.terms, hphys8s.terms.storeTerms, hphys8s.terms.locals, hphys8s.terms.frozen,
        hphys8s.terms.failureExpr⟩,
       ⟨hphys8s.names.tNames, hphys8s.names.storeNames, hphys8s.names.envRows, hphys8s.names.envNames,
        hphys8s.names.keys, hphys8s.names.known, hphys8s.names.ctxNames, hphys8s.names.params,
        hphys8s.names.failureNames⟩⟩
    have hpre8' : TermsPrefix cur.t ck8.en.t := by simpa [hck7sPhys.2.1, withTokenChecker, withToken] using hpre8
    have henv8' : ck8.en.env = cur.env := by simpa [hck7sPhys.2.2, withTokenChecker, withToken] using henv8
    unfold check.Checker.into_parts at hinto4; cases Result.ok_injective hinto4
    have hgrow4 := arenasExtend_terms_of_prefix (s := cur) h.store.terms hphys8.terms.terms hpre8'
    have hpack4 := BlockPackedFrame.of_terms_growth (s := cur) h.store.terms hphys8.terms.terms hpre8' hback8 hbases8 hutf8_8
    have htn8 : TermNamesIn ck8.en.t cur.env.names := by rw [← henv8']; exact hphys8.names.tNames
    have hstore4 := h.store.of_terms_growth hphys8.terms.terms htn8 hpre8' hback8 hbases8.2.2.2.2.2.2.2.2
    have hcore4 := h.core.of_terms_growth hstore4 rfl rfl hgrow4
    have hchk4 : StorePhysOK ck8.en.s ck8.en.t.scope cur.env.names :=
      ⟨hphys8.terms.storeTerms, by rw [← henv8']; exact hphys8.names.storeNames⟩
    have htrack4 : CacheTracked { cur with t := ck8.en.t } := h.track.congr rfl rfl rfl rfl
    have h4 : FlatGenState s₀ g rows rowsMid { cur with t := ck8.en.t } ck8.en.s :=
      ⟨hcore4, hstore4, h.packed.trans hpack4, ⟨h.views.closures⟩, htrack4, hchk4,
       ck8WF.storeLevelsWF, ck8WF.storeLevelMapFlat, h.keptEntry⟩
    obtain ⟨_, cut4⟩ := body_prefix _ _ rec4Run
    have leg4 := allReplies_suffix (cut4 ▸ leg3)
    have hgenBounds : ∀ d ∈ val4.val, DeclHandlesIn ck8.en.t d ∧ DeclNamesIn (arenaLen cur.env.names) d ∧
        d.name ∈ recnames.val ∧ ∀ q, d.kind ≠ .Quot q := by
      have hgb := (hgenOk val4 rfl).2
      have hgn := recursor_declarations_names hrecSrc
      have hnq := (recursor_declarations_layout hrecSrc).2
      intro d hd
      exact ⟨by simpa [withTokenChecker, withToken] using (hgb d hd).1,
        by rw [← henv8']; simpa [withTokenChecker, withToken] using (hgb d hd).2,
        hgn d hd, hnq d hd⟩
    obtain ⟨a4, _, run⟩ := body_bind_lift_ok run
    obtain ⟨c8, _, run⟩ := body_bind_lift_ok run
    obtain ⟨known, _, run⟩ := body_bind_lift_ok run
    obtain ⟨rDep, _, depRun, run⟩ := body_bind_ok run
    obtain ⟨_, preDep⟩ := body_prefix _ _ depRun
    have leg4d := allReplies_suffix (preDep ▸ leg4)
    cases rDep with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hgrow4, h4.core, h4.packed, (fun _ _ _ _ _ hc => by cases hc), leg4d⟩
    | Ok uDep =>
      cases uDep
      obtain ⟨bare, hwr, run⟩ := body_bind_lift_ok run
      have hbareVal : bare.val = val4.val.map clearRules := by
        simpa [alloc.vec.Vec.deref] using without_rules_val hwr
      obtain ⟨⟨r3, input3⟩, _, d3Run, run⟩ := body_bind_ok run
      have hd3 := inductive.declare_src h4.store.keys.tables.1 h4.store.nameMap h4.store.declMap
        h4.views.closures leg4d d3Run
      obtain ⟨_, preD3⟩ := body_prefix _ _ d3Run
      have leg5 := allReplies_suffix (preD3 ▸ leg4d)
      have hbareBounds : ∀ d ∈ (alloc.vec.Vec.deref bare).val,
          DeclNamesIn (arenaLen cur.env.names) d ∧ DeclHandlesIn ck8.en.t d ∧ ∀ q, d.kind ≠ .Quot q := by
        intro d hd
        rw [vec_deref_val, hbareVal, List.mem_map] at hd
        obtain ⟨d0, hd0, rfl⟩ := hd
        have h0 := hgenBounds d0 hd0
        exact clearRules_bounds (s := { cur with t := ck8.en.t }) ⟨h0.2.1, h0.1, h0.2.2.2⟩
      obtain ⟨hgrow5, ht5, hn5, hcore5, hpack5⟩ := declare_recs_failed_core h4.core hbareBounds hd3
      have hgrow45 := hgrow4.trans hgrow5
      have hpack45 := h4.packed.trans hpack5
      cases r3 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok run
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨hgrow45, hcore5, hpack45, (fun _ _ _ _ _ hc => by cases hc), leg5⟩
      | Ok u3 =>
        cases u3
        have htrack5 := declare_trackP cacheTracked_trackPred hd3 h4.track
        have hfresh5 : ∀ n d, rowsMid n = some d → n ∉ (alloc.vec.Vec.deref val4).val.map (·.name) := by
          have habs := declare_rows_new_names h4.store.envRows hd3
          simpa only [vec_deref_val, hbareVal, List.map_map, Function.comp_def, clearRules_name] using habs
        obtain ⟨rows5, htab5, hkeep5⟩ := declare_rows_existing_rows h4.store.envRows hd3
        obtain ⟨rows5c, hstore5, _⟩ := hcore5.table
        have hbase5 : input3.base_verdicts = cur.base_verdicts :=
          declare_recs_base (s := { cur with t := ck8.en.t }) h4.store.envRows hd3
        have hchk5 : StorePhysOK ck8.en.s input3.t.scope input3.env.names := by rw [ht5, hn5]; exact h4.checksPhys
        have hrecsAt5 : ∀ d ∈ (alloc.vec.Vec.deref val4).val,
            DeclHandlesIn input3.t d ∧ DeclNamesIn (arenaLen input3.env.names) d := fun d hd => by
          rw [ht5, hn5]; have h0 := hgenBounds d (by simpa [vec_deref_val] using hd); exact ⟨h0.1, h0.2.1⟩
        obtain ⟨⟨r4, input4, checks5⟩, mid6, crRun, run⟩ := body_bind_ok run
        obtain ⟨hsh6, hgrow6, hstore6, hpack6, _⟩ :=
          check_computation_rules_twin_frame hstore5 htrack5 hrecsAt5 hchk5
            h4.storeLevels h4.storeMap leg5 crRun
        have hcore6 := hcore5.of_terms_growth hstore6 (by rw [hsh6]) (by rw [hsh6]) hgrow6
        obtain ⟨_, preCr⟩ := body_prefix _ _ crRun
        have leg6 := allReplies_suffix (preCr ▸ leg5)
        have hgrow46 := hgrow45.trans hgrow6
        have hpack46 := hpack45.trans hpack6
        cases r4 with
        | Err _ =>
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨hgrow46, hcore6, hpack46, (fun _ _ _ _ _ hc => by cases hc), leg6⟩
        | Ok u4 =>
          cases u4
          obtain ⟨⟨input5, checks6⟩, _, irRun, run⟩ := body_bind_ok run
          have hir := inductive.install_rules_src hstore6.declMap leg6 irRun
          obtain ⟨_, preIr⟩ := body_prefix _ _ irRun
          have leg7 := allReplies_suffix (preIr ▸ leg6)
          obtain ⟨hret, rfl⟩ := body_lift_ok run
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          have htmLe6 := arenaLen_le_of_extends hstore5.terms.store.terms.store.packed
            hstore6.terms.store.terms.store.packed hgrow6.2.2.1.packed
          have hlvLe6 := arenaLen_le_of_extends hstore5.terms.levels.mem hstore6.terms.levels.mem hgrow6.2.2.2.1
          have hns6 : input4.env.names = cur.env.names := by rw [show input4.env = input3.env by rw [hsh6], hn5]
          have hrecsAt6 : ∀ d ∈ (alloc.vec.Vec.deref val4).val,
              DeclHandlesIn input4.t d ∧ DeclNamesIn (arenaLen input4.env.names) d ∧ ∀ q, d.kind ≠ .Quot q := fun d hd => by
            have h0 := hgenBounds d (by simpa [vec_deref_val] using hd)
            exact ⟨DeclHandlesIn.grow_bounds htmLe6 hlvLe6 (by rw [ht5]; exact h0.1), by rw [hns6]; exact h0.2.1, h0.2.2.2⟩
          have hnoRow6 : ∀ d ∈ (alloc.vec.Vec.deref val4).val, ∀ row ∈ rows, ¬ DenotesName input4 d.name row.name := by
            intro d hd
            have h0 := hgenBounds d (by simpa [vec_deref_val] using hd)
            exact fresh_names_extend (hfreshR d.name h0.2.2.1) h.store.keys (hrecn d.name h0.2.2.1) hgrow46
          have hkept6 : ∀ n d, rowsMid n = some d → lookupDeclInMap input4.env.decls n = .ok (some d) := fun n d hd => by
            rw [show input4.env = input3.env by rw [hsh6], htab5.map, hkeep5 n d hd]
          obtain ⟨hgrow7, hcore7, hpack7, _⟩ := install_rules_failed_core hcore6 h4.core.caches h4.store.envRows
            (by rw [show input4.base_verdicts = input3.base_verdicts by rw [hsh6]]; exact hbase5)
            (hgrow5.trans hgrow6) hkept6 hfresh5 hrecsAt6 hnoRow6 hir
          have htrack6 : CacheTracked input4 := htrack5.congr (by rw [hsh6]) (by rw [hsh6]) (by rw [hsh6]) (by rw [hsh6])
          have hpresAt6 : ∀ d ∈ (alloc.vec.Vec.deref val4).val, ∃ x, lookupDeclInMap input4.env.decls d.name = .ok (some x) := by
            obtain ⟨rowsP, htabP, hpresP⟩ := declare_present hd3 h4.store.envRows
            intro d hd
            have hmem : clearRules d ∈ (alloc.vec.Vec.deref bare).val := by
              rw [vec_deref_val, hbareVal]; exact List.mem_map_of_mem (by simpa [vec_deref_val] using hd)
            have hsome := hpresP (clearRules d) hmem
            cases hrow : rowsP (clearRules d).name with
            | none => simp [hrow] at hsome
            | some x =>
              exact ⟨x, by rw [show input4.env = input3.env by rw [hsh6], htabP.map]; simpa [clearRules_name] using congrArg Result.ok hrow⟩
          have htrack7 : CacheTracked input5 := install_rules_trackP cacheTracked_trackPred hir htrack6 hpresAt6
          have htab6 : EnvRows input4.env rows5 := by rw [show input4.env = input3.env by rw [hsh6]]; exact htab5
          refine ⟨hgrow46.trans hgrow7, hcore7, hpack46.trans hpack7, ?_, leg7⟩
          intro gen' rec' refl' res' idx' hok
          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨rows7, hstore7, _⟩ := hcore7.table
          have htmLe7 := arenaLen_le_of_extends hstore6.terms.store.terms.store.packed
            hstore7.terms.store.terms.store.packed hgrow7.2.2.1.packed
          have hlvLe7 := arenaLen_le_of_extends hstore6.terms.levels.mem hstore7.terms.levels.mem hgrow7.2.2.2.1
          have hnsLe7 := arenaLen_le_of_extends hstore6.keys.tables.1 hstore7.keys.tables.1 hgrow7.2.2.2.2.1
          refine ⟨rfl, rfl, htrack7, ?_, ?_, ?_⟩
          · intro ind hi
            obtain ⟨x, hx⟩ := hformers ind hi
            exact ⟨x, install_rules_lookup htab6 (hkeep5 ind.d.«name» x hx) (hfresh5 ind.d.«name» x hx) hir⟩
          · intro n d hg
            have hm := h.keptEntry n d hg
            exact install_rules_lookup htab6 (hkeep5 n d hm) (hfresh5 n d hm) hir
          · intro d hd
            have h0 := hrecsAt6 d (by simpa [vec_deref_val] using hd)
            exact ⟨declNamesIn_mono h0.2.1 hnsLe7, DeclHandlesIn.grow_bounds htmLe7 hlvLe7 h0.1⟩

private theorem flat_generate_stage3_twin {cfg : limits.Config} {s₀ cur out : parse.Input}
    {g : RepGhost} {rows : List Model.Row} {rowsMid : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params levels0 : alloc.vec.Vec U32} {recnames : Slice U32}
    {unsafe_ rec1 refl1 : Bool} {np : Usize} {res1' : U32} {idx1 : alloc.vec.Vec U32}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {saved_locals1 : alloc.vec.Vec (U32 × Option U32)} {saved_binders1 : alloc.vec.Vec (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hpar : ∀ v ∈ params.val, v.val < termLen cur.t.scope)
    (hls : ∀ l ∈ levels0.val, l.val < arenaLen cur.t.u.levels)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen cur.t.scope)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen cur.env.names)
    (hfreshR : ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName cur n row.name)
    (hformers : ∀ ind ∈ inds.val, ∃ x, rowsMid ind.d.«name» = some x)
    (hlocs : ∀ p ∈ saved_locals1.val, p.1.val < termLen cur.t.scope ∧ ∀ v, p.2 = some v → v.val < termLen cur.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (saveGenStage3Body cfg cur checks inds ctors ps params levels0 recnames unsafe_ rec1 refl1 np res1' idx1
        shapes saved_locals1 saved_binders1).eval
      (saveGenStage3Body cfg cur checks inds ctors ps params levels0 recnames unsafe_ rec1 refl1 np res1' idx1
        shapes saved_locals1 saved_binders1).entry q = .ok ((r, out, outStore), rest)) :
    ArenasExtend cur out ∧ NeutralFailCore s₀ out g rows ∧ BlockPackedFrame s₀ out ∧
      (∀ gen rec refl res idx, r = .Ok (gen, rec, refl, res, idx) →
        res = res1' ∧ idx = idx1 ∧
        CacheTracked out ∧
        (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap out.env.decls ind.d.«name» = .ok (some x)) ∧
        (∀ n d, g.rows n = some d → lookupDeclInMap out.env.decls n = .ok (some d)) ∧
        ∀ d ∈ gen.val, DeclNamesIn (arenaLen out.env.names) d ∧ DeclHandlesIn out.t d) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  dsimp only [saveGenStage3Body] at run
  obtain ⟨ctx2, hctx2, run⟩ := body_bind_lift_ok run
  obtain ⟨c4, hc4, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx2; cases Result.ok_injective hctx2
  simp only [lift] at hc4; cases Result.ok_injective hc4
  obtain ⟨⟨st2, _⟩, _, st2Run, run⟩ := body_bind_ok run
  obtain ⟨_, hst2P, hst2L, hst2M, leg1⟩ := h.stage_store_step legal st2Run
  obtain ⟨⟨t5, _⟩, _, t2Run, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 t2Run
  obtain ⟨c5, hc5, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc5; cases Result.ok_injective hc5
  obtain ⟨v2, hv2, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv2
  cases Result.ok_injective hv2
  obtain ⟨ck4, _, ck4Run, run⟩ := body_bind_ok run
  obtain ⟨_, _, hwf4, hphys4, _, hmode4, hhints4, hct4, hcev4, leg3⟩ :=
    h.checker_continuing_entry hst2P hst2L hst2M hps hlocs leg2 ck4Run
  obtain ⟨⟨only_prop, ck5⟩, _, eRun, run⟩ := body_bind_ok run
  obtain ⟨hpost5, leg4⟩ := eliminates_only_into_prop_twin_phys (rows := rowsMid) hwf4 hphys4.terms hmode4 hhints4
    (fun c hc => by rw [hct4]; exact (hwf.2 c hc).1.1)
    (fun v hv => by rw [hct4]; exact hpar v (by simpa [alloc.vec.Vec.deref] using hv)) leg3 eRun
  obtain ⟨⟨ck6, kFlag⟩, midK, kRun, run⟩ := body_bind_ok run
  have ⟨hck6Eq, leg5⟩ : ck6 = ck5 ∧ AllReplies (LegalReply pureClosures own) midK := by
    by_cases hlen : Slice.len inds = 1#usize
    · replace kRun := (body_dite_pos hlen).symm.trans kRun
      obtain ⟨b0, _, eqRun, kRun⟩ := body_bind_ok kRun
      obtain ⟨_, preEq⟩ := body_prefix _ _ eqRun
      obtain ⟨hret, rfl⟩ := body_lift_ok kRun
      have legK := allReplies_suffix (preEq ▸ leg4)
      cases b0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hret
        exact ⟨(Prod.mk.inj (Result.ok_injective hret)).1.symm, legK⟩
      | true =>
        simp only [↓reduceIte] at hret
        split at hret
        · obtain ⟨_, _, hret⟩ := bind_eq_ok hret
          exact ⟨(Prod.mk.inj (Result.ok_injective hret)).1.symm, legK⟩
        · exact ⟨(Prod.mk.inj (Result.ok_injective hret)).1.symm, legK⟩
    · replace kRun := (body_dite_neg hlen).symm.trans kRun
      obtain ⟨hret, rfl⟩ := body_lift_ok kRun
      exact ⟨(Prod.mk.inj (Result.ok_injective hret)).1.symm, leg4⟩
  subst hck6Eq
  obtain ⟨⟨t6, checks3⟩, hinto3, run⟩ := body_bind_lift_ok run
  obtain ⟨h3, hgrow3, _, _⟩ := h.of_checker_twin_phys hct4 hcev4 hphys4.names hpost5 hinto3
  cases only_prop with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨hgrow3, h3.core, h3.packed, (fun _ _ _ _ _ hc => by cases hc), leg5⟩
  | Ok val2 =>
    obtain ⟨⟨rD, declared⟩, _, dRun, run⟩ := body_bind_ok run
    have hd := inductive.declare_constructors_src h3.store.keys.tables.1 h3.store.nameMap h3.store.declMap
      h3.views.closures leg5 dRun
    obtain ⟨_, preD⟩ := body_prefix _ _ dRun
    have legD := allReplies_suffix (preD ▸ leg5)
    have hctors : ∀ c ∈ ctors.val, CtorHandlesIn t6 c ∧ CtorNamesIn (arenaLen cur.env.names) c :=
      fun c hc => ⟨declHandlesIn_of_prefix (hwf.2 c hc).1 h.store.terms h3.store.terms hgrow3.1, (hwf.2 c hc).2⟩
    obtain ⟨rowsD, hD, -, hnD, growD, keepD⟩ := h3.of_declare_constructors hctors hd
    cases rD with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok run
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hgrow3.trans growD, hD.core, hD.packed, (fun _ _ _ _ _ hc => by cases hc), legD⟩
    | Ok uD =>
      cases uD
      have hpsD : ∀ p ∈ ps.val, p.val < arenaLen declared.env.names := by rw [hnD]; exact hps
      obtain ⟨recps, hrecps, run⟩ := body_bind_lift_ok run
      rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hrecps
      cases Result.ok_injective hrecps
      obtain ⟨⟨input7, recps1, elim⟩, midF, fRun, run⟩ := body_bind_ok run
      have hstepF : FlatGenState s₀ g rows rowsD input7 checks3 ∧
          ArenasExtend declared input7 ∧
          (∀ p ∈ recps1.val, p.val < arenaLen input7.env.names) ∧
          elim.val < arenaLen input7.t.u.levels ∧
          AllReplies (LegalReply pureClosures own) midF := by
        by_cases hval2 : val2 = true
        · replace fRun := (body_dite_pos hval2).symm.trans fRun
          obtain ⟨hret, rfl⟩ := body_lift_ok fRun
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          exact ⟨hD, ArenasExtend.refl _, hpsD, hD.store.terms.levels.mem.some_lt hD.store.terms.levels.zeroAt0, legD⟩
        · replace fRun := (body_dite_neg hval2).symm.trans fRun
          obtain ⟨⟨n0, e1⟩, _, frRun, fRun⟩ := body_bind_ok fRun
          obtain ⟨hfresh, _, _⟩ := inductive.fresh_universe_src hD.store.keys.tables.1.base
            hD.store.keys.tables.2.1.base hD.store.nameIntern hD.store.nameMap legD frRun
          obtain ⟨_, preFr⟩ := body_prefix _ _ frRun
          have legF1 := allReplies_suffix (preFr ▸ legD)
          obtain ⟨recps2, hins, fRun⟩ := body_bind_lift_ok fRun
          obtain ⟨⟨elim1, t8⟩, _, lvRun, fRun⟩ := body_bind_ok fRun
          have hlv := term.Terms.level_src hD.store.terms.levels.mem hD.store.levelMap legF1 lvRun
          obtain ⟨_, preLv⟩ := body_prefix _ _ lvRun
          have legF2 := allReplies_suffix (preLv ▸ legF1)
          obtain ⟨hret, rfl⟩ := body_lift_ok fRun
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
          obtain ⟨hD', hgrowF, hnBound, helimBound⟩ := hD.of_fresh_universe_level hfresh hlv
          have hnsLe := arenaLen_le_of_extends hD.store.keys.tables.1 hD'.store.keys.tables.1 hgrowF.2.2.2.2.1
          have hrecps2 : ∀ p ∈ recps1.val, p.val < arenaLen e1.names := by
            have hv := Layered.Check.vec_insert_zero hins
            intro p hp
            rw [hv, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact hnBound
            · exact (hpsD p hp').trans_le hnsLe
          exact ⟨hD', hgrowF, hrecps2, helimBound, legF2⟩
      obtain ⟨h4, hgrowF, hrecp4, helim4, leg6⟩ := hstepF
      have hgrow34 := (hgrow3.trans growD).trans hgrowF
      have hnsLe34 := arenaLen_le_of_extends h.store.keys.tables.1 h4.store.keys.tables.1 hgrow34.2.2.2.2.1
      have htmLe34 := arenaLen_le_of_extends h.store.terms.store.terms.store.packed
        h4.store.terms.store.terms.store.packed hgrow34.2.2.1.packed
      have hlvLe34 := arenaLen_le_of_extends h.store.terms.levels.mem h4.store.terms.levels.mem hgrow34.2.2.2.1
      have hwf4 : BlockInputsWF input7 inds.val ctors.val :=
        hwf.grow_bounds htmLe34 hlvLe34 hnsLe34
      obtain ⟨hgrow45, hcoreFin, hpackFin, hgenOk, legFin⟩ := flat_generate_stage45_twin h4 hwf4
        (fun sh hs o ho e n hn => (hsh sh hs o ho e n hn).trans_le htmLe34)
        (fun n hn => (hrecn n hn).trans_le hnsLe34)
        (fun n hn => fresh_names_extend (hfreshR n hn) h.store.keys (hrecn n hn) hgrow34)
        (fun ind hi => let ⟨x, hx⟩ := hformers ind hi; ⟨x, keepD _ _ hx⟩) hrecp4 (fun l hl => (hls l hl).trans_le hlvLe34) helim4 leg6 run
      exact ⟨hgrow34.trans hgrow45, hcoreFin, hpackFin, hgenOk, legFin⟩

private theorem flat_generate_stage2_twin {cfg : limits.Config} {s₀ cur out : parse.Input}
    {g : RepGhost} {rows : List Model.Row} {rowsMid : U32 → Option env.Decl}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params levels0 names0 : alloc.vec.Vec U32} {recnames : Slice U32}
    {unsafe_ rec1 : Bool} {np : Usize} {res1' : U32} {idx1 : alloc.vec.Vec U32}
    {saved_locals : alloc.vec.Vec (U32 × Option U32)} {saved_binders : alloc.vec.Vec (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (h : FlatGenState s₀ g rows rowsMid cur checks)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hps : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hpar : ∀ v ∈ params.val, v.val < termLen cur.t.scope)
    (hls : ∀ l ∈ levels0.val, l.val < arenaLen cur.t.u.levels)
    (hres : res1'.val < arenaLen cur.t.u.levels)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen cur.env.names)
    (hfreshR : ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName cur n row.name)
    (hformers : ∀ ind ∈ inds.val, ∃ x, rowsMid ind.d.«name» = some x)
    (hlocs : ∀ p ∈ saved_locals.val, p.1.val < termLen cur.t.scope ∧ ∀ v, p.2 = some v → v.val < termLen cur.t.scope)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (saveGenStage2Body cfg cur checks inds ctors ps params levels0 names0 recnames unsafe_ rec1 np res1' idx1
        saved_locals saved_binders).eval
      (saveGenStage2Body cfg cur checks inds ctors ps params levels0 names0 recnames unsafe_ rec1 np res1' idx1
        saved_locals saved_binders).entry q = .ok ((r, out, outStore), rest)) :
    ArenasExtend cur out ∧ NeutralFailCore s₀ out g rows ∧ BlockPackedFrame s₀ out ∧
      (∀ gen rec refl res idx, r = .Ok (gen, rec, refl, res, idx) →
        res = res1' ∧ idx = idx1 ∧
        CacheTracked out ∧
        (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap out.env.decls ind.d.«name» = .ok (some x)) ∧
        (∀ n d, g.rows n = some d → lookupDeclInMap out.env.decls n = .ok (some d)) ∧
        ∀ d ∈ gen.val, DeclNamesIn (arenaLen out.env.names) d ∧ DeclHandlesIn out.t d) ∧
      AllReplies (LegalReply pureClosures own) rest := by
  dsimp only [saveGenStage2Body] at run
  obtain ⟨ctx1, hctx1, run⟩ := body_bind_lift_ok run
  obtain ⟨c2, hc2, run⟩ := body_bind_lift_ok run
  unfold parse.views.Input.context at hctx1; cases Result.ok_injective hctx1
  simp only [lift] at hc2; cases Result.ok_injective hc2
  obtain ⟨⟨st1, _⟩, _, st1Run, run⟩ := body_bind_ok run
  obtain ⟨_, hst1P, hst1L, hst1M, leg1⟩ := h.stage_store_step legal st1Run
  obtain ⟨⟨t3, _⟩, _, t1Run, run⟩ := body_bind_ok run
  obtain ⟨rfl, leg2⟩ := save_take_terms_step leg1 t1Run
  obtain ⟨c3, hc3, run⟩ := body_bind_lift_ok run
  simp only [lift] at hc3; cases Result.ok_injective hc3
  obtain ⟨v1, hv1, run⟩ := body_bind_lift_ok run
  rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv1
  cases Result.ok_injective hv1
  obtain ⟨ck2, _, ck2Run, run⟩ := body_bind_ok run
  obtain ⟨tok2, hcont2, hwf2, hphys2, hhh2, hmode2, hhints2, hct2, hcev2, leg3⟩ :=
    h.checker_continuing_entry hst1P hst1L hst1M hps hlocs leg2 ck2Run
  obtain ⟨⟨checked, ck3⟩, _, cRun, run⟩ := body_bind_ok run
  obtain ⟨hpost3, leg4⟩ := check_ctors_twin_phys (rows := rowsMid) hwf2 hphys2 hhh2 hmode2 hhints2
    (fun c hc => by rw [hct2]; exact (hwf.2 c hc).1.1)
    (fun v hv => by rw [hct2]; exact hpar v (by simpa [alloc.vec.Vec.deref] using hv)) leg3 cRun
  obtain ⟨s8, hs8, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_locals1, hsl1, run⟩ := body_bind_lift_ok run
  obtain ⟨saved_binders1, _, run⟩ := body_bind_lift_ok run
  obtain ⟨⟨t4, checks2⟩, hinto2, run⟩ := body_bind_lift_ok run
  obtain ⟨h2, hgrow2, ht4Eq, _⟩ := h.of_checker_twin_phys hct2 hcev2 hphys2.names hpost3 hinto2
  cases checked with
  | Err _ =>
    obtain ⟨hret, rfl⟩ := body_lift_ok run
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
    exact ⟨hgrow2, h2.core, h2.packed, (fun _ _ _ _ _ hc => by cases hc), leg4⟩
  | Ok val2 =>
    obtain ⟨refl1, shapes⟩ := val2
    have hlocs1 : ∀ p ∈ saved_locals1.val, p.1.val < termLen t4.scope ∧
        ∀ v, p.2 = some v → v.val < termLen t4.scope := by
      unfold nbe.Engine.impl.locals at hs8; cases Result.ok_injective hs8
      have htv : saved_locals1.val = ck3.en.locals.val := by
        have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) ck3.en.locals.deref (fun _ _ => rfl)
        rw [hsl1, WP.spec_ok] at hsp
        exact (congrArg Slice.val hsp).symm.trans (vec_deref_val ck3.en.locals)
      rw [htv, ht4Eq]; exact hpost3.phys.1.locals
    have hshapes : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen t4.scope :=
      check_ctors_ok_shapes hcont2 hwf2 hphys2 hhh2 hct2 ht4Eq hwf hpar hls hres leg3 cRun
    have htmLe2 := arenaLen_le_of_extends h.store.terms.store.terms.store.packed
      h2.store.terms.store.terms.store.packed hgrow2.2.2.1.packed
    have hlvLe2 := arenaLen_le_of_extends h.store.terms.levels.mem h2.store.terms.levels.mem hgrow2.2.2.2.1
    have hwf3 : BlockInputsWF { cur with t := t4 } inds.val ctors.val :=
      hwf.grow_bounds htmLe2 hlvLe2 (Nat.le_refl _)
    obtain ⟨hgrow35, hcoreFin, hpackFin, hgenOk, legFin⟩ := flat_generate_stage3_twin h2 hwf3
      hps
      (fun v hv => (hpar v hv).trans_le htmLe2)
      (fun l hl => (hls l hl).trans_le hlvLe2)
      hshapes hrecn
      (fun n hn => fresh_names_extend (hfreshR n hn) h.store.keys (hrecn n hn) hgrow2)
      hformers hlocs1 leg4 run
    exact ⟨hgrow2.trans hgrow35, hcoreFin, hpackFin, hgenOk, legFin⟩

private theorem flat_stage1_ok_bounds {cfg : limits.Config} {s₀ cur : parse.Input}
    {g : RepGhost} {rows : List Model.Row} {rowsMid : U32 → Option env.Decl}
    {checks st0 : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {ps params idx1 : alloc.vec.Vec U32} {np : Usize} {unsafe_ : Bool} {res1' : U32}
    {t1 t2 : term.Terms} {ck0 ck1 : check.Checker} {own : Option InputId} {q mid0 mid1 : Cursor pureSignature}
    (h0 : FlatGenState s₀ g rows rowsMid { cur with t := t1 } checks)
    (hwfAt0 : BlockInputsWF { cur with t := t1 } inds.val ctors.val)
    (hpsIn : ∀ p ∈ ps.val, p.val < arenaLen cur.env.names)
    (hst0P : StorePhysOK st0 t1.scope cur.env.names)
    (hst0L : ArenaWF st0.u.levels) (hst0M : Layered.Nbe.LevelMapFlatOK st0.u)
    (ht2Eq : t2 = ck1.en.t) (leg3 : AllReplies (LegalReply pureClosures own) q)
    (ck0Run : (Twin.Body.Kernel.check.Checker.with_safety cfg t1 cur.env cur.context.deref st0 ps unsafe_).eval
      (Twin.Body.Kernel.check.Checker.with_safety cfg t1 cur.env cur.context.deref st0 ps unsafe_).entry q =
        .ok (ck0, mid0))
    (fRun : (Twin.Body.Kernel.inductive.check_formers_and_domains ck0 inds ctors np (alloc.vec.Vec.new U32)).eval
      (Twin.Body.Kernel.inductive.check_formers_and_domains ck0 inds ctors np (alloc.vec.Vec.new U32)).entry mid0 =
        .ok ((.Ok (res1', idx1), ck1, params), mid1)) :
    (∀ v ∈ params.val, v.val < termLen t2.scope) ∧
      res1'.val < arenaLen t2.u.levels ∧ idx1.val.length = inds.val.length ∧
      (∀ l ∈ idx1.val, l.val < arenaLen t2.u.levels) := by
  have sec1Run := body_bind_eval_of
    (g := fun ck => Twin.Body.Kernel.inductive.check_formers_and_domains ck inds ctors np (alloc.vec.Vec.new U32))
    ck0Run fRun
  obtain ⟨b1, hsec1, ⟨tok1, hb1, _⟩, -⟩ :=
    check_formers_and_domains_section_accepted h0.termsFlat h0.store.levelMap h0.store.keys.tables.1
      h0.store.declMap h0.store.nameMap hst0L hst0M leg3 sec1Run ⟨(res1', idx1), rfl⟩
  have hb1' : b1 = (.Ok (res1', idx1), withTokenChecker tok1 ck1, params) := hb1
  subst hb1'
  obtain ⟨ck0s, hws0Src, hcfSrc⟩ := bind_eq_ok hsec1
  have hck0sPhys : EnginePhysOK rowsMid ck0s.en ∧ ck0s.en.t = t1 ∧ ck0s.en.env = cur.env := by
    have hws0 := hws0Src
    unfold check.Checker.with_safety at hws0
    obtain ⟨sel, hnl, hws0⟩ := bind_eq_ok hws0
    obtain ⟨en, hnew, hws0⟩ := bind_eq_ok hws0
    cases Result.ok_injective hws0
    have hsel : StorePhysOK sel t1.scope cur.env.names := by
      unfold nbe.Store.new_local_context at hnl
      iterate 3 obtain ⟨_, _, hnl⟩ := bind_eq_ok hnl
      cases Result.ok_injective hnl
      exact ⟨⟨hst0P.termsIn.1, hst0P.termsIn.2⟩, ⟨hst0P.names.lvlNames, hst0P.names.valNames⟩⟩
    obtain ⟨ht0, he0, -⟩ := engine_new_fields hnew
    exact ⟨engine_new_phys_ok h0.store.terms h0.store.termNames h0.store.envRows h0.store.envNames
      h0.store.keys h0.ctxNames hsel hpsIn (fun _ hc => by cases hc) hnew, ht0, he0⟩
  unfold inductive.check_formers_and_domains at hcfSrc
  obtain ⟨⟨rf, ckf, psf⟩, htf, hcfSrc⟩ := bind_eq_ok hcfSrc
  obtain ⟨hpf, hpref, _, hpsf, hokf⟩ := check_type_formers_frame hck0sPhys.1
    (fun ind hi => by rw [hck0sPhys.2.1]; exact (hwfAt0.1 ind hi).1)
    (by simp [alloc.vec.Vec.new]) htf
  cases rf with
  | Err _ => cases Result.ok_injective hcfSrc
  | Ok valf =>
    obtain ⟨resf, idxf⟩ := valf
    obtain ⟨hresf, hidxLen, hidxf⟩ := hokf resf idxf rfl
    obtain ⟨⟨rd, ckd⟩, hdom, hcfSrc⟩ := bind_eq_ok hcfSrc
    obtain ⟨hpd, hpred, _⟩ := check_ctor_param_domains_frame hpf
      (fun c hc => declHandlesIn_of_prefix (by rw [hck0sPhys.2.1]; exact (hwfAt0.2 c hc).1)
        hck0sPhys.1.terms.terms hpf.terms.terms hpref)
      (fun v hv => hpsf v (by simpa [alloc.vec.Vec.deref] using hv)) hdom
    cases rd with
    | Err _ => cases Result.ok_injective hcfSrc
    | Ok ud =>
      cases ud
      obtain ⟨h1', h23'⟩ := Prod.mk.inj (Result.ok_injective hcfSrc)
      obtain ⟨h2', h3'⟩ := Prod.mk.inj h23'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (core.result.Result.Ok.inj h1')
      subst h3'
      have htEq : ckd.en.t = t2 := by
        have := congrArg (fun c : check.Checker => c.en.t) h2'
        simpa [withTokenChecker, withToken, ht2Eq] using this
      have htmLeD := (terms_prefix_lens hpf.terms.terms hpd.terms.terms hpred).1
      have hlvLeD := (terms_prefix_lens hpf.terms.terms hpd.terms.terms hpred).2
      rw [← htEq]
      exact ⟨fun v hv => (hpsf v hv).trans_le htmLeD, hresf.trans_le hlvLeD, hidxLen,
        fun l hl => (hidxf l hl).trans_le hlvLeD⟩

/-- Direct-twin polling physical frame for flat `inductive::generate` outside a declaration save:
preserves `ArenasExtend`, `NeutralFailCore`, and `BlockPackedFrame` on both exits (cancellation
included), and on success yields `CacheTracked`, every former lookup, every pre-existing `g.rows`
lookup, and bounds on the generated recursors and universe levels. -/
theorem inductive_generate_twin_frame {cfg : limits.Config} {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {g : RepGhost} {rows : List Model.Row}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    {own : Option InputId} {q rest : Cursor pureSignature}
    (hstage : BlockStageCore s₀ g rows List.nil s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfreshR : ∀ n ∈ recnames.val, ∀ row ∈ rows, ¬ DenotesName s n row.name)
    (hstoreLevels : ArenaWF checks.u.levels) (hstoreMap : Layered.Nbe.LevelMapFlatOK checks.u)
    (legal : AllReplies (LegalReply pureClosures own) q)
    (run : (Twin.Body.Kernel.inductive.generate s cfg checks inds ctors recnames).eval
      (Twin.Body.Kernel.inductive.generate s cfg checks inds ctors recnames).entry q =
        .ok ((r, s', checks'), rest)) :
    ArenasExtend s s' ∧ NeutralFailCore s₀ s' g rows ∧ BlockPackedFrame s₀ s' ∧
    (∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      CacheTracked s' ∧ (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap s'.env.decls ind.d.«name» = .ok (some x)) ∧
      (∀ n d, g.rows n = some d → lookupDeclInMap s'.env.decls n = .ok (some d)) ∧
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧ ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  have h := FlatGenState.of_stage hstage hstoreLevels hstoreMap
  rw [Twin.Body.Kernel.inductive.generate.eq_body] at run
  obtain ⟨⟨r0, input1, checks1⟩, mid, innerRun, run⟩ := body_bind_ok run
  obtain ⟨r1, _, mapRun, run⟩ := body_bind_ok run
  obtain ⟨hret, rfl⟩ := body_lift_ok run
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
  have hinner : ArenasExtend s input1 ∧ NeutralFailCore s₀ input1 g rows ∧ BlockPackedFrame s₀ input1 ∧
      (∀ gen rec refl res idx, r0 = .Ok (gen, rec, refl, res, idx) →
        CacheTracked input1 ∧ (∀ ind ∈ inds.val, ∃ x, lookupDeclInMap input1.env.decls ind.d.«name» = .ok (some x)) ∧
        (∀ n d, g.rows n = some d → lookupDeclInMap input1.env.decls n = .ok (some d)) ∧
        (∀ d ∈ gen.val, DeclNamesIn (arenaLen input1.env.names) d ∧ DeclHandlesIn input1.t d) ∧
        res.val < arenaLen input1.t.u.levels ∧ ∀ lv ∈ idx.val, lv.val < arenaLen input1.t.u.levels) := by
    rw [Twin.Body.Kernel.inductive.generate_inner.eq_body] at innerRun
    obtain ⟨it0, hit0, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨m0, hm0, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨names0, hnames0, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨i1, hi1, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨i2, hi2, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨ps, hps, innerRun⟩ := body_bind_lift_ok innerRun
    have hi2Mem : i2 ∈ inds.val := List.mem_of_getElem? (Layered.Terms.slice_index_usize_val hi2)
    have hpsEq : ps.val = i2.d.params.val := by
      rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hps
      cases Result.ok_injective hps; rfl
    have hpsIn : ∀ p ∈ ps.val, p.val < arenaLen s.env.names := fun p hp =>
      (hwf.1 i2 hi2Mem).2.1.2.1 p (hpsEq ▸ hp)
    have hnames0In : ∀ n ∈ names0.val, n.val < arenaLen s.env.names := by
      unfold core.slice.Slice.iter at hit0; cases Result.ok_injective hit0
      simp only [core.iter.traits.iterator.Iterator.map.default] at hm0; cases Result.ok_injective hm0
      have hmv := Layered.Check.collect_map_slice (g := fun ind : inductive.Ind => ind.d.name)
        (fun c _ => ⟨c, rfl⟩) hnames0
      intro n hn
      rw [hmv, List.mem_map] at hn
      obtain ⟨ind, hind, rfl⟩ := hn
      exact (hwf.1 ind (by simpa [sliceRest] using hind)).2.1.1
    obtain ⟨⟨levels0, t0⟩, _, plRun, innerRun⟩ := body_bind_ok innerRun
    have hpl := term.Terms.param_levels_src h.store.terms.levels.mem h.store.levelMap legal plRun
    obtain ⟨_, prePl⟩ := body_prefix _ _ plRun
    have leg1 := allReplies_suffix (prePl ▸ legal)
    obtain ⟨h0, hgrow0, hls0⟩ := h.of_param_levels (fun p hp => hpsIn p (by simpa [alloc.vec.Vec.deref] using hp)) hpl
    obtain ⟨i3, _, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨ctx0, hctx0, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨c0, hc0, innerRun⟩ := body_bind_lift_ok innerRun
    unfold parse.views.Input.context at hctx0; cases Result.ok_injective hctx0
    simp only [lift] at hc0; cases Result.ok_injective hc0
    obtain ⟨⟨st0, _⟩, _, st0Run, innerRun⟩ := body_bind_ok innerRun
    obtain ⟨_, hst0P, hst0L, hst0M, leg2⟩ := h0.stage_store_step leg1 st0Run
    obtain ⟨⟨t1, _⟩, _, t0Run, innerRun⟩ := body_bind_ok innerRun
    obtain ⟨rfl, leg3⟩ := save_take_terms_step leg2 t0Run
    obtain ⟨c1, hc1, innerRun⟩ := body_bind_lift_ok innerRun
    simp only [lift] at hc1; cases Result.ok_injective hc1
    obtain ⟨v0, hv0, innerRun⟩ := body_bind_lift_ok innerRun
    rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl)] at hv0
    cases Result.ok_injective hv0
    obtain ⟨ck0, _, ck0Run, innerRun⟩ := body_bind_ok innerRun
    obtain ⟨hwf0, hphys0, _, hmode0, hhints0, hct0, hcev0, leg4⟩ :=
      h0.checker_with_safety_entry hst0P hst0L hst0M hpsIn leg3 ck0Run
    obtain ⟨⟨res1, ck1, params⟩, _, fRun, innerRun⟩ := body_bind_ok innerRun
    have hwfAt0 : BlockInputsWF { s with t := t1 } inds.val ctors.val :=
      ⟨fun i hi => ⟨declHandlesIn_of_prefix (hwf.1 i hi).1 h.store.terms h0.store.terms hgrow0.1, (hwf.1 i hi).2⟩,
       fun c hc => ⟨declHandlesIn_of_prefix (hwf.2 c hc).1 h.store.terms h0.store.terms hgrow0.1, (hwf.2 c hc).2⟩⟩
    obtain ⟨hpost1, leg5⟩ := check_formers_and_domains_twin_phys (rows := g.rows) hwf0 hphys0.terms hmode0 hhints0
      (fun c hc => by rw [hct0]; exact (hwfAt0.2 c hc).1.1)
      (by simp [alloc.vec.Vec.new]) leg4 fRun
    obtain ⟨s1, hs1, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨saved_locals, hsl, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨saved_binders, _, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨⟨t2, checks1⟩, hinto1, innerRun⟩ := body_bind_lift_ok innerRun
    obtain ⟨h1, hgrow1, ht2Eq, _⟩ := h0.of_checker_twin_phys hct0 hcev0 hphys0.names hpost1 hinto1
    cases res1 with
    | Err _ =>
      obtain ⟨hret, rfl⟩ := body_lift_ok innerRun
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
      exact ⟨hgrow0.trans hgrow1, h1.core, h1.packed, (fun _ _ _ _ _ hc => by cases hc)⟩
    | Ok val1 =>
      obtain ⟨res1', idx1⟩ := val1
      have hlocs0 : ∀ p ∈ saved_locals.val, p.1.val < termLen t2.scope ∧
          ∀ v, p.2 = some v → v.val < termLen t2.scope := by
        unfold nbe.Engine.impl.locals at hs1; cases Result.ok_injective hs1
        have htv : saved_locals.val = ck1.en.locals.val := by
          have hsp := alloc.slice.Slice.to_vec_spec (BuiltinClone (U32 × Option U32)) ck1.en.locals.deref (fun _ _ => rfl)
          rw [hsl, WP.spec_ok] at hsp
          exact (congrArg Slice.val hsp).symm.trans (vec_deref_val ck1.en.locals)
        rw [htv, ht2Eq]; exact hpost1.phys.1.locals
      obtain ⟨hpar1, hres1, hidxLen1, hidx1⟩ := flat_stage1_ok_bounds h0 hwfAt0 hpsIn hst0P hst0L hst0M
        ht2Eq leg3 ck0Run fRun
      obtain ⟨rec1, _, recRun, innerRun⟩ := body_bind_ok innerRun
      obtain ⟨_, preR⟩ := body_prefix _ _ recRun
      have leg6 := allReplies_suffix (preR ▸ leg5)
      obtain ⟨⟨r1, input1d⟩, _, d1Run, innerRun⟩ := body_bind_ok innerRun
      have hd1 := inductive.declare_checked_inductives_src h1.store.terms.levels.mem h1.store.keys.tables.1
        h1.store.nameMap h1.store.declMap h1.views.closures leg6 d1Run
      obtain ⟨_, preD1⟩ := body_prefix _ _ d1Run
      have leg7 := allReplies_suffix (preD1 ▸ leg6)
      have hwfAt1 : BlockInputsWF { s with t := t2 } inds.val ctors.val :=
        ⟨fun i hi => ⟨declHandlesIn_of_prefix (hwfAt0.1 i hi).1 h0.store.terms h1.store.terms hgrow1.1, (hwfAt0.1 i hi).2⟩,
         fun c hc => ⟨declHandlesIn_of_prefix (hwfAt0.2 c hc).1 h0.store.terms h1.store.terms hgrow1.1, (hwfAt0.2 c hc).2⟩⟩
      obtain ⟨rows1, h2, ht2, hn2, hgrow2, hformers2⟩ := h1.of_declare_checked_inductives hwfAt1
        (fun n hn => hnames0In n (by simpa [alloc.vec.Vec.deref] using hn)) hres1
        (fun l hl => hidx1 l (by simpa [alloc.vec.Vec.deref] using hl))
        (by simpa [alloc.vec.Vec.deref] using hidxLen1) hd1
      have hgrow02 := (hgrow0.trans hgrow1).trans hgrow2
      cases r1 with
      | Err _ =>
        obtain ⟨hret, rfl⟩ := body_lift_ok innerRun
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hret)
        exact ⟨hgrow02, h2.core, h2.packed, (fun _ _ _ _ _ hc => by cases hc)⟩
      | Ok u1 =>
        cases u1
        dsimp only at innerRun
        have hlvLe1 := arenaLen_le_of_extends h0.store.terms.levels.mem h1.store.terms.levels.mem hgrow1.2.2.2.1
        have hwf2 : BlockInputsWF input1d inds.val ctors.val :=
          ⟨fun i hi => by rw [ht2, hn2]; exact hwfAt1.1 i hi,
           fun c hc => by rw [ht2, hn2]; exact hwfAt1.2 c hc⟩
        obtain ⟨hgrow25, hcoreFin, hpackFin, hgenOk, _⟩ := flat_generate_stage2_twin
          (inds := inds) (ctors := ctors) (ps := ps) (params := params) (levels0 := levels0) (names0 := names0)
          (recnames := recnames) (unsafe_ := i3.d.unsafe_) (rec1 := rec1) (np := i1.params) (res1' := res1')
          (idx1 := idx1) (saved_locals := saved_locals) (saved_binders := saved_binders)
          h2 hwf2 (fun p hp => by rw [hn2]; exact hpsIn p hp)
          (fun v hv => by rw [ht2]; exact hpar1 v hv)
          (fun l hl => by rw [ht2]; exact (hls0 l hl).trans_le hlvLe1)
          (by rw [ht2]; exact hres1)
          (fun n hn => by rw [hn2]; exact hrecn n hn)
          (fun n hn => fresh_names_extend (hfreshR n hn) h.store.keys (hrecn n hn) hgrow02)
          (hformers2 rfl)
          (by rw [ht2]; exact hlocs0) leg7 innerRun
        refine ⟨hgrow02.trans hgrow25, hcoreFin, hpackFin, ?_⟩
        intro gen rec refl res idx hok
        obtain ⟨rfl, rfl, htrF, hfmF, hgrF, hdsF⟩ := hgenOk gen rec refl res idx hok
        obtain ⟨_, hstoreFin, _⟩ := hcoreFin.table
        have hlvLe25 := arenaLen_le_of_extends h2.store.terms.levels.mem hstoreFin.terms.levels.mem hgrow25.2.2.2.1
        exact ⟨htrF, hfmF, hgrF, hdsF,
          (show res.val < arenaLen input1d.t.u.levels by rw [ht2]; exact hres1).trans_le hlvLe25,
          fun lv hlv => (show lv.val < arenaLen input1d.t.u.levels by rw [ht2]; exact hidx1 lv hlv).trans_le hlvLe25⟩
  cases r0 with
  | Err _ =>
    obtain ⟨_, _, _, mapRun⟩ := body_bind_ok mapRun
    cases Result.ok_injective (body_lift_ok mapRun).1
    exact ⟨hinner.1, hinner.2.1, hinner.2.2.1, fun _ _ _ _ _ hc => by cases hc⟩
  | Ok _ =>
    cases Result.ok_injective (body_lift_ok mapRun).1
    exact hinner

end NestedTwinFrames

end Layered.Stateful
