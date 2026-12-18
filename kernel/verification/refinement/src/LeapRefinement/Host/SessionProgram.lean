module

public import LeapRefinement.Host.ActivationHistory
public import LeapRefinement.Host.SessionABI

/-! Entry programs for public session calls: the derived core of each call's kernel entry function, or the entry
function lifted whole when it reaches no host site. The program and its operands are fixed at entry. The observed
return and mutable writeback supply the result checked at exit. -/

@[expose] public section

namespace Leap.EndStatement

open Aeneas Aeneas.Std Kernel Leap.Host Leap.Host.Generated Leap.Host.Occurrence

noncomputable def sessionEntryCode (c : Leap.Statement.Call) (args : SessionArgs c) :
    EntryCode (Entry.abi (A := sessionABI) c args) := by
  cases c with
  | newInput threads => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.new threads) (Leap.Host.Generated.Body.Kernel.parse.Input.new.recovers threads)).body, fun p => p.2⟩
  | mkStrName _ pfx s => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.str_name args.val pfx (Leap.Statement.stringToStr s args.property)) (Leap.Host.Generated.Body.Kernel.parse.Input.str_name.recovers args.val pfx (Leap.Statement.stringToStr s args.property))).body, fun p => (p.1, p.2)⟩
  | mkNumName _ pfx k => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.num_name args pfx k) (Leap.Host.Generated.Body.Kernel.parse.Input.num_name.recovers args pfx k)).body, fun p => (p.1, p.2)⟩
  | level _ u => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.level args u) (Leap.Host.Generated.Body.Kernel.parse.Input.level.recovers args u)).body, fun p => (p.1, p.2)⟩
  | node _ e => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.node args e) (Leap.Host.Generated.Body.Kernel.parse.Input.node.recovers args e)).body, fun p => (p.1, p.2)⟩
  | declare _ d => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.declaration.Input.declare args d) (Leap.Host.Generated.Body.Kernel.declaration.Input.declare.recovers args d)).body, fun p => (p.1, p.2)⟩
  | flush _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.flush args) (Leap.Host.Generated.Body.Kernel.parse.Input.flush.recovers args)).body, fun p => (p.1, p.2)⟩
  | checkpoint _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint args) (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint.recovers args)).body, fun p => (p.2.2, p.2.1)⟩
  | commitCheckpoint _ _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.commit_checkpoint args.1 args.2) (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.commit_checkpoint.recovers args.1 args.2)).body, fun p => (p.1, p.2)⟩
  | rollbackCheckpoint _ _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.rollback args.1 args.2) (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.rollback.recovers args.1 args.2)).body, fun p => (p.1, p.2)⟩
  | whnfUnder _ params e n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.query.Input.whnf_under args.val (Leap.Statement.listToVec params args.property) e n) (Leap.Host.Generated.Body.Kernel.parse.query.Input.whnf_under.recovers args.val (Leap.Statement.listToVec params args.property) e n)).body, fun p => (p.1, p.2)⟩
  | inferUnder _ params e n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.query.Input.infer_under args.val (Leap.Statement.listToVec params args.property) e n) (Leap.Host.Generated.Body.Kernel.parse.query.Input.infer_under.recovers args.val (Leap.Statement.listToVec params args.property) e n)).body, fun p => (p.1, p.2)⟩
  | defEqUnder _ params a b n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.query.Input.is_def_eq_under args.val (Leap.Statement.listToVec params args.property) a b n) (Leap.Host.Generated.Body.Kernel.parse.query.Input.is_def_eq_under.recovers args.val (Leap.Statement.listToVec params args.property) a b n)).body, fun p => (p.1, p.2)⟩
  | releaseCheckingMemory _ => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.release_checking_memory args) (Leap.Host.Generated.Body.Kernel.parse.Input.release_checking_memory.recovers args)).body, fun p => (p.1, p.2)⟩
  | inspect _ op =>
    cases op with
    | getDecl n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.get_decl args n) (Leap.Host.Generated.Body.Kernel.parse.Input.get_decl.recovers args n)).body, fun p => p.1⟩
    | nameKey n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.name_key args n) (Leap.Host.Generated.Body.Kernel.parse.Input.name_key.recovers args n)).body, fun p => p.1⟩
    | nameText n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.name_text args n) (Leap.Host.Generated.Body.Kernel.parse.Input.name_text.recovers args n)).body, fun p => p.1⟩
    | nameCount => exact ⟨_, Body.lift (Kernel.parse.Input.name_count args), fun p => p.1⟩
    | getLevel l => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.get_level args l) (Leap.Host.Generated.Body.Kernel.parse.Input.get_level.recovers args l)).body, fun p => p.1⟩
    | getNode e => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.get_node args e) (Leap.Host.Generated.Body.Kernel.parse.Input.get_node.recovers args e)).body, fun p => p.1⟩
    | termCounts => exact ⟨_, Body.lift (Kernel.parse.Input.term_counts args), fun p => p.1⟩
    | visibleConstant n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.visible_constant args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.visible_constant.recovers args n)).body, fun p => p.1⟩
    | declared n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.declared args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.declared.recovers args n)).body, fun p => p.1⟩
    | repeated n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.repeated args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.repeated.recovers args n)).body, fun p => p.1⟩
    | viewGeneration => exact ⟨_, Body.lift (Kernel.parse.views.Input.view_generation args), fun p => p.1⟩
  | viewOp _ op =>
    cases op with
    | declarationName n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.declaration_name args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.declaration_name.recovers args n)).body, fun p => (p.1, p.2)⟩
    | displayName n => exact ⟨_, (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.display_name args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.display_name.recovers args n)).body, fun p => (p.1, p.2)⟩
  | takeRelease _ => exact ⟨_, Body.lift (parse.Input.take_large_checking_release args), fun p => (p.1, p.2)⟩

/-- All session entries preserve the original arm equation on every cursor and suffix. -/
theorem sessionEntry_eval_iff (ev : CallEvent) (args : SessionArgs ev.call)
    (out : SessionWriteback ev.call args ev.ret) (q rest : Cursor signature) :
    let entry := sessionEntryCode ev.call args
    let arm := armEquation ev (sessionArmWitness ev.call args ev.ret out)
    entry.body.eval entry.body.entry q = Result.ok (entry.pack ⟨ev.ret, out⟩, rest) ↔
      arm.body.core q = Result.ok (arm.value, rest) := by
  obtain ⟨c, pre, ret, post, obs⟩ := ev
  cases c with
  | newInput threads => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.new threads) (Leap.Host.Generated.Body.Kernel.parse.Input.new.recovers threads)).agrees q _ rest
  | mkStrName _ pfx s => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.str_name args.val pfx (Leap.Statement.stringToStr s args.property)) (Leap.Host.Generated.Body.Kernel.parse.Input.str_name.recovers args.val pfx (Leap.Statement.stringToStr s args.property))).agrees q _ rest
  | mkNumName _ pfx k => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.num_name args pfx k) (Leap.Host.Generated.Body.Kernel.parse.Input.num_name.recovers args pfx k)).agrees q _ rest
  | level _ u => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.level args u) (Leap.Host.Generated.Body.Kernel.parse.Input.level.recovers args u)).agrees q _ rest
  | node _ e => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.node args e) (Leap.Host.Generated.Body.Kernel.parse.Input.node.recovers args e)).agrees q _ rest
  | declare _ d => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.declaration.Input.declare args d) (Leap.Host.Generated.Body.Kernel.declaration.Input.declare.recovers args d)).agrees q _ rest
  | flush _ => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.flush args) (Leap.Host.Generated.Body.Kernel.parse.Input.flush.recovers args)).agrees q _ rest
  | checkpoint _ => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint args) (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.checkpoint.recovers args)).agrees q _ rest
  | commitCheckpoint _ _ => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.commit_checkpoint args.1 args.2) (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.commit_checkpoint.recovers args.1 args.2)).agrees q _ rest
  | rollbackCheckpoint _ _ => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.rollback args.1 args.2) (Leap.Host.Generated.Body.Kernel.parse.transaction.Input.rollback.recovers args.1 args.2)).agrees q _ rest
  | whnfUnder _ params e n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.query.Input.whnf_under args.val (Leap.Statement.listToVec params args.property) e n) (Leap.Host.Generated.Body.Kernel.parse.query.Input.whnf_under.recovers args.val (Leap.Statement.listToVec params args.property) e n)).agrees q _ rest
  | inferUnder _ params e n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.query.Input.infer_under args.val (Leap.Statement.listToVec params args.property) e n) (Leap.Host.Generated.Body.Kernel.parse.query.Input.infer_under.recovers args.val (Leap.Statement.listToVec params args.property) e n)).agrees q _ rest
  | defEqUnder _ params a b n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.query.Input.is_def_eq_under args.val (Leap.Statement.listToVec params args.property) a b n) (Leap.Host.Generated.Body.Kernel.parse.query.Input.is_def_eq_under.recovers args.val (Leap.Statement.listToVec params args.property) a b n)).agrees q _ rest
  | releaseCheckingMemory _ => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.release_checking_memory args) (Leap.Host.Generated.Body.Kernel.parse.Input.release_checking_memory.recovers args)).agrees q _ rest
  | inspect _ op =>
    cases op with
    | getDecl n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.get_decl args n) (Leap.Host.Generated.Body.Kernel.parse.Input.get_decl.recovers args n)).agrees q _ rest
    | nameKey n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.name_key args n) (Leap.Host.Generated.Body.Kernel.parse.Input.name_key.recovers args n)).agrees q _ rest
    | nameText n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.name_text args n) (Leap.Host.Generated.Body.Kernel.parse.Input.name_text.recovers args n)).agrees q _ rest
    | nameCount => exact Body.MatchesCore.lift (Kernel.parse.Input.name_count args) q _ rest
    | getLevel l => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.get_level args l) (Leap.Host.Generated.Body.Kernel.parse.Input.get_level.recovers args l)).agrees q _ rest
    | getNode e => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.Input.get_node args e) (Leap.Host.Generated.Body.Kernel.parse.Input.get_node.recovers args e)).agrees q _ rest
    | termCounts => exact Body.MatchesCore.lift (Kernel.parse.Input.term_counts args) q _ rest
    | visibleConstant n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.visible_constant args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.visible_constant.recovers args n)).agrees q _ rest
    | declared n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.declared args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.declared.recovers args n)).agrees q _ rest
    | repeated n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.repeated args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.repeated.recovers args n)).agrees q _ rest
    | viewGeneration => exact Body.MatchesCore.lift (Kernel.parse.views.Input.view_generation args) q _ rest
  | viewOp _ op =>
    cases op with
    | declarationName n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.declaration_name args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.declaration_name.recovers args n)).agrees q _ rest
    | displayName n => exact (BodyImplementation.mk (Leap.Host.Generated.Body.Kernel.parse.views.Input.display_name args n) (Leap.Host.Generated.Body.Kernel.parse.views.Input.display_name.recovers args n)).agrees q _ rest
  | takeRelease => exact Body.MatchesCore.lift _ q _ rest

/-- Completion of the public activation gives the session graph its consumed cursor. -/
theorem sessionEntry_bodyEq {p : Nat} (owner : Activation p) (ev : CallEvent)
    (args : SessionArgs ev.call) (out : SessionWriteback ev.call args ev.ret)
    (inner : List (Label sessionABI p))
    (done_ : (sessionEntryCode ev.call args).body.finished (bindEvents owner inner)
      ((sessionEntryCode ev.call args).pack ⟨ev.ret, out⟩)) :
    BodyEq ev (sessionArmWitness ev.call args ev.ret out) (cursorFor owner inner) := by
  apply (sessionEntry_eval_iff ev args out _ []).1
  simpa only [bindEvents_replies, List.append_nil] using Body.finished_eval done_ []

/-- The public session body uses the replies between this activation's entry and return. -/
theorem sessionEntry_replay_bodyEq {p : Nat} {code : CodeTable sessionABI}
    {ops : PublicOps sessionABI p} {atom s t prior inner later} {owner : Activation p}
    (ev : CallEvent) (args : SessionArgs ev.call) (out : SessionWriteback ev.call args ev.ret)
    (entry : code (.abi ev.call args) = sessionEntryCode ev.call args)
    (run : BoundaryReplay ops atom [] s (prior ++ ⟨owner, .enterABI ev.call args⟩ ::
      (inner ++ ⟨owner, .leaveABI ev.call args ev.ret out⟩ :: later)) t)
    (initial : s.activations = Activations.empty code) :
    BodyEq ev (sessionArmWitness ev.call args ev.ret out) (cursorFor owner inner) := by
  have done_ := run.finished_between initial
  unfold FinishedAt at done_
  rw [entry] at done_
  exact sessionEntry_bodyEq owner ev args out inner done_

end Leap.EndStatement
