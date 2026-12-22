import Layered.Stateful.KeyDispatch
import Layered.Stateful.TermsBackingP

/-! # Evaluator and wrapper term-store backing preservation on Twin runs

Proves term-store backing and level-map flat preservation (`TermsFit`) across all 149 mutual
members of `nbe.reduction.Engine.scoped_whnf`, all 4 mutual members of `nbe.Engine.quote`, and
the six `nbe.Engine` entry wrappers (`eval_term`, `types_agree`, `infer_term`, `read_back`,
`check_decl_type`, `check_decl_value`). Because `TermsBackingInternal` is not opened here,
`nbe.Store.u` (`term.Universes`) carries no backing obligation and only `Engine.t` is tracked.
-/

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Host Leap.Host.Accessors Leap.Statement Leap.Host.PureRun
open Leap.Host.Occurrence (Body MBody)
open Layered.Check Layered.Stateful Layered.Session Layered.Stateful.BackingKey
open Lean Elab Tactic Meta Command

set_option autoImplicit false

noncomputable section

namespace Layered.Stateful.BackingKey

derive_source_backing Kernel.nbe.region.Engine.insert_nat_id
derive_source_backing Kernel.nbe.region.Engine.insert_head
derive_source_backing Kernel.nbe.region.Engine.set_whnf
derive_source_backing Kernel.nbe.region.Engine.set_red
derive_source_backing Kernel.nbe.region.Engine.insert_literal
derive_source_backing Kernel.nbe.region.Engine.insert_subst_id
derive_source_backing Kernel.nbe.region.Engine.insert_var
derive_source_backing Kernel.nbe.region.Engine.insert_sort
derive_source_backing Kernel.nbe.region.Engine.insert_eval_region
derive_source_backing Kernel.nbe.region.Engine.insert_closure
derive_source_backing Kernel.nbe.region.Engine.insert_unfolded
derive_source_backing Kernel.nbe.region.Engine.record_congruence_region
derive_source_backing Kernel.nbe.region.Engine.insert_conv_verdict
derive_source_backing Kernel.nbe.region.Engine.insert_prop
derive_source_backing Kernel.nbe.region.Engine.insert_checked
derive_source_backing Kernel.nbe.region.Engine.insert_type
derive_source_backing Kernel.nbe.region.Engine.insert_infer
derive_source_backing Kernel.nbe.region.Engine.record_expensive_whnf

derive_source_backing Kernel.nbe.Engine.absent_pair_loop
derive_source_backing Kernel.nbe.Engine.push
derive_source_backing Kernel.nbe.Engine.nat
derive_source_backing Kernel.nbe.Engine.sort
derive_source_backing Kernel.nbe.Engine.fresh
derive_source_backing Kernel.nbe.Engine.neutral_apply_head_inner
derive_source_backing Kernel.nbe.Engine.neutral_apply_head_scratch
derive_source_backing Kernel.nbe.Engine.neutral_apply_head
derive_source_backing Kernel.nbe.Engine.neutral_apply_slice_inner
derive_source_backing Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_source_backing Kernel.nbe.Engine.neutral_apply_slice
derive_source_backing Kernel.nbe.Engine.apply_stuck
derive_source_backing Kernel.nbe.Engine.fail_depth_limit
derive_source_backing Kernel.nbe.Engine.take_failure
derive_source_backing Kernel.nbe.Engine.extend_inner_loop
derive_source_backing Kernel.nbe.Engine.extend_inner
derive_source_backing Kernel.nbe.Engine.extend_scratch
derive_source_backing Kernel.nbe.Engine.extend
derive_source_backing Kernel.nbe.Engine.eval_under_args_mut_loop
derive_source_backing Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_source_backing Kernel.nbe.Engine.complete_env_loop0
derive_source_backing Kernel.nbe.Engine.complete_env_loop1
derive_source_backing Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_source_backing Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_source_backing Kernel.nbe.Engine.prune_sparse_loop0
derive_source_backing Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_source_backing Kernel.nbe.Engine.sparse_key_loop1
derive_source_backing Kernel.nbe.Engine.closed_loop_loop
derive_source_backing Kernel.nbe.Engine.finish_increment_pending_loop
derive_source_backing Kernel.nbe.Engine.whnf_walk_loop0
derive_source_backing Kernel.nbe.Engine.whnf_walk_loop1
derive_source_backing Kernel.nbe.Engine.nat_from_whnf_loop1
derive_source_backing Kernel.nbe.reduction.Engine.scoped_whnf_loop
derive_source_backing Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_source_backing Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_source_backing Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_source_backing Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_source_backing Kernel.nbe.Engine.conv_loop

derive_source_backing Kernel.nbe.Engine.fail_str
derive_source_backing Kernel.nbe.Engine.fail_lookup
derive_source_backing Kernel.nbe.Engine.list
derive_source_backing Kernel.nbe.Engine.intern_frame_one_inner
derive_source_backing Kernel.nbe.Engine.intern_frame_one_scratch
derive_source_backing Kernel.nbe.Engine.intern_frame_one
derive_source_backing Kernel.nbe.Engine.intern_frame_inner
derive_source_backing Kernel.nbe.Engine.intern_frame_scratch
derive_source_backing Kernel.nbe.Engine.intern_frame
derive_source_backing Kernel.nbe.Engine.closed_loop
derive_source_backing Kernel.nbe.Engine.closed
derive_source_backing Kernel.nbe.Engine.sparse_frame
derive_source_backing Kernel.nbe.Engine.complete_env
derive_source_backing Kernel.nbe.Engine.prune_sparse
derive_source_backing Kernel.nbe.Engine.masked_key
derive_source_backing Kernel.nbe.Engine.prune

derive_source_backing Kernel.nbe.region.Engine.truncate_to_frame
derive_source_backing Kernel.nbe.region.Engine.exit_conv_region_loop
derive_source_backing Kernel.nbe.region.Engine.exit_conv_region
derive_source_backing Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_source_backing Kernel.nbe.region.Engine.set_domain
derive_source_backing Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
derive_source_backing Kernel.nbe.region.Engine.reinstall_plan_loop0
derive_source_backing Kernel.nbe.region.Engine.reinstall_plan_loop1
derive_source_backing Kernel.nbe.region.Engine.reinstall_plan
derive_source_backing Kernel.nbe.region.Engine.transfer_region_loop2
derive_source_backing Kernel.nbe.region.Engine.transfer_region_loop3
derive_source_backing Kernel.nbe.region.Engine.transfer_region_loop4
derive_source_backing Kernel.nbe.region.Engine.transfer_region
derive_source_backing Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_source_backing Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_source_backing Kernel.nbe.region.Engine.exit_whnf_region
derive_source_backing Kernel.nbe.region.Engine.checkpoint_region
derive_source_backing Kernel.nbe.region.Engine.open_region
derive_source_backing Kernel.nbe.region.Engine.maybe_open_region
derive_source_backing Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_source_backing Kernel.nbe.Engine.conv_inner_loop0_loop0


/-! ### Mutual evaluator (`scoped_whnf` and `quote`) and `Engine` wrappers -/

abbrev EIn := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.In
abbrev EOut := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.Out
abbrev eMembers := Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members

@[instance_reducible] def memberInput (i : Fin 149) : Fits (EIn i) := (key_carrier% Fits EIn) i
@[instance_reducible] def memberOutput (i : Fin 149) : Fits (EOut i) := (key_carrier% Fits EOut) i


def MemberSpec (o : Option InputId) (i : Fin 149) (x : EIn i) (q : Cursor pureSignature)
    (out : EOut i) (rest : Cursor pureSignature) : Prop :=
  (∃ u, q = u ++ rest) ∧
  (AllReplies (LegalReply pureClosures o) q →
    ∀ k, @Fits.fits _ (memberInput i) k x → @Fits.fits _ (memberOutput i) k out)

private abbrev QIn := Twin.Body.Kernel.nbe.Engine.quote.In
private abbrev QOut := Twin.Body.Kernel.nbe.Engine.quote.Out
private abbrev qMembers := Twin.Body.Kernel.nbe.Engine.quote.members
@[instance_reducible] def quoteInput (i : Fin 4) : Fits (QIn i) := (key_carrier% Fits QIn) i
@[instance_reducible] def quoteOutput (i : Fin 4) : Fits (QOut i) := (key_carrier% Fits QOut) i

def QuoteSpec (o : Option InputId) (i : Fin 4) (x : QIn i) (q : Cursor pureSignature)
    (out : QOut i) (rest : Cursor pureSignature) : Prop :=
  (∃ u, q = u ++ rest) ∧
  (AllReplies (LegalReply pureClosures o) q →
    ∀ k, @Fits.fits _ (quoteInput i) k x → @Fits.fits _ (quoteOutput i) k out)

abbrev ScopeBacking (o : Option InputId) :=
  ∀ {i x q out rest},
    (Body.mutual eMembers i x).eval (Body.mutual eMembers i x).entry q = .ok (out, rest) →
    MemberSpec o i x q out rest

abbrev QuoteBacking (o : Option InputId) :=
  ∀ {i x q out rest},
    (Body.mutual qMembers i x).eval (Body.mutual qMembers i x).entry q = .ok (out, rest) →
    QuoteSpec o i x q out rest

derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.import_level
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_level
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.const_levels
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.subst_list
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.impl.known
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.named
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.exact_vars
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.unknown_decl
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.decl
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.constant
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.sparse_key
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.nat_constructor
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_slow
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.fast_key_env_inline
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.levels_eq
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.absent_pair
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain_loop0
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.congruent_chain
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.check_proj_opaque
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom_loop
derive_body_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.same_opaque_atom

elab "derive_backing_members " membersName:ident specName:ident inputName:ident count:num : command => do
  let group ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo membersName)
  let names ← liftTermElabM do
    let some value := (← getConstInfo group).value? | throwError "missing group body"
    Layered.Stateful.KeyDispatch.keyMemberNames value
  unless names.size == count.getNat do throwError "wrong number of members ({names.size})"
  for i in [:names.size] do
    let memberName := names[i]!
    let idxIdent := mkIdent (memberName.getPrefix ++ `index)
    let step := mkIdent (membersName.getId ++ Name.mkSimple s!"backingMember{i}")
    let body := mkIdent memberName
    elabCommand (← `(command|
      private theorem $step (o : Option InputId) (x : $inputName $idxIdent) :
          Leap.Host.Occurrence.MBodySpec ($specName o) ($specName o $idxIdent x) ($membersName $idxIdent x) := by
        intro cc ih q out rest run
        refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
          fun legal k held => ?_⟩
        rw [key_member_eq% $membersName $idxIdent $body] at run
        key_member_run run $body x
        keep_backing_member run ih legal k))

derive_backing_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members MemberSpec EIn 149

elab "close_scoped_backing_members " group:ident : tactic => withMainContext do
  let oExpr ← getFVarFromUserName `o
  let groupName ← realizeGlobalConstNoOverloadWithInfo group
  let some value := (← getConstInfo groupName).value? | throwError "missing group body"
  let names ← Layered.Stateful.KeyDispatch.keyMemberNames value
  let proof ← Layered.Stateful.KeyDispatch.evaluatorFamily (← getMainTarget) fun owner => do
    let some i := names.idxOf? (owner ++ `member) | throwError "unknown member {owner}"
    let memberId := mkIdent (group.getId ++ Name.mkSimple s!"backingMember{i}")
    let frameDecl ← realizeGlobalConstNoOverloadWithInfo memberId
    return mkApp (mkConst frameDecl) oExpr
  closeMainGoal `close_scoped_backing_members proof

theorem scopeBackingFrame (o : Option InputId) : ScopeBacking o := by
  intro i x q out rest run
  refine Body.mutual_spec (spec := MemberSpec o) eMembers ?_ i x q out rest run
  close_scoped_backing_members Leap.Host.Twin.Body.Kernel.nbe.reduction.Engine.scoped_whnf.members

private theorem backingQuoteMember_0 (o : Option InputId) (x : QIn 0) :
    Leap.Host.Occurrence.MBodySpec (QuoteSpec o) (QuoteSpec o 0 x) (qMembers 0 x) := by
  intro cc ih q out rest run
  refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
    fun legal k held => ?_⟩
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.member at run
  keep_backing_member run ih legal k

private theorem backingQuoteMember_1 (o : Option InputId) (scopeBacking : ScopeBacking o) (x : QIn 1) :
    Leap.Host.Occurrence.MBodySpec (QuoteSpec o) (QuoteSpec o 1 x) (qMembers 1 x) := by
  intro cc ih q out rest run
  refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
    fun legal k held => ?_⟩
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once.member at run
  keep_backing_member run ih legal k

private theorem backingQuoteMember_2 (o : Option InputId) (scopeBacking : ScopeBacking o) (x : QIn 2) :
    Leap.Host.Occurrence.MBodySpec (QuoteSpec o) (QuoteSpec o 2 x) (qMembers 2 x) := by
  intro cc ih q out rest run
  refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
    fun legal k held => ?_⟩
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote_body.member at run
  keep_backing_member run ih legal k

private theorem backingQuoteMember_3 (o : Option InputId) (x : QIn 3) :
    Leap.Host.Occurrence.MBodySpec (QuoteSpec o) (QuoteSpec o 3 x) (qMembers 3 x) := by
  intro cc ih q out rest run
  refine ⟨mbody_evalWith_prefix (fun i x q' o' r' h => (ih i x q' o' r' h).1) _ _ run,
    fun legal k held => ?_⟩
  change (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member x).evalWith cc
    (Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member x).entry q = .ok (out, rest) at run
  unfold Leap.Host.Twin.Body.Kernel.nbe.Engine.quote.closure.Insts.CoreOpsFunctionFnOnceTupleMut3EngineResultU32Fail.call_once_loop1.member at run
  keep_backing_member run ih legal k

theorem quoteBackingFromScope (o : Option InputId) (scopeBacking : ScopeBacking o) : QuoteBacking o := by
  intro i x q out rest run
  refine Body.mutual_spec (spec := QuoteSpec o) qMembers ?_ i x q out rest run
  intro j
  fin_cases j
  · exact backingQuoteMember_0 o
  · exact backingQuoteMember_1 o scopeBacking
  · exact backingQuoteMember_2 o scopeBacking
  · exact backingQuoteMember_3 o

elab "derive_scoped_backing " fn:ident : command => do
  let callee ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let inputs ← liftTermElabM do forallTelescope (← inferType (mkConst callee)) fun xs _ => pure xs.size
  let args := (List.range inputs).toArray.map fun i => mkIdent (Name.mkSimple s!"arg{i}")
  let declName := mkIdent (`_root_ ++ bodyFrameName callee)
  let scope := mkIdent `scopeBacking
  let quoteId := mkIdent `quoteBacking
  elabCommand (← `(command|
    theorem $declName:ident : body_backing_spec $fn := by
      intro o key $args:ident* q rest out legal run held
      have $scope:ident : ScopeBacking o := scopeBackingFrame o
      have $quoteId:ident : QuoteBacking o := quoteBackingFromScope o $scope
      keep_backing_body run legal))

derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.ty_value
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.check_telescope_inner
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.check_telescope
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.check_value_binders
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.check_value
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry_loop
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.Engine.conv_entry
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.diagnostic.diagnostic_expr
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.diagnostic.build_diagnostic
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.diagnostic.exception_loop0
derive_scoped_backing Leap.Host.Twin.Body.Kernel.nbe.diagnostic.exception

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_term.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.eval_term := by
  intro o key en v q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.types_agree.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.types_agree := by
  intro o key en a b q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_term.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.infer_term := by
  intro o key en check v q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.read_back.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.read_back := by
  intro o key en v q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.check_decl_type.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.check_decl_type := by
  intro o key en ty q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.check_decl_value.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.check_decl_value := by
  intro o key en v ty q rest out legal run held
  have scopeBacking : ScopeBacking o := scopeBackingFrame o
  have quoteBacking : QuoteBacking o := quoteBackingFromScope o scopeBacking
  keep_backing_body run legal

theorem Leap.Host.Twin.Body.Kernel.nbe.Engine.is_level_zero.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.nbe.Engine.is_level_zero := by
  intro o key en l q rest out legal run held
  rw [Twin.Body.Kernel.nbe.Engine.is_level_zero.eq_body] at run
  exact Leap.Host.Twin.Body.Kernel.nbe.Engine.level_eq.backing_body_frame
    o key en l 0#u32 q rest out legal run held

theorem Leap.Host.Twin.Body.Kernel.check.check_typed.backing_body_frame :
    body_backing_spec Leap.Host.Twin.Body.Kernel.check.check_typed := by
  intro o key en d value isThm q rest out legal run held
  keep_backing_body run legal

end Layered.Stateful.BackingKey

namespace Layered.Stateful

/-- Any returning run of `check.check_typed` on a legal cursor preserves term-store backing and
exact level-map flat backing, unconditionally on the verdict. -/
theorem check_typed_backingP
    {o : Option InputId} {q rest : Cursor pureSignature}
    {en en' : nbe.Engine} {d : env.Decl} {value : Option U32} {isThm : Bool}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : let b := Twin.Body.Kernel.check.check_typed en d value isThm
      b.eval b.entry q = .ok ((r, en'), rest)) :
    Layered.Stateful.TermsBackingKept en.t en'.t ∧ Layered.Session.MapKeep en.t en'.t := by
  have fit := BackingKey.Leap.Host.Twin.Body.Kernel.check.check_typed.backing_body_frame
    o (BackingKey.termsBackingKey en.t) en d value isThm q rest (r, en') legal run
    (BackingKey.TermsFit.self en.t)
  exact BackingKey.TermsFit.to_kept_map fit.2

end Layered.Stateful
