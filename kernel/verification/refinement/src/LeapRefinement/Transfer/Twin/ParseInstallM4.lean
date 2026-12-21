module

public import LeapRefinement.Transfer.Twin.ParseViews
import LeapRefinement.Transfer.AgreePost
import LeapRefinement.Host.Twin.Bodies.L000_0
import LeapRefinement.Host.Twin.Bodies.L000_1
import LeapRefinement.Host.Twin.Bodies.L000_5
import LeapRefinement.Host.Twin.Bodies.L000_9
import LeapRefinement.Host.Twin.Bodies.L003_4
import LeapRefinement.Host.Twin.Bodies.L004_5
import LeapRefinement.Host.Twin.Bodies.L004_6
import LeapRefinement.Host.Twin.Recovers.L000_0
import LeapRefinement.Host.Twin.Recovers.L000_1
import LeapRefinement.Host.Twin.Recovers.L000_5
import LeapRefinement.Host.Twin.Recovers.L000_9
import LeapRefinement.Host.Twin.Recovers.L003_4
import LeapRefinement.Host.Twin.Recovers.L004_5
import LeapRefinement.Host.Twin.Recovers.L004_6

/-! Source transfers for the name and dependency reads used by declaration installation. -/

@[expose] public section

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors

/-- A legal run of dependency lookup gives the source's visibility verdict or declaration. -/
theorem parse.views.Input.get_dependency_src {s : parse.Input} {n : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (names : ArenaWF s.env.names)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.get_dependency s n).eval
      (Twin.Body.Kernel.parse.views.Input.get_dependency s n).entry q = ok (out, rest)) :
    parse.views.Input.get_dependency s n = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.get_dependency.eq_body] at run
  rw [parse.views.Input.get_dependency.eq_def, parse.views.Input.check_dependency_visibility.eq_def]
  obtain ⟨answer, mid, visibility, finish⟩ := body_bind_ok run
  obtain ⟨_, preVisibility⟩ := body_prefix _ _ visibility
  have legalMid := allReplies_suffix (preVisibility ▸ legal)
  rw [Twin.Body.Kernel.parse.views.Input.check_dependency_visibility.eq_body] at visibility
  obtain ⟨visible, _, visibleRun, afterVisible⟩ := body_bind_ok visibility
  rw [parse.views.ModuleViews.visible_src closures legal visibleRun, bind_ok]
  by_cases yes : visible = true
  · rw [ite_eq_left yes, bind_ok]
    have answerEq := Result.ok_injective (body_lift_ok ((body_dite_pos yes).symm.trans afterVisible)).1
    subst answer
    exact env.Environment.get_src declMap names legalMid finish
  · rw [ite_eq_right yes]
    replace afterVisible := (body_dite_neg yes).symm.trans afterVisible
    obtain ⟨_, pre⟩ := body_prefix _ _ visibleRun
    obtain ⟨err, _, report, afterVisible⟩ := body_bind_ok afterVisible
    rw [env.Environment.unknown_constant_src names (allReplies_suffix (pre ▸ legal)) report, bind_ok]
    have answerEq := Result.ok_injective (body_lift_ok afterVisible).1
    subst answer
    rw [bind_ok]
    exact (body_lift_ok finish).1

theorem parse.Input.literal_dependencies_loop_src {s : parse.Input} {iter : core.slice.iter.Iter Str}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (names : ArenaWF s.env.names)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.literal_dependencies_loop iter s).eval
      (Twin.Body.Kernel.parse.Input.literal_dependencies_loop iter s).entry q = ok (out, rest)) :
    parse.Input.literal_dependencies_loop iter s = ok out := by
  rw [Twin.Body.Kernel.parse.Input.literal_dependencies_loop.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : core.slice.iter.Iter Str × parse.Input)
      q (out : core.result.Result Unit (error_ast.Error error.Diagnostic)) (_ : Cursor pureSignature) =>
      p.2 = s → AllReplies (LegalReply pureClosures o) q →
        parse.Input.literal_dependencies_loop p.1 p.2 = ok out)
    _ ?_ () (iter, s) q out rest run rfl legal
  intro _ ⟨iter, input⟩ cc ih cursor out tail run same legal
  dsimp only at same run ⊢
  subst input
  obtain ⟨⟨text, it⟩, iterRun, afterIter⟩ := bind_lift_ok run
  rw [parse.Input.literal_dependencies_loop.eq_def, iterRun, bind_ok]
  simp only [Aeneas.Std.uncurry_apply_pair]
  cases text with
  | none => exact (MBody.evalWith_lift_ok afterIter).1
  | some text =>
    obtain ⟨nm, mid, lookup, afterLookup⟩ := bind_body_ok afterIter
    dsimp only
    rw [parse.views.Input.spelling_src
      (fun _ hm => by cases Result.ok_injective hm; exact nameMap)
      (fun _ hm => by cases Result.ok_injective hm; exact declMap) closures legal lookup, bind_ok]
    have legalMid : AllReplies (LegalReply pureSessionProgram.closures o) mid := by
      obtain ⟨_, rfl⟩ := body_prefix _ _ lookup
      exact allReplies_suffix legal
    by_cases missing : core.option.Option.is_none nm = true
    · replace afterLookup := (evalWith_dite_pos missing).symm.trans afterLookup
      rw [ite_eq_left missing]
      obtain ⟨m, mapRun, afterMap⟩ := bind_lift_ok afterLookup
      obtain ⟨_, mid', fallback, afterFallback⟩ := bind_body_ok afterMap
      have mapEq : m = s.env.name_map.deref := (Result.ok_injective mapRun).symm
      subst m
      rw [mapRun, bind_ok, mapGet_Arc_Str_U32_Global_ArcStr_BorrowArc_PairArcStrU32
        nameMap legalMid fallback, bind_ok]
      obtain ⟨resolved, resolveRun, afterResolve⟩ := bind_lift_ok afterFallback
      rw [resolveRun, bind_ok]
      cases resolved with
      | Err _ => exact (MBody.evalWith_lift_ok afterResolve).1
      | Ok n =>
        have legalFallback : AllReplies (LegalReply pureSessionProgram.closures o) mid' := by
          obtain ⟨_, rfl⟩ := body_prefix _ _ fallback
          exact allReplies_suffix legalMid
        obtain ⟨dep, afterDep, depRun, depTail⟩ := bind_body_ok afterResolve
        dsimp only
        rw [parse.views.Input.get_dependency_src declMap closures names legalFallback depRun, bind_ok]
        cases dep with
        | Err _ => exact (MBody.evalWith_lift_ok depTail).1
        | Ok _ =>
          have legalDep : AllReplies (LegalReply pureSessionProgram.closures o) afterDep := by
            obtain ⟨_, rfl⟩ := body_prefix _ _ depRun
            exact allReplies_suffix legalFallback
          obtain ⟨_, _, unknownRun, finish⟩ := bind_body_ok depTail
          dsimp only
          rw [env.Environment.unknown_constant_src names legalDep unknownRun, bind_ok]
          exact (MBody.evalWith_lift_ok finish).1
    · replace afterLookup := (evalWith_dite_neg missing).symm.trans afterLookup
      rw [ite_eq_right missing]
      exact ih () (it, s) _ _ _ (MBody.evalWith_call_ok afterLookup)
        rfl legalMid

theorem parse.Input.literal_dependencies_src {s : parse.Input} {spellings : Slice Str}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (nameMap : ∀ fm, (alloc.sync.Arc.deref s.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (declMap : ∀ fm, (alloc.sync.Arc.deref s.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (closures : ∀ current, s.views.current = some current →
      FlatBaseOK GetKind.VecU64.kind.record s.views.closures)
    (names : ArenaWF s.env.names)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.Input.literal_dependencies s spellings).eval
      (Twin.Body.Kernel.parse.Input.literal_dependencies s spellings).entry q = ok (out, rest)) :
    s.literal_dependencies spellings = ok out := by
  rw [Twin.Body.Kernel.parse.Input.literal_dependencies.eq_body] at run
  rw [parse.Input.literal_dependencies.eq_def]
  obtain ⟨_, iterRun, scan⟩ := body_bind_lift_ok run
  rw [iterRun, bind_ok]
  exact parse.Input.literal_dependencies_loop_src nameMap declMap closures names legal scan

/-- `Input::artifact_has_copy_component` delegates to `parse.views.has_copy_component`. -/
theorem parse.views.Input.artifact_has_copy_component_src {s : parse.Input} {nm : U32}
    {o : Option InputId} {q rest : Cursor pureSignature} {out : Bool}
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.artifact_has_copy_component s nm).eval
      (Twin.Body.Kernel.parse.views.Input.artifact_has_copy_component s nm).entry q = ok (out, rest)) :
    parse.views.Input.artifact_has_copy_component s nm = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.artifact_has_copy_component.eq_body] at run
  unfold parse.views.Input.artifact_has_copy_component
  exact parse.views.has_copy_component_src keys legal run

private theorem mapContainsKey_PairU32U32_agree {own : Option InputId}
    {m : storage.Map U32 U32} {key : U32} :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Map.contains_key.U32_EqU32_Blanket_PairU32U32 m key).eval
        (Twin.Body.Kernel.storage.Map.contains_key.U32_EqU32_Blanket_PairU32U32 m key).entry) := by
  rw [Twin.Body.Kernel.storage.Map.contains_key.U32_EqU32_Blanket_PairU32U32.eq_body]
  exact PrefixAgreement.bind mapGet_PairU32U32_agree fun _ _ _ _ => PrefixAgreement.lift

private theorem getWithTail_NameKey_agree {own : Option InputId}
    {b : storage.Base env.NameKey} {i : Usize} {tail : Slice env.NameKey}
    (hb : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord b) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.get_with_tail.i997096790.LeapRefinement.Host.Twin.Bodies.L000_1 b i tail).eval
        (Twin.Body.Kernel.storage.Base.get_with_tail.i997096790.LeapRefinement.Host.Twin.Bodies.L000_1 b i tail).entry) := by
  intro q v rest h hq
  rw [Twin.Body.Kernel.storage.Base.get_with_tail.i997096790.LeapRefinement.Host.Twin.Bodies.L000_1.eq_body] at h
  obtain ⟨vo, _, h⟩ := body_bind_lift_ok h
  cases vo with
  | none =>
    obtain ⟨_, _, h⟩ := body_bind_lift_ok h
    obtain ⟨o1, _, h⟩ := body_bind_lift_ok h
    cases o1 with
    | none => exact (get_packed_replay .NameKey hb hq h).2
    | some _ => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
  | some _ => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩

private theorem getWithTail_ArcStr_agree {own : Option InputId}
    {b : storage.Base (alloc.sync.Arc Str)} {i : Usize} {tail : Slice (alloc.sync.Arc Str)}
    (hb : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord b) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.storage.Base.get_with_tail.i2257062408.LeapRefinement.Host.Twin.Bodies.L000_9 b i tail).eval
        (Twin.Body.Kernel.storage.Base.get_with_tail.i2257062408.LeapRefinement.Host.Twin.Bodies.L000_9 b i tail).entry) := by
  intro q v rest h hq
  rw [Twin.Body.Kernel.storage.Base.get_with_tail.i2257062408.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body] at h
  obtain ⟨vo, _, h⟩ := body_bind_lift_ok h
  cases vo with
  | none =>
    obtain ⟨_, _, h⟩ := body_bind_lift_ok h
    obtain ⟨o1, _, h⟩ := body_bind_lift_ok h
    cases o1 with
    | none => exact (get_packed_replay .ArcStr hb hq h).2
    | some _ => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩
  | some _ => exact ⟨[], (body_lift_ok h).2.symm, by simp [Matches]⟩

private theorem arenaTryGet_NameKey_agree {own : Option InputId}
    {a : verified_arena.Arena env.NameKey} {i : Usize}
    (hb : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord a.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.verified_arena.Arena.try_get.i1724899455.LeapRefinement.Host.Twin.Bodies.L003_4 a i).eval
        (Twin.Body.Kernel.verified_arena.Arena.try_get.i1724899455.LeapRefinement.Host.Twin.Bodies.L003_4 a i).entry) := by
  rw [Twin.Body.Kernel.verified_arena.Arena.try_get.i1724899455.LeapRefinement.Host.Twin.Bodies.L003_4.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun b _ _ hlift => ?_
  have hbEq : b = a.base.deref := (Result.ok_injective (body_lift_ok hlift).1).symm
  subst b
  exact getWithTail_NameKey_agree hb

private theorem arenaIndex_ArcStr_agree {own : Option InputId}
    {a : verified_arena.Arena (alloc.sync.Arc Str)} {i : Usize}
    (hb : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_9 a i).eval
        (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_9 a i).entry) := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i1832015985.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body,
    Twin.Body.Kernel.verified_arena.Arena.get.i1370184920.LeapRefinement.Host.Twin.Bodies.L000_9.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun b _ _ hlift => ?_
  have hbEq : b = a.base.deref := (Result.ok_injective (body_lift_ok hlift).1).symm
  subst b
  exact PrefixAgreement.bind (getWithTail_ArcStr_agree hb) fun _ _ _ _ => PrefixAgreement.lift

private theorem arenaIndex_NameKey_agree {own : Option InputId}
    {a : verified_arena.Arena env.NameKey} {i : Usize}
    (hb : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord a.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2810137615.LeapRefinement.Host.Twin.Bodies.L000_0 a i).eval
        (Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2810137615.LeapRefinement.Host.Twin.Bodies.L000_0 a i).entry) := by
  rw [Twin.Body.Kernel.verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index.i2810137615.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body,
    Twin.Body.Kernel.verified_arena.Arena.get.i3747521414.LeapRefinement.Host.Twin.Bodies.L000_0.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun b _ _ hlift => ?_
  have hbEq : b = a.base.deref := (Result.ok_injective (body_lift_ok hlift).1).symm
  subst b
  exact PrefixAgreement.bind (getWithTail_NameKey_agree hb) fun _ _ _ _ => PrefixAgreement.lift

private theorem nameKey_agree {own : Option InputId} {env1 : env.Environment} {nm : U32}
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord env1.name_keys.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.env.Environment.name_key env1 nm).eval
        (Twin.Body.Kernel.env.Environment.name_key env1 nm).entry) := by
  rw [Twin.Body.Kernel.env.Environment.name_key.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  exact arenaIndex_NameKey_agree keys

private theorem has_copy_component_agree {own : Option InputId} {env1 : env.Environment} {nm : U32}
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord env1.name_keys.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.has_copy_component env1 nm).eval
        (Twin.Body.Kernel.parse.views.has_copy_component env1 nm).entry) := by
  rw [Twin.Body.Kernel.parse.views.has_copy_component.eq_body,
    Twin.Body.Kernel.parse.views.has_copy_component_loop.eq_body]
  refine PrefixAgreement.mutual
    (fun _ (p : env.Environment × U32) =>
      FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord p.1.name_keys.base) ?_ keys
  intro _ ⟨e, _⟩ calls oracle
  refine MemberAgreement.introCore fun hk => ?_
  refine PrefixAgreement.mbind (PrefixAgreement.membed (nameKey_agree hk)) fun _ _ _ _ _ => ?_
  refine PrefixAgreement.mbind PrefixAgreement.mlift fun vo _ _ _ _ => ?_
  cases vo with
  | inl pre => exact PrefixAgreement.mcall (oracle () (e, pre)) hk
  | inr _ => exact PrefixAgreement.mlift

private theorem screen_copy_name_agree {own : Option InputId} {s : parse.Input} {nm : U32}
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base) :
    PureReplyAgreement own
      ((Twin.Body.Kernel.parse.views.Input.screen_copy_name s nm).eval
        (Twin.Body.Kernel.parse.views.Input.screen_copy_name s nm).entry) := by
  rw [Twin.Body.Kernel.parse.views.Input.screen_copy_name.eq_body]
  refine PrefixAgreement.bind PrefixAgreement.lift fun a _ _ ha => ?_
  have haEq : a = s.env.name_keys := (Result.ok_injective (body_lift_ok ha).1).symm
  subst a
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  refine PrefixAgreement.bind (arenaTryGet_NameKey_agree keys) fun o _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
  refine PrefixAgreement.bind (has_copy_component_agree keys) fun b1 _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => ?_) (fun _ => PrefixAgreement.lift)
  refine PrefixAgreement.bind mapContainsKey_PairU32U32_agree fun b2 _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
  refine PrefixAgreement.bind mapContainsKey_PairU32U32_agree fun b3 _ _ _ => ?_
  refine PrefixAgreement.dite (fun _ => PrefixAgreement.lift) fun _ => ?_
  refine PrefixAgreement.bind PrefixAgreement.lift fun a1 _ _ ha1 => ?_
  have ha1Eq : a1 = s.env.names := (Result.ok_injective (body_lift_ok ha1).1).symm
  subst a1
  refine PrefixAgreement.bind PrefixAgreement.lift fun _ _ _ _ => ?_
  exact PrefixAgreement.bind (arenaIndex_ArcStr_agree names) fun _ _ _ _ => PrefixAgreement.lift

/-- Screening a single name against the reserved copy component agrees with the source under only
the name-key and name-arena flat bases (`views.minted` and `views.copy_of` are panic-decoded
`PairU32U32` maps). -/
theorem parse.views.Input.screen_copy_name_src {s : parse.Input} {nm : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.screen_copy_name s nm).eval
      (Twin.Body.Kernel.parse.views.Input.screen_copy_name s nm).entry q = ok (out, rest)) :
    parse.views.Input.screen_copy_name s nm = ok out :=
  PrefixAgreement.source_eq (Twin.Body.Kernel.parse.views.Input.screen_copy_name.recovers s nm)
    (screen_copy_name_agree keys names) run legal

/-- Copy-name screening agrees with the source under only the name-key and name-arena flat bases. -/
theorem parse.views.Input.reject_copy_name_src {s : parse.Input} {n : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.reject_copy_name s n).eval
      (Twin.Body.Kernel.parse.views.Input.reject_copy_name s n).entry q = ok (out, rest)) :
    parse.views.Input.reject_copy_name s n = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.reject_copy_name.eq_body] at run
  rw [parse.views.Input.reject_copy_name.eq_def]
  by_cases copy : s.views.read_copy_component = true
  · rw [ite_eq_left copy]
    exact parse.views.Input.screen_copy_name_src keys names legal ((body_dite_pos copy).symm.trans run)
  · rw [ite_eq_right copy]
    exact (body_lift_ok ((body_dite_neg copy).symm.trans run)).1

/-- Loop screening a slice of names against the reserved copy component agrees with the source. -/
theorem parse.views.Input.screen_copy_names_loop_src {ns : Slice U32} {s : parse.Input} {i : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (keys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord s.env.name_keys.base)
    (names : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord s.env.names.base)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.parse.views.Input.screen_copy_names_loop ns s i).eval
      (Twin.Body.Kernel.parse.views.Input.screen_copy_names_loop ns s i).entry q = ok (out, rest)) :
    parse.views.Input.screen_copy_names_loop ns s i = ok out := by
  rw [Twin.Body.Kernel.parse.views.Input.screen_copy_names_loop.eq_body] at run
  refine Body.mutual_spec (σ := pureSignature) (I := Unit)
    (In := fun _ => Slice U32 × parse.Input × Usize)
    (Out := fun _ => core.result.Result Unit (error_ast.Error error.Diagnostic))
    (spec := fun _ p cursor out _ =>
      p.2.1 = s → AllReplies (LegalReply pureSessionProgram.closures o) cursor →
      parse.views.Input.screen_copy_names_loop p.1 p.2.1 p.2.2 = ok out)
    _ ?_ () (ns, s, i) q out rest run rfl legal
  intro _ ⟨ns', s', idx⟩ cc ih cursor out' tail run' hs' legal'
  dsimp only at hs' run' ⊢
  subst s'
  rw [parse.views.Input.screen_copy_names_loop.eq_def]
  by_cases hlt : idx < ns'.len
  · rw [ite_eq_left hlt]
    replace run' := (evalWith_dite_pos hlt).symm.trans run'
    obtain ⟨i2, hi2, run'⟩ := bind_lift_ok run'
    rw [hi2, bind_ok]
    obtain ⟨r, mid, hscr, run'⟩ := bind_body_ok run'
    rw [parse.views.Input.screen_copy_name_src keys names legal' hscr, bind_ok]
    cases r with
    | Ok _ =>
      dsimp only at run' ⊢
      obtain ⟨i3, hi3, run'⟩ := bind_lift_ok run'
      rw [hi3, bind_ok]
      obtain ⟨_, hpre⟩ := body_prefix _ _ hscr
      exact ih () (ns', s, i3) mid out' tail (MBody.evalWith_call_ok run')
        rfl (allReplies_suffix (hpre ▸ legal'))
    | Err _ =>
      exact (MBody.evalWith_lift_ok run').1
  · rw [ite_eq_right hlt]
    exact (MBody.evalWith_lift_ok ((evalWith_dite_neg hlt).symm.trans run')).1

end Leap.Host.Transfer
