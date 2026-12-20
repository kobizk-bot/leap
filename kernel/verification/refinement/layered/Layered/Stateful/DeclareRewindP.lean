import Layered.Check.MapFlat
import LeapRefinement.Transfer.Twin.ProjectionReplay
import LeapRefinement.Transfer.Twin.ScopeBackend
import Layered.Check.HintUnpacked
import Layered.Check.Unwind

/-! Source replay for term-store rewind in validation and worker checking. -/

namespace Leap.Host.Transfer

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement Leap.EndStatement
open Leap.Refinement.Terms Leap.Host.Accessors Layered.Stateful

private abbrev InternerU32 := verified_interner.Interner U32 U32

/-- Cache release empties the map independently of the capacity reply. -/
theorem verified_cache.Cache.release_src {c out : verified_cache.Cache} {q rest : Cursor pureSignature}
    (run : (Twin.Body.Kernel.verified_cache.Cache.release c).eval
      (Twin.Body.Kernel.verified_cache.Cache.release c).entry q = Result.ok (out, rest)) :
    c.release = Result.ok out := by
  rw [Twin.Body.Kernel.verified_cache.Cache.release.eq_body] at run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  have source := (body_lift_ok run).1
  rw [Leap.Refinement.Models.cache_release_capacity_indep]
  unfold std.collections.hash.map.HashMap.clear
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default at source
  simp only [bind_ok] at source
  split at source <;> exact source

set_option hygiene false in
local macro "replayArenaRewind " excl:term : tactic => `(tactic| (
  obtain ⟨_, base, run⟩ := body_bind_lift_ok run
  rw [base, bind_ok]
  obtain ⟨length, len, run⟩ := body_bind_lift_ok run
  rw [len, bind_ok]
  by_cases tailOnly : n ≥ length
  · rw [ite_eq_left tailOnly]
    simpa only [base, len, bind_ok] using (body_lift_ok ((body_dite_pos tailOnly).symm.trans run)).1
  rw [ite_eq_right tailOnly]
  replace run := (body_dite_neg tailOnly).symm.trans run
  by_cases isPrivate : s.private = true
  · rw [ite_eq_left isPrivate]
    exact (body_lift_ok ((body_dite_pos isPrivate).symm.trans run)).1
  rw [ite_eq_right isPrivate]
  replace run := (body_dite_neg isPrivate).symm.trans run
  obtain ⟨empty, test, run⟩ := body_bind_lift_ok run
  rw [test, bind_ok]
  by_cases isEmpty : empty = true
  · rw [ite_eq_left isEmpty]
    replace run := (body_dite_pos isEmpty).symm.trans run
    by_cases leased : s.leases > 0#usize
    · rw [ite_eq_left leased]
      exact (body_lift_ok ((body_dite_pos leased).symm.trans run)).1
    rw [ite_eq_right leased]
    replace run := (body_dite_neg leased).symm.trans run
    obtain ⟨_, _, borrow, run⟩ := body_bind_ok run
    rw [arc_exclusive_mut_transfer $excl legal borrow, bind_ok]
    exact (body_lift_ok run).1
  · rw [ite_eq_right isEmpty]
    exact (body_lift_ok ((body_dite_neg isEmpty).symm.trans run)).1
))

private theorem truncatePacked_src {s : verified_arena.Arena scope_backend.PackedNode} {n : Usize}
    {out : Bool × verified_arena.Arena scope_backend.PackedNode} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L004_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L004_7 s n).entry q =
        Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i3887574319.LeapRefinement.Host.Twin.Bodies.L004_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .packedBase

private theorem truncatePairs_src {s : verified_arena.Arena (Array U32 2#usize)} {n : Usize}
    {out : Bool × verified_arena.Arena (Array U32 2#usize)} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L004_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L004_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i4015360133.LeapRefinement.Host.Twin.Bodies.L004_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .pairBase

private theorem truncateLevelArgs_src {s : verified_arena.Arena U32} {n : Usize}
    {out : Bool × verified_arena.Arena U32} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L004_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L004_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i2891131025.LeapRefinement.Host.Twin.Bodies.L004_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .levelArgsBase

private theorem truncateWideMasks_src {s : verified_arena.Arena U64} {n : Usize}
    {out : Bool × verified_arena.Arena U64} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L004_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L004_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i4153866241.LeapRefinement.Host.Twin.Bodies.L004_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .wideMasksBase

private theorem truncateNats_src {s : verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)} {n : Usize}
    {out : Bool × verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint)} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L004_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L004_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i2608252555.LeapRefinement.Host.Twin.Bodies.L004_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .natsBase

private theorem truncateStrs_src {s : verified_arena.Arena (alloc.sync.Arc String)} {n : Usize}
    {out : Bool × verified_arena.Arena (alloc.sync.Arc String)} {o : Option InputId}
    {q rest : Cursor pureSignature} (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L004_7 s n).eval
      (Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L004_7 s n).entry q = Result.ok (out, rest)) :
    s.truncate n = Result.ok out := by
  rw [Twin.Body.Kernel.verified_arena.Arena.truncate.i1644426685.LeapRefinement.Host.Twin.Bodies.L004_7.eq_body] at run
  rw [verified_arena.Arena.truncate.eq_def]
  replayArenaRewind .strsBase

set_option hygiene false in
local macro "rewindBind" : tactic => `(tactic| (
  obtain ⟨value, _, first, after⟩ := body_bind_ok run
  refine (bind_ok_of (a := value) ?_).trans ?_
  on_goal 1 =>
    clear run
    have run := first
  on_goal 2 =>
    obtain ⟨_, front⟩ := body_prefix _ _ first
    replace legal := allReplies_suffix (front ▸ legal)
    clear run
    have run := after
))

set_option hygiene false in
local macro "rewindLift" : tactic => `(tactic| (
  obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
  refine (bind_ok_of lifted).trans ?_
  try dsimp only at run ⊢
))

open Lean Elab Tactic Meta in
local elab "recordRewindGuard " guard:ident : tactic => withMainContext do
  let some (_, lhs, _) := (← whnf (← getMainTarget)).consumeMData.eq? |
    throwError "expected a source equation"
  let lhs := lhs.consumeMData
  unless lhs.isAppOf ``ite do throwError "expected a source branch"
  let proof ← mkAppM ``Classical.em #[lhs.getArg! 1]
  let (_, goal) ← (← getMainGoal).note guard.getId proof
  replaceMainGoal [goal]

set_option hygiene false in
local macro "rewindBranch" : tactic => `(tactic| (
  recordRewindGuard guard
  rcases guard with yes | no
  on_goal 1 =>
    rw [ite_eq_left yes]
    replace run := (body_dite_pos yes).symm.trans run
  on_goal 2 =>
    rw [ite_eq_right no]
    replace run := (body_dite_neg no).symm.trans run
))

private theorem hint_clear_local_src {s out : InternerU32} {q rest : Cursor pureSignature}
    (run : let b := Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L004_7 s
      b.eval b.entry q = .ok (out, rest)) :
    verified_interner.Interner.clear_local U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash core.clone.CloneU32 s = .ok out := by
  dsimp only at run
  rw [Twin.Body.Kernel.verified_interner.Interner.clear_local.i3263919803.LeapRefinement.Host.Twin.Bodies.L004_7.eq_body] at run
  obtain ⟨_, _, _, run⟩ := body_bind_ok run
  have source := (body_lift_ok run).1
  unfold verified_interner.Interner.clear_local
  simp only [std.collections.hash.map.HashMap.capacity.eq_source]
  unfold std.collections.hash.map.HashMap.capacity.source
  unfold std.collections.hash.map.HashMap.clear
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
    rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default at source ⊢
  simp only [bind_ok] at source ⊢
  split at source <;> split <;> exact source

set_option hygiene false in
/-- Replay the column truncations of the rewind fast path. -/
local macro "rewindCols" : tactic => `(tactic| exact rewind_cols_src legal run)

set_option hygiene false in
/-- Close a lifted value of `Storage.rewind`. -/
local macro "rewindDone" : tactic => `(tactic| exact (body_lift_ok run).1)

set_option hygiene false in
/-- Replay a twin call of `Storage.rewind` by its source lemma. -/
local macro "rewindCall" : tactic => `(tactic| (
  first
    | exact verified_cache.Cache.release_src run
    | exact hint_clear_local_src run
    | exact scope_backend.Storage.free_bounds_prefix_below_src wf.free_bounds.base legal run
    | exact truncatePacked_src legal run
    | exact truncatePairs_src legal run
    | exact truncateLevelArgs_src legal run
    | exact truncateWideMasks_src legal run
    | exact truncateNats_src legal run
    | exact truncateStrs_src legal run
    | exact scope_backend.Storage.rewind_loop_src wf.packed wf.extra wf.level_args wf.nats wf.strs legal run))

set_option hygiene false in
/-- Split the lifted hint-clearing pair of `Storage.rewind`. -/
local macro "rewindPair" : tactic => `(tactic| (
  obtain ⟨pair, lifted, next⟩ := body_bind_lift_ok run
  obtain ⟨_, _⟩ := pair
  refine (bind_ok_of lifted).trans ?_
  clear run
  have run := next
  try simp only [Aeneas.Std.uncurry_apply_pair] at run ⊢
  try dsimp only at run ⊢))

set_option hygiene false in
/-- Case on the intermediate `value` of `Storage.rewind`. -/
local macro "rewindValue" : tactic => `(tactic| (
  first
    | (guard_hyp value : Sum Unit (Bool × scope_backend.Storage)
       cases value <;> (try dsimp only at run ⊢))
    | (guard_hyp value : Sum scope_backend.TermHints (Bool × scope_backend.Storage)
       cases value <;> (try dsimp only at run ⊢))
    | (guard_hyp value : Bool × verified_arena.Arena _
       obtain ⟨_, _⟩ := value
       try dsimp only at run ⊢)
    | dsimp only [Aeneas.Std.uncurry, Function.uncurry] at run ⊢))

#decompose scope_backend.Storage.rewind RewindC.split
  afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (letAt 0 (branch 0 (letAt 0 (branch 0 (afterLets (branch 0 (letAt 2 (full))))))))))))))))))))) => RewindC.cols
  afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (letAt 0 (full))))))))))))))) => RewindC.fast
  afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (branch 0 (afterLets (full))))))))))))))) => RewindC.tail

#decompose Twin.Body.Kernel.scope_backend.Storage.rewind RewindT.split
  argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 3 (argArg 3 (lam 1 (argArg 3 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 3 (full))))))))))))))))))))))))))))))))))))))))))))))))))))) => RewindT.cols
  argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 3 (full))))))))))))))))))))))))))))))))))))))) => RewindT.fast
  argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (argArg 3 (lam 1 (argArg 4 (lam 1 (full)))))))))))))))))))))))))))))))))))))))) => RewindT.tail

open Lean Elab Tactic Meta in
/-- One replay step of `Storage.rewind`, chosen by the shape of the twin body in `run`. -/
local elab "rewindStep" : tactic => withMainContext do
  let some run := (← getLCtx).findFromUserName? `run | throwError "rewindStep: no `run`"
  let some (_, lhs, _) := (← instantiateMVars run.type).consumeMData.eq? |
    throwError "rewindStep: `run` is not an equation"
  let body ← match lhs.getAppFn with
    | .proj _ _ b => pure b
    | _ =>
      unless lhs.getAppNumArgs ≥ 3 do throwError "rewindStep: unexpected run shape"
      pure lhs.getAppArgs[2]!
  let fn := body.getAppFn
  if fn.isConstOf ``dite then evalTactic (← `(tactic| first | rewindBranch | rewindValue))
  else if fn.isConstOf ``Leap.Host.Occurrence.Body.lift then
    evalTactic (← `(tactic| first | rewindDone | rewindValue))
  else if fn.isConstOf ``Leap.Host.Occurrence.Body.bind then
    let first := body.getAppArgs[3]!
    if first.getAppFn.isConstOf ``Leap.Host.Occurrence.Body.lift then
      let valueTy ← whnfR (← inferType first.getAppArgs.back!)
      if valueTy.getAppNumArgs == 1 &&
          (valueTy.appArg!.isAppOfArity ``Prod 2) &&
          (valueTy.appArg!.appFn!.appArg!.isConstOf ``Bool) &&
          (valueTy.appArg!.appArg!.isConstOf ``scope_backend.TermHints) then
        evalTactic (← `(tactic| rewindPair))
      else evalTactic (← `(tactic| first | rewindLift | rewindValue))
    else evalTactic (← `(tactic| first | rewindBind | rewindValue))
  else if fn.isConstOf ``RewindT.cols then
    evalTactic (← `(tactic| rewindCols))
  else if (fn.constName?.map (`Leap.Host.Twin).isPrefixOf).getD false then
    evalTactic (← `(tactic| first | rewindCall | rewindValue))
  else evalTactic (← `(tactic| rewindValue))

/-- The column truncations of the rewind fast path, each guarded by the previous one. -/
private theorem rewind_cols_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint} {keep : Usize} {b7 : Bool}
    {a : verified_arena.Arena scope_backend.PackedNode} {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    {x : verified_arena.Arena (Std.Array U32 2#usize) × verified_arena.Arena U32 ×
      verified_arena.Arena U64 × verified_arena.Arena (alloc.sync.Arc num_bigint.biguint.BigUint) ×
      verified_arena.Arena (alloc.sync.Arc String) × verified_arena.Arena (Std.Array U32 2#usize) × Bool}
    (run : (RewindT.cols s cp keep (b7, a)).eval (RewindT.cols s cp keep (b7, a)).entry q =
      Result.ok (x, rest)) :
    RewindC.cols s cp keep b7 = Result.ok x := by
  unfold RewindT.cols at run
  unfold RewindC.cols
  repeat' rewindStep

/-- The rewind fast path that truncates every column back to the checkpoint. -/
private theorem rewind_fast_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint}
    {c c1 c2 : verified_cache.Cache} {v : alloc.vec.Vec U32} {keep : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    {x : Unit ⊕ Bool × scope_backend.Storage}
    (run : (RewindT.fast s cp c c1 c2 v keep).eval (RewindT.fast s cp c c1 c2 v keep).entry q =
      Result.ok (x, rest)) :
    RewindC.fast s cp c c1 c2 v keep = Result.ok x := by
  unfold RewindT.fast at run
  unfold RewindC.fast
  repeat' rewindStep

/-- The rewind after the fast path: clear or replay the hint bases, then release the rest. -/
private theorem rewind_tail_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint}
    {c c1 c2 : verified_cache.Cache} {v : alloc.vec.Vec U32} {keep : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    {value : Unit ⊕ Bool × scope_backend.Storage} {out : Bool × scope_backend.Storage}
    (run : (RewindT.tail s cp c c1 c2 v keep value).eval (RewindT.tail s cp c c1 c2 v keep value).entry q =
      Result.ok (out, rest)) :
    RewindC.tail s cp c c1 c2 v keep value = Result.ok out := by
  unfold RewindT.tail at run
  unfold RewindC.tail
  repeat' rewindStep

/-- Replay the term-store rewind, including cache release and the hint-removal loop. -/
theorem scope_backend.Storage.rewind_unpacked_src
    {s : scope_backend.Storage} {cp : scope_backend.StorageCheckpoint} {out : Bool × scope_backend.Storage}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF s)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.scope_backend.Storage.rewind s cp).eval
      (Twin.Body.Kernel.scope_backend.Storage.rewind s cp).entry q = Result.ok (out, rest)) :
    s.rewind cp = Result.ok out := by
  rw [RewindT.split] at run
  rw [RewindC.split]
  repeat' first
    | exact rewind_fast_src legal run
    | exact rewind_tail_src wf legal run
    | rewindStep

private theorem rewind_nodes_src {t out : term.Terms} {cp : scope_backend.StorageCheckpoint}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind_nodes t cp).eval
      (Twin.Body.Kernel.term.Terms.rewind_nodes t cp).entry q = Result.ok (out, rest)) :
    t.rewind_nodes cp = Result.ok out ∧ out.u = t.u := by
  rw [Twin.Body.Kernel.term.Terms.rewind_nodes.eq_body] at run
  have source : t.rewind_nodes cp = Result.ok out := by
    rw [term.Terms.rewind_nodes.eq_def]
    iterate 3
      obtain ⟨_, lifted, run⟩ := body_bind_lift_ok run
      rw [lifted, bind_ok]
    obtain ⟨⟨_, _⟩, _, storage, run⟩ := body_bind_ok run
    refine (bind_ok_of (scope_backend.Storage.rewind_unpacked_src wf legal storage)).trans ?_
    exact (body_lift_ok run).1
  refine ⟨source, ?_⟩
  unfold term.Terms.rewind_nodes at source
  iterate 5 obtain ⟨_, _, source⟩ := bind_eq_ok source
  cases Result.ok_injective source
  rfl

/-- Replay the node and universe rewind, including a worker fork backed by preexisting terms. -/
theorem term.Terms.rewind_src {t out : term.Terms} {cp : term.TermsCheckpoint}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope)
    (levels : ∀ fm, t.u.map.base.flat = some fm →
      FlatBaseOK PairUnivU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind t cp).eval
      (Twin.Body.Kernel.term.Terms.rewind t cp).entry q = Result.ok (out, rest)) :
    t.rewind cp = Result.ok out := by
  rw [Twin.Body.Kernel.term.Terms.rewind.eq_body] at run
  rw [term.Terms.rewind.eq_def]
  obtain ⟨_, _, rewindNodes, run⟩ := body_bind_ok run
  obtain ⟨source, universes⟩ := rewind_nodes_src wf legal rewindNodes
  rw [source, bind_ok]
  obtain ⟨_, front⟩ := body_prefix _ _ rewindNodes
  obtain ⟨_, _, rewindLevels, run⟩ := body_bind_ok run
  rw [term.Universes.rewind_src (universes.symm ▸ levels) (allReplies_suffix (front ▸ legal)) rewindLevels, bind_ok]
  exact (body_lift_ok run).1

/-- Replay validation's rewind of the node and universe stores. -/
theorem term.Terms.rewind_unpacked_src {t out : term.Terms} {cp : term.TermsCheckpoint}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (wf : TermStoreWF t.scope)
    (levels : t.u.map.base.flat = none) (legal : AllReplies (LegalReply pureSessionProgram.closures o) q)
    (run : (Twin.Body.Kernel.term.Terms.rewind t cp).eval
      (Twin.Body.Kernel.term.Terms.rewind t cp).entry q = Result.ok (out, rest)) :
    t.rewind cp = Result.ok out := by
  refine term.Terms.rewind_src wf ?_ legal run
  intro fm found
  rw [levels] at found
  cases found

end Leap.Host.Transfer
