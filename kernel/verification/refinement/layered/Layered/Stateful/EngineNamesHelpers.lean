import Layered.Stateful.EngineNamesFrame
import Layered.Check.Iter

/-! Name frames for diagnostic, rollback, and sparse-environment helpers. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Stateful Layered.Terms Layered.Check

helper_names_type Kernel.nbe.diagnostic.Engine.binder_failure
theorem Kernel.nbe.diagnostic.Engine.binder_failure.names_kept : Kernel.nbe.diagnostic.Engine.binder_failure.NamesFrame := by
  unfold Kernel.nbe.diagnostic.Engine.binder_failure.NamesFrame
  intros
  name_phys_call call
  unfold Kernel.nbe.diagnostic.Engine.binder_failure at call
  simp only [core.option.Option.as_mut] at call
  unwind call
  all_goals finish_names_external call

helper_names_type Kernel.nbe.diagnostic.Engine.source_binder
theorem Kernel.nbe.diagnostic.Engine.source_binder.names_kept : Kernel.nbe.diagnostic.Engine.source_binder.NamesFrame := by
  unfold Kernel.nbe.diagnostic.Engine.source_binder.NamesFrame
  intros
  name_phys_call call
  unfold Kernel.nbe.diagnostic.Engine.source_binder at call
  simp only [core.option.Option.as_mut] at call
  unwind call
  all_goals finish_names_external call

derive_names_frame Kernel.nbe.Engine.take_error_if_msg
helper_names_type Kernel.nbe.diagnostic.Engine.replace_invalid_proj
theorem Kernel.nbe.diagnostic.Engine.replace_invalid_proj.names_kept : Kernel.nbe.diagnostic.Engine.replace_invalid_proj.NamesFrame := by
  unfold Kernel.nbe.diagnostic.Engine.replace_invalid_proj.NamesFrame
  intros
  name_phys_call call
  unfold Kernel.nbe.diagnostic.Engine.replace_invalid_proj at call
  simp only [core.option.Option.as_mut] at call
  unwind call
  all_goals finish_names_external call

derive_names_frame Kernel.nbe.Engine.complete_env_loop1
derive_names_frame Kernel.nbe.Engine.complete_env
derive_names_frame Kernel.nbe.Engine.check_constant
helper_names_type Kernel.nbe.Engine.impl.known
theorem Kernel.nbe.Engine.impl.known.names_kept : Kernel.nbe.Engine.impl.known.NamesFrame := by
  unfold Kernel.nbe.Engine.impl.known.NamesFrame
  intros
  name_phys_call call
  unfold Kernel.nbe.Engine.impl.known at call
  unwind call
  all_goals finish_names_external call

derive_names_frame Kernel.nbe.Engine.impl.string_expansion_supported
derive_names_frame Kernel.nbe.Engine.string_type
derive_names_frame Kernel.nbe.Engine.nat_constructor
derive_names_frame Kernel.nbe.Engine.string_parts

helper_names_type Kernel.nbe.Engine.whnf_walk_loop1
theorem Kernel.nbe.Engine.whnf_walk_loop1.names_kept : Kernel.nbe.Engine.whnf_walk_loop1.NamesFrame := by
  unfold Kernel.nbe.Engine.whnf_walk_loop1.NamesFrame
  intro c
  intro_fixed_phys Kernel.nbe.Engine.whnf_walk_loop1
  partial_induct Kernel.nbe.Engine.whnf_walk_loop1
  intro loop ih iter en out h ht hk hen
  dsimp only at h
  obtain ⟨⟨o, iter1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨hen, trivial⟩
  | some node =>
    simp only [lift, bind_ok] at h
    obtain ⟨⟨s, back⟩, hidx, h⟩ := bind_eq_ok h
    refine ih _ _ _ h ht hk ?_
    obtain ⟨het, he, hp, hx, hs, hf⟩ := hen
    exact ⟨het, he, hp, hx, ⟨hs.1, SlotNamesIn.update hs.2 hidx rfl⟩, hf⟩

helper_names_type Kernel.nbe.Engine.nat_from_whnf_loop1
theorem Kernel.nbe.Engine.nat_from_whnf_loop1.names_kept : Kernel.nbe.Engine.nat_from_whnf_loop1.NamesFrame := by
  unfold Kernel.nbe.Engine.nat_from_whnf_loop1.NamesFrame
  intro c
  partial_induct Kernel.nbe.Engine.nat_from_whnf_loop1
  intro loop ih pending en out h ht hk hen
  dsimp only at h
  obtain ⟨⟨o, pending1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hen
  | some node =>
    simp only [lift, bind_ok] at h
    obtain ⟨s, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨⟨s1, back⟩, hidx, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      refine ih _ _ _ h ht hk ?_
      obtain ⟨het, he, hp, hx, hs, hf⟩ := hen
      exact ⟨het, he, hp, hx, ⟨hs.1, SlotNamesIn.update hs.2 hidx rfl⟩, hf⟩
    · exact ih _ _ _ h ht hk hen

helper_names_type Kernel.nbe.Engine.finish_increment_pending_loop
theorem Kernel.nbe.Engine.finish_increment_pending_loop.names_kept :
    Kernel.nbe.Engine.finish_increment_pending_loop.NamesFrame := by
  unfold Kernel.nbe.Engine.finish_increment_pending_loop.NamesFrame
  intro c byN isOne
  partial_induct Kernel.nbe.Engine.finish_increment_pending_loop
  intro loop ih pending en number out h ht hk hen
  dsimp only at h
  obtain ⟨⟨o, pending1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact ⟨trivial, hen, trivial⟩
  | some p =>
    obtain ⟨operand, application⟩ := p
    obtain ⟨number1, -, h⟩ := bind_eq_ok h
    obtain ⟨bu, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨result, self⟩, hnat, h⟩ := bind_eq_ok h
    have hself := Kernel.nbe.Engine.nat.names_kept c en bu _ hnat ht hk hen
    simp only [lift, bind_ok] at h
    obtain ⟨⟨s, back⟩, hidx, h⟩ := bind_eq_ok h
    obtain ⟨⟨s1, back1⟩, hidx1, h⟩ := bind_eq_ok h
    refine ih _ _ _ _ h ht hk ?_
    obtain ⟨-, het, he, hp, hx, hs, hf⟩ := hself
    exact ⟨het, he, hp, hx, ⟨hs.1,
      SlotNamesIn.update (SlotNamesIn.update hs.2 hidx (y := { s with red := result }) rfl) hidx1 rfl⟩, hf⟩

helper_names_type Kernel.nbe.reduction.ReductionCheckpoint.new
theorem Kernel.nbe.reduction.ReductionCheckpoint.new.names_kept :
    Kernel.nbe.reduction.ReductionCheckpoint.new.NamesFrame := by
  intro c en out h _ _ hen
  unfold nbe.reduction.ReductionCheckpoint.new at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hvals : SlotNamesIn c.count v := fun i s hs => by
    rw [slots_clone_val hv] at hs
    exact hen.2.2.2.2.1.2 i s hs
  unwind h
  cases Result.ok_injective h; exact hvals

helper_names_type Kernel.nbe.reduction.ReductionCheckpoint.restore
theorem Kernel.nbe.reduction.ReductionCheckpoint.restore.names_kept :
    Kernel.nbe.reduction.ReductionCheckpoint.restore.NamesFrame := by
  intro c cp en input output out h _ _ hcp hen
  unfold nbe.reduction.ReductionCheckpoint.restore at h
  simp only [lift, bind_ok, alloc.vec.Vec.truncate, alloc.vec.Vec.deref_mut,
    Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases copy_from_slice_eq hs2
  obtain ⟨s5, -, h⟩ := bind_eq_ok h
  obtain ⟨pc, -, h⟩ := bind_eq_ok h
  obtain ⟨l, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨s6, back⟩, hidx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨het, he, hp, hx, hs, hf⟩ := hen
  have hv : SlotNamesIn c.count ({ slice := cp.vals.deref } : alloc.vec.Vec nbe.Slot) := by
    intro i s hread
    exact hcp i s (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using hread)
  exact ⟨het, he, hp, hx, ⟨hs.1, SlotNamesIn.update hv hidx rfl⟩, hf⟩

derive_names_frame Kernel.nbe.Engine.finish_increment_pending
derive_names_frame Kernel.nbe.Engine.prune_pushed
derive_names_frame Kernel.nbe.Engine.prune
derive_names_frame Kernel.nbe.Engine.masked_key
private theorem sparse_scan_engine (en : nbe.Engine) (i e : U32) (key : U64)
    (vars : alloc.vec.Vec U32) (values : alloc.vec.Vec (U32 × nbe.V)) (k : Usize)
    (index : U32) (s : Str) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ offset node out, en.sparse_key_loop1_loop0 i e key vars values k offset node index s ev ctx =
      .ok out → out.1 = en := by
  partial_induct nbe.Engine.sparse_key_loop1_loop0
  intro loop ih offset node out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | exact ih _ _ _ h


open Lean Elab Meta Tactic in
elab "sparse_scan_eq" : tactic => withMainContext do
  for ld in ← getLCtx do
    let some (_, lhs, rhs) := ld.type.eq? | continue
    unless lhs.isAppOf ``nbe.Engine.sparse_key_loop1_loop0 && rhs.isAppOf ``Result.ok do continue
    let a := lhs.getAppArgs
    let proof := mkAppN (mkConst ``sparse_scan_engine)
      (a.extract 0 7 ++ a.extract 9 13 ++ a.extract 7 9 ++ #[rhs.appArg!, ld.toExpr])
    closeMainGoal `sparse_scan_eq proof
    return
  throwError "expected sparse environment scan"
-- Unwind the nested guards and the sparse environment scans.
private theorem sparse_read_engine :
    ∀ en i e key vars values k offset node s ev ctx out,
      nbe.Engine.sparse_key_loop1 en i e key vars values k offset node s ev ctx = .ok out →
        out.1 = en := by
  partial_induct nbe.Engine.sparse_key_loop1
  intro loop ih en i e key vars values k offset node s ev ctx out h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; rfl)
    | (refine (ih _ _ _ _ _ _ _ _ _ _ _ _ _ h).trans ?_
       sparse_scan_eq)

helper_names_type Kernel.nbe.Engine.sparse_key_loop1
theorem Kernel.nbe.Engine.sparse_key_loop1.names_kept : Kernel.nbe.Engine.sparse_key_loop1.NamesFrame := by
  intro c en i e key vars values k offset node s ev ctx out h _ _ hen _
  have hout : out.1 = en := sparse_read_engine _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨hout.symm ▸ hen, trivial, fun _ _ => trivial⟩

derive_names_frame Kernel.nbe.Engine.sparse_key
derive_names_frame Kernel.nbe.Engine.fast_key_env_slow
derive_names_frame Kernel.nbe.Engine.fast_key_env_inline
derive_names_frame Kernel.nbe.reduction.Engine.scoped_whnf_loop
derive_names_frame Kernel.nbe.Store.record_congruence
derive_names_frame Kernel.nbe.View.peel_apps_from_loop0_loop0
derive_names_frame Kernel.nbe.View.peel_apps_from_loop0
derive_names_frame Kernel.nbe.View.peel_apps_from

private theorem param_levels_loop_names (N : Nat) :
    ∀ it u acc out, term.Universes.param_levels_loop it u acc = .ok out →
      LevelNamesIn N u.levels → (∀ p ∈ Layered.Check.sliceRest it, p.val < N) →
      LevelNamesIn N out.2.levels := by
  partial_induct term.Universes.param_levels_loop
  intro loop ih it u acc out h hu hp
  obtain ⟨⟨o, it'⟩, hnext, h⟩ := bind_eq_ok h
  have ⟨hhead, htail⟩ := Layered.Check.slice_next_rest hnext
  cases o with
  | none => cases Result.ok_injective h; exact hu
  | some p =>
    obtain ⟨⟨l, u'⟩, hlevel, h⟩ := bind_eq_ok h
    obtain ⟨acc', _, h⟩ := bind_eq_ok h
    unfold term.Universes.level at hlevel
    obtain ⟨⟨o, a, m⟩, hintern, hlevel⟩ := bind_eq_ok hlevel
    obtain ⟨i, _, hlevel⟩ := bind_eq_ok hlevel
    cases Result.ok_injective hlevel
    refine ih _ _ _ _ h (intern_keeps_level_names hintern hu (hp p ?_)) ?_
    · rcases hrest : Layered.Check.sliceRest it with _ | ⟨x, xs⟩
      · simp [hrest] at hhead
      · simp only [hrest, List.head?_cons, Option.some.injEq] at hhead
        simp [hhead]
    · rw [htail]
      exact fun q hq => hp q (List.mem_of_mem_tail hq)

helper_names_type Kernel.term.Universes.param_levels
theorem Kernel.term.Universes.param_levels.names_kept : Kernel.term.Universes.param_levels.NamesFrame := by
  intro c u ps out h _ _ hu hp
  unfold term.Universes.param_levels at h
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hit
  cases Result.ok_injective hit
  exact ⟨trivial, param_levels_loop_names c.count _ _ _ _ h hu (by simpa [Layered.Check.sliceRest, SliceIn] using hp)⟩
