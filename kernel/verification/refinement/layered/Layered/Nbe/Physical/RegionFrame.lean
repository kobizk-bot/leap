import Layered.Nbe.TableHas

/-! # Admission and rollback of a single reduction frame

Opening is the only transition from an unowned loop to an owned one.
An unsuccessful attempt may defer its next admission check. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

theorem finite_attempt {e out : nbe.Engine} {budget : limits.Budget}
    (limited : limits.Budget.is_limited budget = ok true)
    (call : nbe.Engine.start_attempt e budget = ok out) :
    out = { e with budget, region_at := core.num.Usize.MAX } := by
  unfold nbe.Engine.start_attempt at call
  rw [limited, bind_ok] at call
  exact (Result.ok_injective call).symm

/-- All lengths come from the same engine, before any allocations in the frame. -/
structure Marks (s : nbe.Store) (f : nbe.region.RegionFrame) : Prop where
  vals : f.vals_mark = alloc.vec.Vec.len s.vals
  spines : f.spines_mark = alloc.vec.Vec.len s.spines
  args : f.spine_args_mark = alloc.vec.Vec.len s.spine_args
  envs : f.envs_mark = alloc.vec.Vec.len s.envs
  cells : f.frame_values_mark = alloc.vec.Vec.len s.frame_values
  nats : f.nats_mark = alloc.vec.Vec.len s.nats
  substs : f.substs_mark = alloc.vec.Vec.len s.substs
  locals : f.locals_mark = alloc.vec.Vec.len s.locals

theorem open_region {e out : nbe.Engine}
    (call : nbe.region.Engine.open_region e = ok out) :
    ∃ f, out = { e with region := some f } ∧ Marks e.s f ∧
      nbe.region.ScratchTables.Insts.CoreDefaultDefault.default = ok f.scratch ∧
      f.reclaimed = 0#usize := by
  unfold nbe.region.Engine.open_region at call
  obtain ⟨_, fresh, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fresh, rfl⟩

/-- A suspended owner's frame excludes a nested open. The probe and trial
exclusions ensure that admission cannot strand an outstanding argument. -/
inductive Admission (e : nbe.Engine) : Bool → nbe.Engine → Prop where
  | unchanged : Admission e false e
  | deferred (atNext : Usize) (ready : ¬ alloc.vec.Vec.len e.s.vals < e.region_at)
      (idle : e.region = none) : Admission e false { e with region_at := atNext }
  | opened {out} (ready : ¬ alloc.vec.Vec.len e.s.vals < e.region_at)
      (idle : e.region = none) (probe : e.probe = none) (trial : e.first_trial_env = nbe.NONE)
      (call : nbe.region.Engine.open_region e = ok out) : Admission e true out

theorem admission {e out : nbe.Engine} {entry : Usize} {owns : Bool}
    (call : nbe.region.Engine.maybe_open_region e entry = ok (owns, out)) : Admission e owns out := by
  unfold nbe.region.Engine.maybe_open_region at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .unchanged
  dsimp only at call
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .unchanged
  rename_i noProbe
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .unchanged
  rename_i noTrial
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .unchanged
  rename_i noFrame
  split at call
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .unchanged
  rename_i ready
  have idle : e.region = none := by
    cases h : e.region with
    | none => rfl
    | some f => rw [h] at noFrame; exact absurd rfl noFrame
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact .deferred _ ready idle
  · obtain ⟨_, opened, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    refine .opened ready idle ?_ ?_ opened
    · cases h : e.probe with
      | none => rfl
      | some p => rw [h] at noProbe; exact absurd rfl noProbe
    · apply UScalar.eq_of_val_eq; simpa using noTrial

theorem inactive {e out : nbe.Engine} {entry : Usize} {owns : Bool}
    (guard : alloc.vec.Vec.len e.s.vals < e.region_at)
    (call : nbe.region.Engine.maybe_open_region e entry = ok (owns, out)) :
    owns = false ∧ out = e := by
  cases admission call with
  | unchanged => exact ⟨rfl, rfl⟩
  | deferred _ ready _ | opened ready _ _ _ _ => exact absurd guard ready

theorem nested {e out : nbe.Engine} {entry : Usize} {owns : Bool}
    (active : e.region ≠ none)
    (call : nbe.region.Engine.maybe_open_region e entry = ok (owns, out)) :
    owns = false ∧ out = e := by
  cases admission call with
  | unchanged => exact ⟨rfl, rfl⟩
  | deferred _ _ idle | opened _ idle _ _ _ => exact absurd idle active

theorem checkpoint_locals {e : nbe.Engine}
    (call : nbe.region.Engine.region_should_checkpoint e = ok true) :
    ∃ f, e.region = some f ∧ alloc.vec.Vec.len e.s.locals = f.locals_mark := by
  unfold nbe.region.Engine.region_should_checkpoint at call
  obtain ⟨o, ref, call⟩ := bind_eq_ok call
  cases Result.ok_injective ref
  dsimp only at call
  cases active : e.region with
  | none => simp [active] at call
  | some frame =>
    simp only [active] at call
    refine ⟨frame, rfl, ?_⟩
    split at call
    · assumption
    · simp at call

/-- Between checkpoints all seven projected arenas retain their marked
prefixes. Slots include their memo words and environment nodes include the
pruning hint. This is stronger than preserving just the structural reads. -/
structure Prefix (base now : nbe.Store) : Prop where
  vals : base.vals.val <+: now.vals.val
  spines : base.spines.val <+: now.spines.val
  args : base.spine_args.val <+: now.spine_args.val
  envs : base.envs.val <+: now.envs.val
  cells : base.frame_values.val <+: now.frame_values.val
  nats : base.nats.val <+: now.nats.val
  substs : base.substs.val <+: now.substs.val

theorem Prefix.refl (s : nbe.Store) : Prefix s s :=
  ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩

theorem Prefix.trans {s t u : nbe.Store} (h : Prefix s t) (k : Prefix t u) : Prefix s u :=
  ⟨h.vals.trans k.vals, h.spines.trans k.spines, h.args.trans k.args, h.envs.trans k.envs,
   h.cells.trans k.cells, h.nats.trans k.nats, h.substs.trans k.substs⟩

private theorem restore {α : Type} {v w out : alloc.vec.Vec α} {i : Usize}
    (pre : v.val <+: w.val) (mark : i = alloc.vec.Vec.len v)
    (call : alloc.vec.Vec.truncate alloc.alloc.Global w i = ok out) : out = v := by
  subst i
  unfold alloc.vec.Vec.truncate at call
  cases Result.ok_injective call
  have ext : ∀ a b : alloc.vec.Vec α, a.val = b.val → a = b := by
    intro a b h
    cases a; cases b; congr 1; exact Slice.ext _ _ h
  apply ext
  rw [alloc.vec.Vec.from_val]
  obtain ⟨rest, eq⟩ := pre
  simp [alloc.vec.Vec.len, ← eq]

/-- Reset exactly the structurally copied arenas. In particular the working
universe and level-list arenas are retained. The closedness vector is cut
separately because entries below the mark may have been filled meanwhile. -/
theorem truncate_to_frame {base : nbe.Store} {e out : nbe.Engine} {f : nbe.region.RegionFrame}
    (marks : Marks base f) (pre : Prefix base e.s)
    (call : nbe.region.Engine.truncate_to_frame e f = ok out) :
    alloc.vec.Vec.truncate alloc.alloc.Global e.s.closed (alloc.vec.Vec.len base.vals) =
      ok out.s.closed ∧
    out = { e with s := { e.s with
      vals := base.vals, spines := base.spines, spine_args := base.spine_args,
      envs := base.envs, frame_values := base.frame_values, nats := base.nats,
      nats_bytes := f.nats_bytes_mark, substs := base.substs, closed := out.s.closed } } := by
  unfold nbe.region.Engine.truncate_to_frame at call
  obtain ⟨_, closed, call⟩ := bind_eq_ok call
  obtain ⟨_, vals, call⟩ := bind_eq_ok call
  obtain ⟨_, spines, call⟩ := bind_eq_ok call
  obtain ⟨_, args, call⟩ := bind_eq_ok call
  obtain ⟨_, envs, call⟩ := bind_eq_ok call
  obtain ⟨_, cells, call⟩ := bind_eq_ok call
  obtain ⟨_, nats, call⟩ := bind_eq_ok call
  obtain ⟨_, substs, call⟩ := bind_eq_ok call
  rw [marks.vals] at closed
  rw [restore pre.vals marks.vals vals, restore pre.spines marks.spines spines,
    restore pre.args marks.args args, restore pre.envs marks.envs envs,
    restore pre.cells marks.cells cells, restore pre.nats marks.nats nats,
    restore pre.substs marks.substs substs] at call
  cases Result.ok_injective call
  exact ⟨closed, rfl⟩

/-- A direct slot update must be in the suffix of every active frame. -/
def SlotWrite (e : nbe.Engine) (v : nbe.V) (update : nbe.Slot → nbe.Slot)
    (out : nbe.Engine) : Prop :=
  let i := UScalar.cast .Usize v
  (∀ f, e.region = some f → ¬ i < f.vals_mark) ∧
    ∃ slot, e.s.vals.val[i.val]? = some slot ∧
      out = { e with s := { e.s with vals := e.s.vals.set i (update slot) } }

private theorem slot_write {e : nbe.Engine} {v : nbe.V} {slot : nbe.Slot}
    {back : nbe.Slot → alloc.vec.Vec nbe.Slot} {update : nbe.Slot → nbe.Slot}
    (allowed : ∀ f, e.region = some f → ¬ UScalar.cast .Usize v < f.vals_mark)
    (get : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot)
      e.s.vals (UScalar.cast .Usize v) = ok (slot, back)) :
    SlotWrite e v update { e with s := { e.s with vals := back (update slot) } } := by
  obtain ⟨hit, set⟩ := vec_index_mut_val get
  have ext : ∀ a b : alloc.vec.Vec nbe.Slot, a.val = b.val → a = b := by
    intro a b h
    cases a; cases b; congr 1; exact Slice.ext _ _ h
  have eq : back (update slot) = e.s.vals.set (UScalar.cast .Usize v) (update slot) :=
    ext _ _ ((set _).trans (alloc.vec.Vec.set_val_eq _ _ _).symm)
  exact ⟨allowed, slot, hit, by rw [eq]⟩

theorem set_red {e out : nbe.Engine} {v : nbe.V} {r : U32}
    (call : nbe.region.Engine.set_red e v r = ok out) :
    out = e ∨ SlotWrite e v (fun s => { s with red := r }) out := by
  unfold nbe.region.Engine.set_red at call
  split at call
  · rename_i idle
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    obtain ⟨⟨_, _⟩, get, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .inr (slot_write (by simp [idle]) get)
  · rename_i f active
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    split at call
    · exact .inl (Result.ok_injective call).symm
    · rename_i allowed
      obtain ⟨_, cast, call⟩ := bind_eq_ok call
      cases Result.ok_injective cast
      obtain ⟨⟨_, _⟩, get, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact .inr (slot_write (by intro g h; rw [active] at h; cases h; exact allowed) get)

theorem set_domain {e out : nbe.Engine} {v d : nbe.V}
    (call : nbe.region.Engine.set_domain e v d = ok out) :
    out = e ∨ SlotWrite e v (fun s => { s with whnf_or_domain := d }) out := by
  unfold nbe.region.Engine.set_domain at call
  split at call
  · rename_i idle
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    obtain ⟨⟨_, _⟩, get, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .inr (slot_write (by simp [idle]) get)
  · rename_i f active
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    split at call
    · exact .inl (Result.ok_injective call).symm
    · rename_i allowed
      obtain ⟨_, cast, call⟩ := bind_eq_ok call
      cases Result.ok_injective cast
      obtain ⟨⟨_, _⟩, get, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact .inr (slot_write (by intro g h; rw [active] at h; cases h; exact allowed) get)

theorem set_whnf {e out : nbe.Engine} {v t : nbe.V}
    (call : nbe.region.Engine.set_whnf e v t = ok out) :
    out = e ∨ SlotWrite e v (fun s => { s with whnf_or_domain := t }) out ∨
    ∃ f whnf, e.region = some f ∧ UScalar.cast .Usize v < f.vals_mark ∧
      table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault f.scratch.whnf
        (core.convert.num.FromU64U32.from v) t = ok whnf ∧
      out = { e with region := some { f with scratch := { f.scratch with whnf } } } := by
  unfold nbe.region.Engine.set_whnf at call
  split at call
  · rename_i idle
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    obtain ⟨⟨_, _⟩, get, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact .inr (.inl (slot_write (by simp [idle]) get))
  · rename_i f active
    obtain ⟨_, cast, call⟩ := bind_eq_ok call
    cases Result.ok_injective cast
    split at call
    · rename_i protectedSlot
      obtain ⟨_, key, call⟩ := bind_eq_ok call
      cases Result.ok_injective key
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      dsimp only at call
      split at call
      · obtain ⟨_, inserted, call⟩ := bind_eq_ok call
        exact .inr (.inr ⟨f, _, active, protectedSlot, inserted, (Result.ok_injective call).symm⟩)
      · exact .inl (Result.ok_injective call).symm
    · rename_i allowed
      obtain ⟨_, cast, call⟩ := bind_eq_ok call
      cases Result.ok_injective cast
      obtain ⟨⟨_, _⟩, get, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact .inr (.inl (slot_write (by intro g h; rw [active] at h; cases h; exact allowed) get))

end Layered.Nbe.Physical.Region
