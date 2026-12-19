import Layered.Nbe.Physical.RegionValue

/-! # Reinstalling closures

The remapped environment fixes the binder's origin on both a cache hit
and an allocation. A lambda type additionally depends on its domain. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {vs es ss : alloc.vec.Vec U32}
  {ns : alloc.vec.Vec Payload} {iter rest : Cursor} {v w : U32}
  {e f : nbe.EnvId} {pi : Bool} {d b : U32} {ref : nbe.region.EnvRef}

def readEnv (es : alloc.vec.Vec nbe.EnvId) (r : nbe.region.EnvRef) : Result nbe.EnvId :=
  match r with
  | .Pre x => ok x
  | .Plan i => alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.EnvId) es i

theorem CursorOK.resolveFrame (state : CursorOK W Δ old start G xs en H vs es ss)
    (snap : Snapshot W Δ old start G frame)
    (planned : PlannedEnv frame.envs_mark xs e ref) (read : readEnv es ref = ok f) :
    CopiedFrame (EngineRd old) (EngineRd en) G H e f :=
  state.envs.resolve_env (fun _ lt => (snap.envs _ lt).mono state.post.ext state.post.ghost) planned
    (by cases ref <;> exact read)

theorem CursorOK.resolveEnv (state : CursorOK W Δ old start G xs en H vs es ss)
    (snap : Snapshot W Δ old start G frame)
    (planned : PlannedEnv frame.envs_mark xs e ref) (read : readEnv es ref = ok f) :
    CopiedEnv (EngineRd old) (EngineRd en) G H e f :=
  (state.resolveFrame snap planned read).env

theorem CursorOK.resolveVal {vr}
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (snap : Snapshot W Δ old start G frame)
    (planned : Planned frame.vals_mark (ValueAt xs) v vr) (read : ReadVal vs vr w) :
    CopiedVal (EngineRd old) (EngineRd en) G H v w :=
  state.vals.resolve_val (fun _ lt => (snap.vals _ lt).mono state.post.ext state.post.ghost) planned read

theorem install_lamType {vr}
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (slot : (EngineRd old).slotVal v = some (.LamType d e b))
    (dom : Planned frame.vals_mark (ValueAt xs) d vr) (env : PlannedEnv frame.envs_mark xs e ref)
    (call : installValue en ns vs es iter (.LamType vr ref b) = ok (out, rest, w)) :
    ValResult W Δ old en G H v iter out rest w := by
  unfold installValue at call
  obtain ⟨_, rd, call⟩ := bind_eq_ok call
  obtain ⟨_, re, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _⟩, push, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  obtain ⟨hd, D, oldD, newD⟩ := state.resolveVal snap dom rd
  obtain ⟨he, σ, oldE, newE⟩ := state.resolveEnv snap env re
  obtain ⟨ud, ue, free⟩ := snap.valid.closureOrigin.2.1 _ _ _ _ slot
  obtain ⟨J, post, result, eq⟩ :=
    state.post.inv.of_push_lamType newD newE push (hd.symm ▸ ud) (he.symm ▸ ue) free
      (snap.valid.closureOrigin.2.2.2 _ _ _ _ slot)
  exact ⟨rfl, by rw [(push_spec push).2.2.2.1], J, post, eq, _, .lamType slot oldD oldE, result⟩

private theorem matching {d' e' b'}
    (h : (if pi then nbe.Val.Pi d f b else .Lam d f b) = .Lam d' e' b' ∨
      (if pi then nbe.Val.Pi d f b else .Lam d f b) = .Pi d' e' b') :
    d = d' ∧ f = e' ∧ b = b' := by
  cases pi <;> rcases h with h | h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem binder_push {mid : nbe.Engine}
    (valid : Inv W G Δ old) (current : Inv W H Δ en) (trial : en.first_trial_env = nbe.NONE)
    (entry : BinderEntry W G Δ.context (EngineRd old) (pi, d, e, b) v)
    (env : CopiedEnv (EngineRd old) (EngineRd en) G H e f)
    (push : nbe.Engine.push en (if pi then .Pi d f b else .Lam d f b) = ok (w, mid))
    (insert : nbe.region.Engine.insert_closure mid pi d f b w = ok out) :
    ValResult W Δ old en G H v iter out iter w := by
  obtain ⟨hit, _, origin⟩ := entry
  obtain ⟨he, σ, before, after⟩ := env
  obtain ⟨_, _, slot, shape, ext, _⟩ := push_spec push
  have kind : (EngineRd old).slotVal v = some (.Lam d e b) ∨
      (EngineRd old).slotVal v = some (.Pi d e b) := by
    cases pi
    · exact .inl hit
    · exact .inr hit
  have closure := valid.closureOrigin.1 _ _ _ _ kind
  have world := valid.closureOrigin.2.2.1 _ _ _ _ kind
  have oldRead : ReadsVal (EngineRd old) v (if pi then .pi d σ b else .lam d σ b) := by
    cases pi
    · exact .lam hit before
    · exact .pi hit before
  have newRead : ReadsVal (EngineRd mid) w (if pi then .pi d σ b else .lam d σ b) := by
    cases pi
    · exact .lam slot (after.mono ext)
    · exact .pi slot (after.mono ext)
  obtain ⟨J, post, read, eq⟩ := current.of_push_closure (oNew := G.handles.val v) push
    (by cases pi <;> simp [nbe.Slot.whnfMemo])
    (by cases pi <;> simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo]) newRead
    (by intro _ _; cases pi <;> simp) (by intro _ _ _; cases pi <;> simp)
    (by intro _; cases pi <;> simp) (by cases pi <;> exact fun h => h)
    (fun _ _ _ h => by obtain ⟨rfl, rfl, rfl⟩ := matching h; rw [he]; exact closure)
    (fun _ _ _ h => by obtain ⟨rfl, rfl, rfl⟩ := matching h; exact ⟨EnvRep.isSome after, by rw [he]; exact origin⟩)
    (fun _ _ _ h => by obtain ⟨rfl, rfl, rfl⟩ := matching h; exact world)
  have inserted : BinderEntry W J Δ.context (EngineRd mid) (pi, d, f, b) w := by
    refine ⟨slot, EnvRep.isSome (after.mono ext), ?_⟩
    rw [eq, post.ghost.envOrigin after, he, origin]
  have next := post.inv.insertClosure insert inserted (fun _ => by rw [shape]; exact trial)
  have same : out.first_trial_env = en.first_trial_env := by
    cases h : mid.region <;>
      simp only [nbe.region.Engine.insert_closure, core.option.Option.as_mut, h, bind_ok] at insert <;>
      obtain ⟨⟨_, _⟩, _, insert⟩ := bind_eq_ok insert <;>
      cases Result.ok_injective insert <;> rw [shape]
  exact ⟨rfl, same, J, post.trans next, eq, _, oldRead, read.mono next.ext⟩

theorem binder_hit (valid : Inv W H Δ en)
    (entry : BinderEntry W G Δ.context (EngineRd old) (pi, d, e, b) v)
    (env : CopiedEnv (EngineRd old) (EngineRd en) G H e f)
    (get : nbe.region.Engine.lookup_closure en pi d f b = ok (some w)) :
    ValResult W Δ old en G H v iter en iter w := by
  obtain ⟨hit, _, origin⟩ := entry
  obtain ⟨slot, _, target⟩ := valid.lookupClosure get
  have eq := env.binderOrigin_eq origin target
  refine ⟨rfl, rfl, H, .refl valid, ?_⟩
  cases pi
  · exact .lam env eq hit slot
  · exact .pi env eq hit slot

theorem install_binder
    (snap : Snapshot W Δ old start G frame)
    (state : CursorOK W Δ old start G xs en H vs es ss)
    (ge : ¬ UScalar.cast .Usize v < frame.vals_mark)
    (slot : (EngineRd old).slotVal v = some (if pi then .Pi d e b else .Lam d e b))
    (planned : PlannedEnv frame.envs_mark xs e ref)
    (call : installValue en ns vs es iter (if pi then .Pi d ref b else .Lam d ref b) =
      ok (out, rest, w)) :
    ValResult W Δ old en G H v iter out rest w := by
  have entry := snap.binders v pi d e b ge slot
  cases pi <;> unfold installValue at call <;>
    obtain ⟨_, read, call⟩ := bind_eq_ok call <;>
    have env := state.resolveEnv snap planned read <;>
    obtain ⟨hit, get, call⟩ := bind_eq_ok call <;> cases hit
  all_goals first
    | cases Result.ok_injective call
      exact binder_hit state.post.inv entry env get
    | obtain ⟨⟨_, _⟩, push, call⟩ := bind_eq_ok call
      obtain ⟨_, inserted, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact binder_push snap.valid state.post.inv state.trial entry env push inserted

end Layered.Nbe.Physical.Region
