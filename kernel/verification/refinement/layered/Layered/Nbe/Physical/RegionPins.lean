import Layered.Nbe.Physical.RegionTargets

/-! # Retaining redo hints

A hint has no semantic authority. Its value handle must stay live. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {en : nbe.Engine} {G H : Ghost}
  {frame : nbe.region.RegionFrame} {moved : alloc.vec.Vec nbe.V}

theorem pins_loop {t s s1 s2 e c s3 v v1 v2 t1 t2 v3 i b k cf o b1 n o1 i1 i2 i3 b2 a b3 i4 v4 i5
    hm hm1 hm2 o2 b4 o3 resume roots stamped whnf unfolded before removed e1 c1 s4 s5 s6 e2 c2} :
    ∀ iter rf j store rf',
    nbe.region.Engine.transfer_region_loop2 iter t s s1 s2 e c s3 v v1 v2 t1 t2 v3 i b k cf o b1 n
      o1 i1 i2 i3 b2 a b3 i4 v4 i5 hm hm1 hm2 o2 b4 o3 resume roots stamped whnf unfolded before
      moved rf removed j e1 c1 s4 s5 s6 e2 c2 = ok (store, rf') →
    store = s3 ∧ ∃ pairs, rf' = { rf with scratch := { rf.scratch with expensive_whnf := pairs } } ∧
      ∀ p ∈ pairs.val, p ∈ rf.scratch.expensive_whnf.val ∨ p.2 ∈ moved.val := by
  partial_induct nbe.region.Engine.transfer_region_loop2
  intro loop ih iter rf j store rf' call
  dsimp only at call
  obtain ⟨⟨item, _⟩, _, call⟩ := bind_eq_ok call
  cases item
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨rfl, _, rfl, fun _ mem => .inl mem⟩
  · obtain ⟨_, read, call⟩ := bind_eq_ok call
    obtain ⟨_, append, call⟩ := bind_eq_ok call
    obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨eq, pairs, same, all⟩ := ih _ _ _ _ _ call
    refine ⟨eq, pairs, same, ?_⟩
    intro p mem
    rcases all p mem with prior | live
    · dsimp only at prior
      rw [vec_push append, List.mem_append, List.mem_singleton] at prior
      rcases prior with prev | rfl
      · exact .inl prev
      · exact .inr (List.mem_of_getElem? (vec_index read))
    · exact .inr live

theorem pin_post {pairs : alloc.vec.Vec (U64 × nbe.V)} {r : Usize}
    (valid : Inv W G Δ en) (active : en.region = some frame)
    (live : ∀ p ∈ pairs.val, p ∈ frame.scratch.expensive_whnf.val ∨ ((EngineRd en).slotVal p.2).isSome) :
    EnginePost W G Δ en { en with region := some { frame with
      reclaimed := r
      scratch := { frame.scratch with expensive_whnf := pairs } } } G := by
  apply valid.of_region
  · rw [active]
    refine ⟨(fun h => nomatch h), ?_⟩
    rintro _ ⟨⟩
    exact ⟨_, rfl, fun _ m => ⟨m.vals, m.spines, m.args, m.envs, m.cells, m.nats, m.substs, m.locals⟩⟩
  · rw [active]; rfl
  · intro g hg
    cases hg
    have old := valid.intern frame active
    exact { old with ready := { old.ready with }, redo := fun p mem => (live p mem).elim (old.redo p) id }

theorem copied_mem {R S : Rd} {xs ys : List nbe.V}
    (copies : List.Forall₂ (CopiedVal R S G H) xs ys) (w : nbe.V) (mem : w ∈ ys) :
    (S.slotVal w).isSome := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_, _, _, read⟩ := copies.getElem i (hi.trans_eq copies.length_eq.symm) hi
  exact ReadsVal.isSome read

end Layered.Nbe.Physical.Region
