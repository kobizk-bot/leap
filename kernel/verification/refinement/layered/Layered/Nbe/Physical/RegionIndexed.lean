import Layered.Nbe.Physical.RegionCaptures

/-! # Reinstallation of indexed sparse frames

An indexed source has a canonical width and its scope is determined by
the captures. A plain sparse chunk need not satisfy either property. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old en out : nbe.Engine} {G H J : Ghost}
  {R S : Rd} {a b : Rd.EnvCore} {e f : nbe.EnvId} {xs ys : List nbe.V}

structure Canonical (R : Rd) (G : Ghost) (e : nbe.EnvId) (a : Rd.EnvCore) (xs : List nbe.V) : Prop where
  slot : R.envAt e = some a
  sparse : a.frame_start ≠ nbe.NONE
  kind : isDenseFrameWord a.frame_start = false
  bound : a.len.val ≤ 64
  width : a.len = U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros a.presence)
  bits : a.presence.val < 2 ^ a.len.val
  origin : G.handles.env e = LocalOrigin.joinList (xs.map G.handles.val)
  captures : Captures R a xs

theorem Canonical.of_entry (hit : FrameEntry G R e)
    (slot : R.envAt e = some a) (captured : Captures R a xs) : Canonical R G e a xs := by
  obtain ⟨_, _, _, read, _, sparse, kind, ⟨bound, width⟩, bits, len, stored, origin⟩ := hit
  cases Option.some.inj (read.symm.trans slot)
  cases captured.unique (.indexed len stored)
  exact ⟨slot, sparse, kind, bound, width, bits, origin, captured⟩

theorem Canonical.cell (src : Canonical R G e a xs) (i : Nat) (hi : i < xs.length) :
    EnvHasCell R e ((maskIndices 64 a.presence.val)[i]'(src.captures.length ▸ hi)) (xs[i]'hi) := by
  have atI := List.getElem?_eq_getElem (src.captures.length ▸ hi :
    i < (maskIndices 64 a.presence.val).length)
  obtain ⟨low, bit⟩ := maskIndices_mem.mp (List.mem_of_getElem? atI)
  refine .frame src.slot src.sparse src.kind low ?_ bit
    (src.captures.read bit i hi (bitsBelow_maskIndices atI))
  by_contra ge
  have no := Nat.testBit_lt_two_pow
    (src.bits.trans_le (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt ge)))
  exact absurd (no.symm.trans bit) (by decide)

theorem Canonical.transfer (src : Canonical R G e a xs)
    (valid : EnvsReadOK R) (new : S.envAt f = some b)
    (sparse : b.frame_start ≠ nbe.NONE) (kind : isDenseFrameWord b.frame_start = false)
    (size : b.len = a.len) (mask : b.presence = a.presence)
    (subst : CopiedSubst R S a.subst b.subst)
    (origin : H.handles.env f = G.handles.env e)
    (stored : FrameStorage S b ys) (copies : List.Forall₂ (CopiedVal R S G H) xs ys) :
    CopiedFrame R S G H e f := by
  have target : Captures S b ys := .indexed
    (by rw [mask, ← src.captures.length]; exact copies.length_eq.symm) stored
  have pairs := src.captures.pairs target mask copies
  have impossible : ¬64 < a.len.val := Nat.not_lt_of_le src.bound
  exact ⟨.sparse valid src.slot new src.sparse src.kind sparse kind size mask subst origin
    (fun h => (impossible h).elim) pairs.forward,
    .sparse src.slot new src.sparse src.kind sparse kind size mask
      (fun h => (impossible h).elim) pairs⟩

theorem Canonical.install {sb : U32} {values : Slice nbe.V}
    (src : Canonical (EngineRd old) G e a xs)
    (before : Inv W G Δ old) (current : Inv W H Δ en) (nonempty : 0 < en.s.envs.val.length)
    (subst : CopiedSubst (EngineRd old) (EngineRd en) a.subst sb)
    (copies : List.Forall₂ (CopiedVal (EngineRd old) (EngineRd en) G H) xs values.val)
    (call : nbe.Engine.intern_frame en sb a.presence values = ok (f, out)) :
    ∃ J, EnginePost W H Δ en out J ∧ out.first_trial_env = en.first_trial_env ∧
      CopiedFrame (EngineRd old) (EngineRd out) G J e f := by
  obtain ⟨σ, rep⟩ := before.envsRead.1 _ _ src.slot
  obtain ⟨_, read, sub, _⟩ := rep.nodeOpt
  cases Option.some.inj (read.symm.trans src.slot)
  have allow : ∃ scope, (G.handles.env e).Allows scope := by
    cases G.handles.env e with
    | independent => exact ⟨Δ, trivial⟩
    | dependent c => exact ⟨{ Δ with context := c }, rfl⟩
  obtain ⟨scope, okScope⟩ := allow
  have len := copies.length_eq.symm.trans src.captures.length
  have cells : ∀ i (hi : i < values.val.length),
      ∃ x, σ.cell ((maskIndices 64 a.presence.val)[i]'(len ▸ hi)) = some x ∧
        ReadsVal (EngineRd en) (values.val[i]'hi) x ∧
        UsableBy (G.handles.env e) (H.handles.val (values.val[i]'hi)) := by
    intro i hi
    have xi := hi.trans_eq copies.length_eq.symm
    have cell := src.cell i xi
    obtain ⟨x, hit, read⟩ := cell.reads rep
    have copy := copies.getElem i xi hi
    exact ⟨x, hit, copy.read read, by rw [copy.1]; exact before.envOrigin _ _ _ _ rep cell⟩
  obtain ⟨J, _, node, post, _, entry, sparse, kind, _, mask, _, _, _, _, placed⟩ :=
    intern_frame_spec_gen current nonempty okScope (subst _ sub) len cells call
  refine ⟨J, post, placed.trial, src.transfer before.envsRead (b := Rd.EnvCore.ofNode node)
    (by simp [Rd.envAt, entry]) sparse kind ?_ mask ?_ ?_ placed.storage ?_⟩
  · change node.len = a.len
    rw [placed.width, mask, src.width]
  · change CopiedSubst _ _ _ node.subst
    rw [placed.substitution]
    exact subst.mono post.ext
  · rw [placed.origin, CopiedVal.origins copies, src.origin]
  · exact copies.imp (fun _ _ copy => copy.mono post.ext post.ghost)

end Layered.Nbe.Physical.Region
