import Layered.Nbe.Physical.Region

/-! # Origins of captured cells

A reading alone specifies the value in each cell. The correspondence below
also identifies its original handle, so that a reconstructed environment
can reuse the original scope even when two equal values have different origins. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {R S U : Rd} {G H J : Ghost} {e f : nbe.EnvId} {a b : Rd.EnvCore}

def CellsBack (R S : Rd) (G H : Ghost) (e f : nbe.EnvId) : Prop :=
  ∀ i w, EnvHasCell S f i w → ∃ v, EnvHasCell R e i v ∧ H.handles.val w = G.handles.val v

structure CopiedFrame (R S : Rd) (G H : Ghost) (e f : nbe.EnvId) : Prop where
  env : CopiedEnv R S G H e f
  cells : CellsBack R S G H e f

theorem CopiedFrame.mono (copy : CopiedFrame R S G H e f)
    (ext : StoreExtends S U) (ghost : GhostExtends H J S) : CopiedFrame R U G J e f := by
  refine ⟨copy.env.mono ext ghost, ?_⟩
  obtain ⟨_, _, rep⟩ := copy.env.2
  intro i w hit
  have before := hit.back_of_envRep ext rep
  obtain ⟨v, cell, origin⟩ := copy.cells i w before
  obtain ⟨_, _, read⟩ := before.reads rep
  exact ⟨v, cell, (ghost.valOrigin read).trans origin⟩

theorem CopiedFrame.of_prefix (valid : EnvsReadOK U) (before : StoreExtends U R)
    (after : StoreExtends U S) (gb : GhostExtends J G U) (ga : GhostExtends J H U)
    (lt : e.val < U.s.envs.val.length) : CopiedFrame R S G H e e := by
  refine ⟨CopiedEnv.of_prefix valid before after gb ga lt, ?_⟩
  have allocated : (U.envAt e).isSome := by simp [Rd.envAt, lt]
  obtain ⟨node, found⟩ := Option.isSome_iff_exists.mp allocated
  obtain ⟨σ, rep⟩ := valid.1 e node found
  intro i w hit
  have cell := hit.back_of_envRep after rep
  obtain ⟨_, _, read⟩ := cell.reads rep
  exact ⟨w, cell.mono before, (ga.valOrigin read).trans (gb.valOrigin read).symm⟩

theorem CellsBack.root (new : S.envAt f = some b) (cons : b.frame_start = nbe.NONE)
    (empty : b.len = 0#u32) : CellsBack R S G H e f := by
  intro i w hit
  cases hit with
  | consZero h _ ne | consSucc h _ ne _ =>
    cases Option.some.inj (h.symm.trans new)
    exact False.elim (ne empty)
  | dense h ne | frame h ne | chain h ne =>
    cases Option.some.inj (h.symm.trans new)
    exact False.elim (ne cons)

theorem CellsBack.cons (old : R.envAt e = some a) (new : S.envAt f = some b)
    (cons : a.frame_start = nbe.NONE) (cons' : b.frame_start = nbe.NONE)
    (size : b.len = a.len) (value : H.handles.val b.value = G.handles.val a.value)
    (parent : CellsBack R S G H a.parent b.parent) : CellsBack R S G H e f := by
  intro i w hit
  cases hit with
  | consZero h _ ne =>
    cases Option.some.inj (h.symm.trans new)
    exact ⟨_, .consZero old cons (size ▸ ne), value⟩
  | consSucc h _ ne prev =>
    cases Option.some.inj (h.symm.trans new)
    obtain ⟨v, cell, origin⟩ := parent _ _ prev
    exact ⟨v, .consSucc old cons (size ▸ ne) cell, origin⟩
  | dense h ne | frame h ne | chain h ne =>
    cases Option.some.inj (h.symm.trans new)
    exact False.elim (ne cons')

theorem CellsBack.origin (cells : CellsBack R S G H e f) (valid : EnvOriginOK G R)
    (read : EnvsReadOK R) (old : R.envAt e = some a) :
    ∀ j v, EnvHasCell S f j v → UsableBy (G.handles.env e) (H.handles.val v) := by
  obtain ⟨σ, rep⟩ := read.1 _ _ old
  intro j w hit
  obtain ⟨v, cell, origin⟩ := cells j w hit
  rw [origin]
  exact valid _ _ _ _ rep cell

theorem CellsBack.dense {xs ys : List nbe.V}
    (old : R.envAt e = some a) (new : S.envAt f = some b)
    (frame : a.frame_start ≠ nbe.NONE) (dense : isDenseFrameWord a.frame_start = true)
    (frame' : b.frame_start ≠ nbe.NONE) (dense' : isDenseFrameWord b.frame_start = true)
    (size : b.len = a.len) (length : xs.length = a.len.val)
    (values : ∀ i (hi : i < xs.length), denseFrameValue R.s a.frame_start i = some (xs[i]'hi))
    (values' : ∀ i (hi : i < ys.length), denseFrameValue S.s b.frame_start i = some (ys[i]'hi))
    (copies : List.Forall₂ (CopiedVal R S G H) xs ys) : CellsBack R S G H e f := by
  intro i w hit
  cases hit with
  | consZero h eq | consSucc h eq =>
    cases Option.some.inj (h.symm.trans new)
    exact absurd eq frame'
  | dense h _ _ lt read =>
    cases Option.some.inj (h.symm.trans new)
    rw [size] at lt
    have xi := lt.trans_eq length.symm
    have yi := xi.trans_eq copies.length_eq
    cases Option.some.inj (read.symm.trans (values' i yi))
    exact ⟨_, .dense old frame dense lt (values i xi), (copies.getElem i xi yi).1⟩
  | frame h _ ne | chain h _ ne =>
    cases Option.some.inj (h.symm.trans new)
    exact absurd (ne.symm.trans dense') (by decide)

/-- Every set bit has a corresponding source and destination capture. -/
def CapturePairs (R S : Rd) (G H : Ghost) (a b : FrameRegion) : Prop :=
  ∀ i, a.mask.val.testBit i = true → ∃ v w,
    frameValue R.s a i = some v ∧ frameValue S.s b i = some w ∧ CopiedVal R S G H v w

theorem CapturePairs.forward {x y : FrameRegion} (pairs : CapturePairs R S G H x y) :
    CopiedCells R S G H x y := by
  intro i bit v read
  obtain ⟨u, w, old, new, copy⟩ := pairs i bit
  cases Option.some.inj (old.symm.trans read)
  exact ⟨w, new, copy⟩

theorem CellsBack.sparse (old : R.envAt e = some a) (new : S.envAt f = some b)
    (frame : a.frame_start ≠ nbe.NONE) (sparse : isDenseFrameWord a.frame_start = false)
    (frame' : b.frame_start ≠ nbe.NONE) (sparse' : isDenseFrameWord b.frame_start = false)
    (size : b.len = a.len) (mask : b.presence = a.presence)
    (parent : 64 < a.len.val → CopiedFrame R S G H a.parent b.parent)
    (pairs : CapturePairs R S G H a.region b.region) : CellsBack R S G H e f := by
  intro i w hit
  cases hit with
  | consZero h eq | consSucc h eq =>
    cases Option.some.inj (h.symm.trans new)
    exact absurd eq frame'
  | dense h _ ne =>
    cases Option.some.inj (h.symm.trans new)
    exact absurd (ne.symm.trans sparse') (by decide)
  | frame h _ _ low lt bit read =>
    cases Option.some.inj (h.symm.trans new)
    rw [mask] at bit
    rw [size] at lt
    obtain ⟨u, v, prev, now, copy⟩ := pairs i bit
    cases Option.some.inj (now.symm.trans read)
    exact ⟨_, .frame old frame sparse low lt bit prev, copy.1⟩
  | chain h _ _ link pos width below =>
    cases Option.some.inj (h.symm.trans new)
    have parent := parent (by rw [size] at width; omega)
    obtain ⟨_, _, src, dst⟩ := parent.env
    obtain ⟨p, hp, _, lp⟩ := src.node
    obtain ⟨q, hq, _, lq⟩ := dst.node
    cases Option.some.inj (hq.symm.trans link)
    obtain ⟨v, cell, origin⟩ := parent.cells _ _ below
    rw [size, ← lp.trans lq.symm]
    exact ⟨v, .chain old frame sparse hp (by omega) (by rw [size] at width; omega) cell, origin⟩

end Layered.Nbe.Physical.Region
