import Layered.Nbe.Physical.Contracts

/-! # Reading a neutral's cached reduction

A protected slot can have a result in the current frame. The side table
uses a widened value ID as key. Both hits give the same WHNF evidence. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

theorem Inv.lookupWhnf {W G Δ} {en : nbe.Engine} {v w : nbe.V}
    {slot : nbe.Slot} {h : nbe.Head} {sp : U32} {a : CVal}
    (hinv : Inv W G Δ en) (get : en.s.vals.val[v.val]? = some slot)
    (neutral : slot.val = .Neutral h sp) (read : ReadsVal (EngineRd en) v a)
    (call : nbe.region.Engine.get_whnf en v = ok (some w)) :
    ∃ b, ReadsVal (EngineRd en) w b ∧ ScopedBy a.Below b ∧
      UsableBy (G.handles.val v) (G.handles.val w) ∧
      Evidence W G.locals (G.handles.val v) (.whnf a b) := by
  simp only [nbe.region.Engine.get_whnf, lift, bind_ok] at call
  obtain ⟨s, idx, call⟩ := bind_eq_ok call
  have eq := vec_index_usize_eq idx
  rw [cast_u32_usize_val, get] at eq
  cases eq
  split at call
  · rename_i hit
    cases Result.ok_injective call
    have memo : slot.whnfMemo = slot.whnf_or_domain := by simp [nbe.Slot.whnfMemo, neutral]
    have ne : slot.whnf_or_domain ≠ nbe.NONE := by simpa [bne_iff_ne] using hit
    obtain ⟨_, b, va, wb, sc, usable, ev⟩ := hinv.cache.whnf v slot get (memo.symm ▸ ne)
    rw [memo] at wb usable
    cases Reads.functional read va
    exact ⟨b, wb, sc, usable, ev⟩
  split at call
  · cases Result.ok_injective call
  · rename_i f active
    split at call
    · obtain ⟨x, _, _, _, b, key, _, _, va, wb, sc, usable, ev⟩ :=
        (hinv.intern f active).whnf _ _ (table_get_has' call)
      have same : v = x := UScalar.eq_of_val_eq ((from_u64_u32_val v).symm.trans key)
      subst x
      cases Reads.functional read va
      exact ⟨b, wb, sc, usable, ev⟩
    · cases Result.ok_injective call

end Layered.Nbe.Physical
