import Layered.Nbe.Physical.RegionReinstall

/-! # Publishing remapped side-table targets -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start en out : nbe.Engine} {G H : Ghost}
  {frame active : nbe.region.RegionFrame} {v w : nbe.V} {key : U64} {mark : Usize}

theorem decode {n l : U32} (pack : table.pack n l = ok key) :
    UScalar.cast .U32 (UScalar.wrapping_shr_IScalar key 32#i32) = n ∧
    UScalar.cast .U32 key = l := by
  have eq := memo_key_words_pack pack
  simp only [memoKeyWords, Std.Array.make_val, List.cons.injEq, and_true] at eq
  exact ⟨eq.2, eq.1⟩

theorem transfer_whnf (snap : Snapshot W Δ old start G frame)
    (post : EnginePost W G Δ start en H)
    (entry : ProtectedWhnf W G (EngineRd old) frame.vals_mark key v)
    (copy : CopiedVal (EngineRd old) (EngineRd en) G H v w) :
    ProtectedWhnf W H (EngineRd en) frame.vals_mark key w := by
  obtain ⟨u, h, sp, a, b, eq, lt, raw, read, target, scope, usable, evidence⟩ := entry
  have pre := (snap.vals u (by rw [← cast_u32_usize_val u] at lt; exact lt)).mono post.ext post.ghost
  have new := pre.read read
  obtain ⟨_, hit⟩ := Option.isSome_iff_exists.mp (ReadsVal.isSome new)
  obtain ⟨slot, get, val⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨hd, args, tag⟩ := new.neutral_slot (read.isNeutral_of_slot raw) get
  refine ⟨u, hd, args, a, b, eq, lt, ?_, new, copy.read target, scope, ?_⟩
  · exact (congrArg (Option.map nbe.Slot.val) get).trans (congrArg some tag)
  · rw [pre.1, copy.1]
    exact ⟨usable, evidence.mono_locals post.ghost.locals⟩

theorem exit_stamp (valid : Inv W H Δ en) (idle : en.region = none)
    (entry : ProtectedWhnf W H (EngineRd en) mark key w)
    (call : nbe.region.Engine.stamp_region_whnf_on_exit en (UScalar.cast .U32 key) w = ok out) :
    EnginePost W H Δ en out H := by
  obtain ⟨u, h, sp, a, b, eq, _, raw, read, target, scope, usable, evidence⟩ := entry
  have keyEq : UScalar.cast .U32 key = u := by
    apply UScalar.eq_of_val_eq
    change (key.bv.setWidth 32).toNat = u.bv.toNat
    rw [BitVec.toNat_setWidth]
    change key.bv.toNat = u.bv.toNat at eq
    rw [eq, Nat.mod_eq_of_lt u.bv.isLt]
  rw [keyEq] at call
  unfold nbe.region.Engine.stamp_region_whnf_on_exit at call
  obtain ⟨_, cast, call⟩ := bind_eq_ok call
  cases Result.ok_injective cast
  obtain ⟨slot, get, call⟩ := bind_eq_ok call
  split at call
  · have hit := vec_index get
    rw [cast_u32_usize_val] at hit
    have tag : slot.val = .Neutral h sp := Option.some.inj
      ((congrArg (Option.map nbe.Slot.val) hit).symm.trans raw)
    exact valid.stamp hit tag read target scope usable evidence (by
      simpa only [nbe.region.Engine.set_whnf, idle] using call)
  · cases Result.ok_injective call
    exact .refl valid

theorem resume_stamp {t : table.Table nbe.V}
    (valid : Inv W H Δ en) (live : en.region = some active)
    (entry : ProtectedWhnf W H (EngineRd en) active.vals_mark key w)
    (call : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      active.scratch.whnf key w = ok t) :
    EnginePost W H Δ en
      { en with region := some { active with scratch := { active.scratch with whnf := t } } } H := by
  apply valid.of_scratch (by rw [live]; exact ⟨_, rfl, trivial⟩)
  intro g hg
  cases hg
  have before := valid.intern active live
  have notEmpty : key ≠ core.num.U64.MAX := by
    obtain ⟨u, _, _, _, _, eq, _⟩ := entry
    have k : key = core.convert.num.FromU64U32.from u :=
      UScalar.eq_of_val_eq (eq.trans (from_u64_u32_val u).symm)
    exact k.symm ▸ table_key_u32_live u
  refine { before with
    ready := { before.ready with whnf := before.ready.whnf.insert notEmpty call }
    whnf := ?_ }
  intro k v hit
  rcases table_insert_has call hit with ⟨rfl, rfl⟩ | keep
  · exact entry
  · exact before.whnf k v keep

end Layered.Nbe.Physical.Region
