import Layered.Terms.MetaPush

/-!
# Inline Metadata Writes (`scope_backend.rs`: `Storage::try_push_inline`, `push_binary_inline`)

`try_push_inline` writes the common shapes without computing a `Meta`: it packs the metadata of a
leaf directly, and that of a binder, application, `Let` or `Proj` from its children's packed fields
(combining their inline masks and bounds, or their wide masks into a fresh slot). Each lemma here
shows the packed fields it writes encode exact metadata (`CellMetaOK`) for the node's term.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Models

namespace Layered.Terms

/-! ### Scalars of the inline writes -/

theorem u32_shl_one_val {i : U32} (hi : i.val < 32) : (U32.wrapping_shl 1#u32 i).val = 2 ^ i.val := by
  change (U32.wrapping_shl 1#u32 i).bv.toNat = _
  rw [U32.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hi]
  change (((1#u32).bv) <<< i.val).toNat = 2 ^ i.val
  rw [BitVec.toNat_shiftLeft]
  have fit : 2 ^ i.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hi
  change (1 <<< i.val) % 2 ^ 32 = 2 ^ i.val
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt fit]

theorem u64_shl_one_val {i : U32} (hi : i.val < 64) : (U64.wrapping_shl 1#u64 i).val = 2 ^ i.val := by
  change (U64.wrapping_shl 1#u64 i).bv.toNat = _
  rw [U64.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hi]
  change (((1#u64).bv) <<< i.val).toNat = 2 ^ i.val
  rw [BitVec.toNat_shiftLeft]
  have fit : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hi
  change (1 <<< i.val) % 2 ^ 64 = 2 ^ i.val
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt fit]

theorem u32_add_one_val {i : U32} (hi : i.val < 4294967295) : (U32.wrapping_add i 1#u32).val = i.val + 1 := by
  rw [U32.wrapping_add_val_eq]
  have : (1#u32 : U32).val = 1 := rfl
  rw [this, UScalar.size_def]
  exact Nat.mod_eq_of_lt (by change i.val + 1 < 2 ^ 32; omega)

theorem u32_to_u16_val {x : U32} (hx : x.val < 65536) : (UScalar.cast .U16 x).val = x.val := by
  change (BitVec.setWidth 16 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by change x.val < _; omega)

theorem u16_ne_max_of_lt {x : U16} (h : x.val < 65535) : x ≠ core.num.U16.MAX := fun he => by
  rw [he, u16max_val] at h; omega

theorem bits_two_pow (i : Nat) (hi : i < 64) :
    ∀ k, (k < 64 ∧ (2 ^ i).testBit k = true) ↔ i = k := fun k => by
  rw [Nat.testBit_two_pow]
  constructor
  · rintro ⟨-, h⟩; exact of_decide_eq_true h
  · rintro rfl; exact ⟨hi, decide_eq_true rfl⟩

/-- A cell whose flags are a polymorphism bit stores free bound zero inline. -/
theorem inlineFree_bool (a b u : U32) (kind : scope_backend.PackedKind) (rng : U16) (leaf : Bool) :
    inlineFree ⟨a, b, u, kind, core.convert.num.FromU8Bool.from leaf, rng⟩ < scope_backend.FREE_SAT ∧
      (inlineFree ⟨a, b, u, kind, core.convert.num.FromU8Bool.from leaf, rng⟩).val = 0 := by
  unfold inlineFree
  rw [free_shift_val, free_sat_val]
  change UScalar.wrapping_shr_UScalar (core.convert.num.FromU8Bool.from leaf) 1#u8 < 127#u8 ∧
    (UScalar.wrapping_shr_UScalar (core.convert.num.FromU8Bool.from leaf) 1#u8).val = 0
  cases leaf <;> decide

theorem inlineFree_zero (a b u : U32) (kind : scope_backend.PackedKind) (rng : U16) :
    inlineFree ⟨a, b, u, kind, 0#u8, rng⟩ < scope_backend.FREE_SAT ∧
      (inlineFree ⟨a, b, u, kind, 0#u8, rng⟩).val = 0 :=
  inlineFree_bool a b u kind rng false

theorem bool_flag_zero {leaf : Bool} (h : (core.convert.num.FromU8Bool.from leaf &&& 1#u8) = 0#u8) :
    leaf = false := by
  cases leaf
  · rfl
  · exact absurd h (by decide)

/-! ### Leaf cells -/

/-- A `Sort`, `Const`, `Nat` or `Str` cell written inline: no loose indices, free bound zero, and the
leaf flag as its polymorphism bit. -/
theorem leaf_cell {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e a b : U32}
    {kind : scope_backend.PackedKind} {leaf : Bool} {raw : RawTerm} (hl : raw.looseBound = 0)
    (ho : ∀ i, ¬ raw.Occurs i) (hf : raw.freeBound = 0)
    (hpoly : leaf = false → raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32) :
    CellMetaOK L S e ⟨a, b, 0#u32, kind, core.convert.num.FromU8Bool.from leaf, 0#u16⟩ raw := by
  obtain ⟨hlt, hv⟩ := inlineFree_bool a b 0#u32 kind 0#u16 leaf
  exact cellMeta_closed hl ho (fun _ => by rw [hv, hf]) (fun hns => absurd hlt hns)
    (fun hz => hpoly (bool_flag_zero hz)) hunary hconst

/-- A `Bound` cell below index 31, with the inline mask `1 << i`. -/
theorem bound_short_cell {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e i : U32}
    (hi : i.val < 31) :
    CellMetaOK L S e ⟨i, 0#u32, U32.wrapping_shl 1#u32 i, .Bound, 0#u8,
      UScalar.cast .U16 (U32.wrapping_add i 1#u32)⟩ (.bound i.val) := by
  obtain ⟨hlt, hv⟩ := inlineFree_zero i 0#u32 (U32.wrapping_shl 1#u32 i) .Bound
    (UScalar.cast .U16 (U32.wrapping_add i 1#u32))
  have hr : (UScalar.cast .U16 (U32.wrapping_add i 1#u32)).val = i.val + 1 := by
    rw [u32_to_u16_val (by rw [u32_add_one_val (by omega)]; omega), u32_add_one_val (by omega)]
  have hne : UScalar.cast .U16 (U32.wrapping_add i 1#u32) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hr]; omega)
  have hu := u32_shl_one_val (i := i) (by omega)
  have hpow : (U32.wrapping_shl 1#u32 i).val < 2 ^ 31 := by
    rw [hu]; exact Nat.pow_lt_pow_right (by omega) hi
  refine ⟨fun _ => by rw [hv]; rfl, fun hns => absurd hlt hns, fun _ => by rw [hr]; rfl,
    fun hm => absurd hm hne, fun _ => .inr (.inl ⟨and_wide_zero hpow, fun _ k => ?_⟩),
    fun _ => trivial, fun _ => rfl, fun _ h => nomatch h⟩
  rw [core.convert.num.FromU64U32.from_val_eq, hu, bits_two_pow i.val (by omega) k]
  rfl

/-- A `Bound` cell from index 64 on, with the mask `U_ALL`. -/
theorem bound_all_cell {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e i : U32}
    (hi : i.val < 65534) :
    CellMetaOK L S e ⟨i, 0#u32, scope_backend.U_ALL, .Bound, 0#u8,
      UScalar.cast .U16 (U32.wrapping_add i 1#u32)⟩ (.bound i.val) := by
  obtain ⟨hlt, hv⟩ := inlineFree_zero i 0#u32 scope_backend.U_ALL .Bound
    (UScalar.cast .U16 (U32.wrapping_add i 1#u32))
  have hr : (UScalar.cast .U16 (U32.wrapping_add i 1#u32)).val = i.val + 1 := by
    rw [u32_to_u16_val (by rw [u32_add_one_val (by omega)]; omega), u32_add_one_val (by omega)]
  have hne : UScalar.cast .U16 (U32.wrapping_add i 1#u32) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hr]; omega)
  exact ⟨fun _ => by rw [hv]; rfl, fun hns => absurd hlt hns, fun _ => by rw [hr]; rfl,
    fun hm => absurd hm hne, fun _ => .inl rfl, fun _ => trivial, fun _ => rfl, fun _ h => nomatch h⟩

/-- A `Bound` cell for an index in `31..64`, with its mask `1 << i` in a wide slot. -/
theorem bound_wide_cell {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e i v : U32}
    (hi : 31 ≤ i.val) (hi64 : i.val < 64) (hv : v.val < 2 ^ 31 - 1)
    (hcell : arenaCell S.wide_masks v.val = some (U64.wrapping_shl 1#u64 i)) :
    CellMetaOK L S e ⟨i, 0#u32, 2147483648#u32 ||| v, .Bound, 0#u8,
      UScalar.cast .U16 (U32.wrapping_add i 1#u32)⟩ (.bound i.val) := by
  obtain ⟨hlt, hfv⟩ := inlineFree_zero i 0#u32 (2147483648#u32 ||| v) .Bound
    (UScalar.cast .U16 (U32.wrapping_add i 1#u32))
  have hr : (UScalar.cast .U16 (U32.wrapping_add i 1#u32)).val = i.val + 1 := by
    rw [u32_to_u16_val (by rw [u32_add_one_val (by omega)]; omega), u32_add_one_val (by omega)]
  have hne : UScalar.cast .U16 (U32.wrapping_add i 1#u32) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hr]; omega)
  obtain ⟨hw, hl, hna⟩ := wide_ref_spec hv
  have hsv := u64_shl_one_val (i := i) hi64
  have hnall : U64.wrapping_shl 1#u64 i ≠ scope_backend.ALL_VARIABLES := fun he => by
    have := congrArg UScalar.val he
    rw [hsv, all_val] at this
    have h1 : 2 ^ i.val < 2 ^ 64 - 1 := by
      have := Nat.pow_lt_pow_right (a := 2) (by omega) hi64
      have h2 : 2 ^ i.val ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  have hge31 : 2 ^ 31 ≤ (U64.wrapping_shl 1#u64 i).val := by
    rw [hsv]; exact Nat.pow_le_pow_right (by omega) hi
  refine ⟨fun _ => by rw [hfv]; rfl, fun hns => absurd hlt hns, fun _ => by rw [hr]; rfl,
    fun hm => absurd hm hne, fun _ => .inr (.inr ⟨hw, hna, _, by rw [hl]; exact hcell, hge31, hnall,
      fun _ k => ?_⟩), fun _ => trivial, fun _ => rfl, fun _ h => nomatch h⟩
  rw [hsv, bits_two_pow i.val hi64 k]
  rfl

/-! ### Combining children's fields -/

theorem lt_free_sat_iff (x : U8) : x < scope_backend.FREE_SAT ↔ x.val < 127 := by
  rw [free_sat_val, UScalar.lt_equiv]; rfl

theorem u8_max_val (x y : U8) : (core.cmp.impls.OrdU8.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU8.max
  split
  · rename_i h; have : y.val < x.val := h; omega
  · rename_i h; have : ¬ y.val < x.val := h; omega

theorem u32_max_val (x y : U32) : (core.cmp.impls.OrdU32.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU32.max
  split
  · rename_i h; have : y.val < x.val := h; omega
  · rename_i h; have : ¬ y.val < x.val := h; omega

theorem wide_zero_iff (x : U32) : (x &&& 2147483648#u32) = 0#u32 ↔ x.val < 2 ^ 31 := by
  refine ⟨fun h => ?_, and_wide_zero⟩
  have h2 := congrArg UScalar.val h
  rw [UScalar.val_and] at h2
  change x.val &&& 2 ^ 31 = 0 at h2
  have hx : x.val < 2 ^ 32 := by scalar_tac
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases hj31 : j = 31
  · subst hj31
    have := congrArg (fun n => Nat.testBit n 31) h2
    simp only [Nat.testBit_and, Nat.zero_testBit] at this
    by_contra hc
    have hc' : x.val.testBit 31 = true := by simpa using hc
    have h31 : Nat.testBit (2 ^ 31) 31 = true := by decide
    have h2147 : Nat.testBit 2147483648 31 = true := by decide
    simp [hc', h2147] at this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

theorem from64_or (x y : U32) :
    core.convert.num.FromU64U32.from (x ||| y) =
      core.convert.num.FromU64U32.from x ||| core.convert.num.FromU64U32.from y :=
  UScalar.eq_of_val_eq (by
    rw [UScalar.val_or, core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq,
      core.convert.num.FromU64U32.from_val_eq, UScalar.val_or])

theorem from64_ne_all (x : U32) : core.convert.num.FromU64U32.from x ≠ scope_backend.ALL_VARIABLES := fun h => by
  have := congrArg UScalar.val h
  rw [core.convert.num.FromU64U32.from_val_eq, all_val] at this
  have : x.val < 2 ^ 32 := by scalar_tac
  omega

/-- Two inline masks combine into an inline mask by `|`. -/
theorem inline_or {x y : U32} {P Q : Nat → Prop} (hx0 : (x &&& 2147483648#u32) = 0#u32)
    (hy0 : (y &&& 2147483648#u32) = 0#u32) (hx : MaskP (core.convert.num.FromU64U32.from x) P)
    (hy : MaskP (core.convert.num.FromU64U32.from y) Q) :
    ((x ||| y) &&& 2147483648#u32) = 0#u32 ∧
      MaskP (core.convert.num.FromU64U32.from (x ||| y)) (fun i => P i ∨ Q i) := by
  rw [wide_zero_iff] at hx0 hy0 ⊢
  refine ⟨by rw [UScalar.val_or]; exact Nat.or_lt_two_pow hx0 hy0, ?_⟩
  rw [from64_or]
  exact hx.or hy

/-- An inline mask shifted right by one (under a binder) stays an inline mask. -/
theorem inline_shr {y : U32} {Q : Nat → Prop} (hy0 : (y &&& 2147483648#u32) = 0#u32)
    (hy : MaskP (core.convert.num.FromU64U32.from y) Q) :
    (UScalar.wrapping_shr_IScalar y 1#i32 &&& 2147483648#u32) = 0#u32 ∧
      MaskP (core.convert.num.FromU64U32.from (UScalar.wrapping_shr_IScalar y 1#i32)) (fun i => Q (i + 1)) := by
  have hz : (UScalar.wrapping_shr_IScalar y 1#i32).val = y.val >>> 1 := by
    change (UScalar.wrapping_shr_IScalar y 1#i32).bv.toNat = y.bv.toNat >>> 1
    rw [UScalar.wrapping_shr_IScalar_bv_eq]
    have h1 : (1#i32 : I32).bv.toNat % UScalarTy.U32.numBits = 1 := by decide
    rw [h1]
    exact BitVec.toNat_ushiftRight _ _
  rw [wide_zero_iff] at hy0 ⊢
  refine ⟨by rw [hz, Nat.shiftRight_eq_div_pow]; omega, ?_⟩
  exact hy.shr (from64_ne_all y) (by
    rw [core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq, hz])

theorem wide_zero_of_or {x y : U32} (h : ((x ||| y) &&& 2147483648#u32) = 0#u32) :
    (x &&& 2147483648#u32) = 0#u32 ∧ (y &&& 2147483648#u32) = 0#u32 := by
  rw [wide_zero_iff, UScalar.val_or] at h
  rw [wide_zero_iff, wide_zero_iff]
  exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩

/-- An inline mask field of a cell whose encoding is exact: its loose bound is short and the mask
is exact. -/
theorem CellMetaOK.inline_mask {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {e : U32} {p : scope_backend.PackedNode} {raw : RawTerm} (h : CellMetaOK L s e p raw)
    (hz : (p.u &&& 2147483648#u32) = 0#u32) :
    p.rng ≠ core.num.U16.MAX ∧ MaskP (core.convert.num.FromU64U32.from p.u) raw.Occurs := by
  have hr : p.rng ≠ core.num.U16.MAX := fun hm => (h.wideBound hm).1 hz
  refine ⟨hr, ?_⟩
  rcases h.mask hr with hu | ⟨-, hm⟩ | ⟨hnz, -⟩
  · rw [hu] at hz; exact absurd hz u_all_wide
  · exact hm
  · exact absurd hz hnz

private theorem u8_ext' {x y : U8} (h : x.bv = y.bv) : x = y := by
  cases x; cases y; cases h; rfl

private theorem low_bit_lt (f : BitVec 8) : (f &&& 1#8).toNat < 2 := by
  rw [BitVec.toNat_and, show (1#8 : BitVec 8).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

private theorem flag_bits_inline (x f : BitVec 8) (hx : x < 127) :
    ((x.shiftLeft 1 ||| (f &&& 1#8)).ushiftRight 1 = x) ∧
      (((x.shiftLeft 1 ||| (f &&& 1#8)) &&& 1#8) = 0#8 → (f &&& 1#8) = 0#8) := by
  have hx' : x.toNat < 128 := by rw [BitVec.lt_def] at hx; simp at hx; omega
  exact ⟨pack_shr x _ hx' (low_bit_lt f), (pack_low x _ hx' (low_bit_lt f)).mp⟩

private theorem flag_bits_sat (f : BitVec 8) :
    (((127#8).shiftLeft 1 ||| (f &&& 1#8)).ushiftRight 1 = 127#8) ∧
      ((((127#8).shiftLeft 1 ||| (f &&& 1#8)) &&& 1#8) = 0#8 → (f &&& 1#8) = 0#8) :=
  ⟨pack_shr 127#8 _ (by decide) (low_bit_lt f), (pack_low 127#8 _ (by decide) (low_bit_lt f)).mp⟩

private theorem or_low_bits (f1 f2 : BitVec 8) (h : ((f1 ||| f2) &&& 1#8) = 0#8) :
    (f1 &&& 1#8) = 0#8 ∧ (f2 &&& 1#8) = 0#8 := by
  have h1 : (1#8 : BitVec 8).toNat = 1 := rfl
  have h0 : (0#8 : BitVec 8).toNat = 0 := rfl
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_or, h1, h0, Nat.and_one_is_mod,
    show (2 : Nat) = 2 ^ 1 from rfl, Nat.or_mod_two_pow] at this
  have ha : f1.toNat % 2 ^ 1 = 0 := Nat.eq_zero_of_le_zero (this ▸ Nat.left_le_or)
  have hb : f2.toNat % 2 ^ 1 = 0 := Nat.eq_zero_of_le_zero (this ▸ Nat.right_le_or)
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_and, h1, h0, Nat.and_one_is_mod]; simpa using ha
  · rw [BitVec.toNat_and, h1, h0, Nat.and_one_is_mod]; simpa using hb

theorem flags_inline {x f : U8} (hx : x.val < 127) :
    UScalar.wrapping_shr_UScalar (UScalar.wrapping_shl_UScalar x scope_backend.FREE_SHIFT ||| (f &&& 1#u8))
        scope_backend.FREE_SHIFT = x ∧
      ((UScalar.wrapping_shl_UScalar x scope_backend.FREE_SHIFT ||| (f &&& 1#u8)) &&& 1#u8 = 0#u8 →
        (f &&& 1#u8) = 0#u8) := by
  rw [free_shift_val]
  have h1 : (1#u8 : U8).bv.toNat % UScalarTy.U8.numBits = 1 := by decide
  have hone : (1#u8 : U8).bv = 1#8 := rfl
  have hzero : (0#u8 : U8).bv = 0#8 := rfl
  have hxb : x.bv < 127#8 := by rw [BitVec.lt_def]; exact hx
  obtain ⟨k1, k2⟩ := flag_bits_inline x.bv f.bv hxb
  refine ⟨u8_ext' ?_, fun h => u8_ext' ?_⟩
  · simp only [UScalar.wrapping_shr_UScalar_bv_eq, UScalar.bv_or, UScalar.bv_and,
      UScalar.wrapping_shl_UScalar_bv_eq, hone]
    exact k1
  · have hb := congrArg UScalar.bv h
    simp only [UScalar.bv_and, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, hone, hzero] at hb
    simp only [UScalar.bv_and, hone, hzero]
    exact k2 hb

theorem flags_sat (f : U8) :
    ¬ UScalar.wrapping_shr_UScalar
        (UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT ||| (f &&& 1#u8))
        scope_backend.FREE_SHIFT < scope_backend.FREE_SAT ∧
      ((UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT ||| (f &&& 1#u8)) &&&
        1#u8 = 0#u8 → (f &&& 1#u8) = 0#u8) := by
  rw [free_shift_val, free_sat_val]
  have h1 : (1#u8 : U8).bv.toNat % UScalarTy.U8.numBits = 1 := by decide
  have hone : (1#u8 : U8).bv = 1#8 := rfl
  have hzero : (0#u8 : U8).bv = 0#8 := rfl
  have h127 : (127#u8 : U8).bv = 127#8 := rfl
  obtain ⟨k1, k2⟩ := flag_bits_sat f.bv
  have hshr : UScalar.wrapping_shr_UScalar
      (UScalar.wrapping_shl_UScalar 127#u8 1#u8 ||| (f &&& 1#u8)) 1#u8 = 127#u8 := by
    apply u8_ext'
    simp only [UScalar.wrapping_shr_UScalar_bv_eq, UScalar.bv_or, UScalar.bv_and,
      UScalar.wrapping_shl_UScalar_bv_eq, hone, h127]
    exact k1
  refine ⟨by rw [hshr]; decide, fun h => u8_ext' ?_⟩
  have hb := congrArg UScalar.bv h
  simp only [UScalar.bv_and, UScalar.bv_or, UScalar.wrapping_shl_UScalar_bv_eq, hone, hzero, h127] at hb
  simp only [UScalar.bv_and, hone, hzero]
  exact k2 hb

theorem or_low_zero {f1 f2 : U8} (h : ((f1 ||| f2) &&& 1#u8) = 0#u8) :
    (f1 &&& 1#u8) = 0#u8 ∧ (f2 &&& 1#u8) = 0#u8 := by
  have hone : (1#u8 : U8).bv = 1#8 := rfl
  have hzero : (0#u8 : U8).bv = 0#8 := rfl
  have hb := congrArg UScalar.bv h
  simp only [UScalar.bv_and, UScalar.bv_or, hone, hzero] at hb
  obtain ⟨c1, c2⟩ := or_low_bits f1.bv f2.bv hb
  exact ⟨u8_ext' (by simp only [UScalar.bv_and, hone, hzero]; exact c1),
    u8_ext' (by simp only [UScalar.bv_and, hone, hzero]; exact c2)⟩

/-- The binary cell written from children `pa`, `pb` (both with short loose bounds): its loose bound
is the children's combined bound, its flags pack the combined free bound (inline, or saturated with
the bound recorded in the tail) and the children's polymorphism bits, and its mask field is exact. -/
theorem binary_cell_meta {L : verified_arena.Arena level_ast.Univ} {s S : scope_backend.Storage}
    {ea eb i a b u : U32} {kind : scope_backend.PackedKind} {binder : Bool}
    {pa pb : scope_backend.PackedNode} {flags : U8} {raw ra rb : RawTerm}
    (cma : CellMetaOK L s ea pa ra) (cmb : CellMetaOK L s eb pb rb)
    (hra : pa.rng ≠ core.num.U16.MAX) (hrb : pb.rng ≠ core.num.U16.MAX) (hmask : MaskEnc S u raw)
    (hl : raw.looseBound = max ra.looseBound (rb.looseBound - if binder then 1 else 0))
    (hf : raw.freeBound = max ra.freeBound rb.freeBound)
    (hp : ra.LevelsOK (LevelClosedA (arenaCell L)) → rb.LevelsOK (LevelClosedA (arenaCell L)) →
      raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hflags : (inlineFree pa < scope_backend.FREE_SAT ∧ inlineFree pb < scope_backend.FREE_SAT ∧
        flags = UScalar.wrapping_shl_UScalar (core.cmp.impls.OrdU8.max (inlineFree pa) (inlineFree pb))
          scope_backend.FREE_SHIFT ||| ((pa.flags ||| pb.flags) &&& 1#u8)) ∨
      ((¬ inlineFree pa < scope_backend.FREE_SAT ∨ ¬ inlineFree pb < scope_backend.FREE_SAT) ∧
        flags = UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT |||
          ((pa.flags ||| pb.flags) &&& 1#u8) ∧
        ∃ free : U32, tailBound S i.val = some free ∧ free.val = max ra.freeBound rb.freeBound))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32) :
    CellMetaOK L S i ⟨a, b, u, kind, flags, core.cmp.impls.OrdU16.max pa.rng
      (core.num.U16.saturating_sub pb.rng (core.convert.num.FromU16Bool.from binder))⟩ raw := by
  have hpa : pa.rng.val < 65535 := by
    have : pa.rng.val ≠ 65535 := fun he => hra (UScalar.eq_of_val_eq (by rw [he, u16max_val]))
    have : pa.rng.val < 65536 := by scalar_tac
    omega
  have hpb : pb.rng.val < 65535 := by
    have : pb.rng.val ≠ 65535 := fun he => hrb (UScalar.eq_of_val_eq (by rw [he, u16max_val]))
    have : pb.rng.val < 65536 := by scalar_tac
    omega
  have hrng : (core.cmp.impls.OrdU16.max pa.rng (core.num.U16.saturating_sub pb.rng
      (core.convert.num.FromU16Bool.from binder))).val =
      max pa.rng.val (pb.rng.val - if binder then 1 else 0) := by
    rw [u16_max_val, u16_sat_sub_val]
    cases binder <;> rfl
  have hne : core.cmp.impls.OrdU16.max pa.rng (core.num.U16.saturating_sub pb.rng
      (core.convert.num.FromU16Bool.from binder)) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hrng]; omega)
  refine ⟨fun hlt => ?_, fun hns => ?_, fun _ => ?_, fun hm => absurd hm hne, fun _ => hmask, fun hz => ?_, hunary, hconst⟩
  · rcases hflags with ⟨hfa, hfb, rfl⟩ | ⟨-, rfl, -⟩
    · rw [lt_free_sat_iff] at hfa hfb
      obtain ⟨k1, -⟩ := flags_inline (f := pa.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
        (inlineFree pa) (inlineFree pb)) (by rw [u8_max_val]; omega)
      change (UScalar.wrapping_shr_UScalar _ scope_backend.FREE_SHIFT).val = _
      rw [k1, u8_max_val, cma.freeInline ((lt_free_sat_iff _).mpr hfa),
        cmb.freeInline ((lt_free_sat_iff _).mpr hfb), hf]
    · exact absurd hlt (flags_sat _).1
  · rcases hflags with ⟨hfa, hfb, rfl⟩ | ⟨hsat, rfl, free, htb, hfv⟩
    · rw [lt_free_sat_iff] at hfa hfb
      obtain ⟨k1, -⟩ := flags_inline (f := pa.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
        (inlineFree pa) (inlineFree pb)) (by rw [u8_max_val]; omega)
      refine absurd ?_ hns
      change UScalar.wrapping_shr_UScalar _ scope_backend.FREE_SHIFT < _
      rw [k1, lt_free_sat_iff, u8_max_val]
      omega
    · refine ⟨free, free_slow_of_tail htb, hfv.trans hf.symm, ?_⟩
      rcases hsat with h | h
      · obtain ⟨f, -, hfv', h127⟩ := cma.freeSat h; omega
      · obtain ⟨f, -, hfv', h127⟩ := cmb.freeSat h; omega
  · rw [hrng, cma.short hra, cmb.short hrb, hl]
  · rcases hflags with ⟨hfa, hfb, rfl⟩ | ⟨-, rfl, -⟩
    · rw [lt_free_sat_iff] at hfa hfb
      obtain ⟨-, k2⟩ := flags_inline (f := pa.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
        (inlineFree pa) (inlineFree pb)) (by rw [u8_max_val]; omega)
      obtain ⟨c1, c2⟩ := or_low_zero (k2 hz)
      exact hp (cma.poly c1) (cmb.poly c2)
    · obtain ⟨c1, c2⟩ := or_low_zero ((flags_sat _).2 hz)
      exact hp (cma.poly c1) (cmb.poly c2)

/-! ### Committing a fresh cell -/

/-- A fresh cell committed without recording a free bound keeps the tail. -/
theorem tailKept_plain {s S : scope_backend.Storage}
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hb : S.free_bounds = s.free_bounds) (ht : S.free_tail = s.free_tail)
    (htb : S.free_tail_base = s.free_tail_base) (hbl : S.base_len = s.base_len) : TailKept s S :=
  ⟨hb, fun e _ => by simp only [tailBound, ht, htb], fun hne => by
    rw [htb]; have := hbase (ht ▸ hne); omega, fun hne => .inl ⟨ht ▸ hne, htb⟩,
    fun hp hne => by rw [ht, htb]; exact Nat.le_succ_of_le (hp (ht ▸ hne)), hbl⟩

/-- A fresh cell committed with its saturated free bound recorded at its handle `index`. -/
theorem commit_record {s S s' : scope_backend.Storage} {index free : U32}
    (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hb : S.free_bounds = s.free_bounds) (ht : S.free_tail = s.free_tail)
    (htb : S.free_tail_base = s.free_tail_base) (hbl : S.base_len = s.base_len) (hidx : index.val = termLen s)
    (hmax : index.val < U32.max) (hnz : free ≠ 0#u32)
    (hrec : scope_backend.Storage.record_free_bound S index free = ok s') :
    TailKept s s' ∧ s'.packed = S.packed ∧ s'.wide_masks = S.wide_masks ∧
      tailBound s' index.val = some free := by
  obtain ⟨⟨t, b', heq⟩, hold, hnew, hle, hsh, hend⟩ := record_free_bound_spec hrec
    (fun hne => by rw [htb, hidx]; exact hbase (ht ▸ hne)) hnz hmax
  subst heq
  have hsh' := tailShape_of_record hidx ht htb hsh hend
  refine ⟨⟨hb, fun e he => ?_, fun _ => by simp only at hle ⊢; omega, hsh'.1, hsh'.2, hbl⟩, rfl, rfl, hnew⟩
  rw [hold e (by omega)]
  simp only [tailBound, ht, htb]

/-- A child's free bound as an inline write reads it: inline below `FREE_SAT`, otherwise through
`free_slow` on a store with the same tail. -/
theorem child_free {L : verified_arena.Arena level_ast.Univ} {s S : scope_backend.Storage} {e : U32}
    {p : scope_backend.PackedNode} {r : RawTerm} {fr : U32} (cm : CellMetaOK L s e p r)
    (hb : S.free_bounds = s.free_bounds) (ht : tailBound S e.val = tailBound s e.val)
    (h : (if inlineFree p < scope_backend.FREE_SAT then ok (core.convert.num.FromU32U8.from (inlineFree p))
      else scope_backend.Storage.free_slow S e) = ok fr) :
    fr.val = r.freeBound ∧ (¬ inlineFree p < scope_backend.FREE_SAT → 127 ≤ fr.val) := by
  split at h
  · rename_i hlt
    cases Result.ok_injective h
    rw [core.convert.num.FromU32U8.from_val_eq]
    exact ⟨cm.freeInline hlt, fun hn => absurd hlt hn⟩
  · rename_i hns
    obtain ⟨f, hf, hfv, h127⟩ := cm.freeSat hns
    rw [free_slow_mono hb ht hf] at h
    cases Result.ok_injective h
    exact ⟨hfv, fun _ => h127⟩

theorem u64_wrapping_shr1_val (x : U64) :
    (UScalar.wrapping_shr_IScalar x 1#i32).val = x.val >>> 1 := by
  change (UScalar.wrapping_shr_IScalar x 1#i32).bv.toNat = x.bv.toNat >>> 1
  rw [UScalar.wrapping_shr_IScalar_bv_eq]
  have h1 : (1#i32 : I32).bv.toNat % UScalarTy.U64.numBits = 1 := by decide
  rw [h1]
  exact BitVec.toNat_ushiftRight _ _

/-- The mask a binary inline write reads for a child with a short loose bound and a mask field
other than `U_ALL`: inline, or from its wide slot. -/
theorem child_mask {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage} {e : U32}
    {p : scope_backend.PackedNode} {r : RawTerm} {m : U64}
    (hwm : ArenaWF s.wide_masks) (cm : CellMetaOK L s e p r)
    (hr : p.rng ≠ core.num.U16.MAX) (hu : p.u ≠ scope_backend.U_ALL)
    (h : (if (p.u &&& 2147483648#u32) = 0#u32 then ok (core.convert.num.FromU64U32.from p.u)
      else scope_backend.Storage.wide_masks_uncached s
        (UScalar.cast .Usize (p.u &&& 2147483647#u32))) = ok m) :
    m ≠ scope_backend.ALL_VARIABLES ∧ MaskP m r.Occurs ∧
      ((p.u &&& 2147483648#u32) ≠ 0#u32 →
        arenaCell s.wide_masks (p.u &&& 2147483647#u32).val = some m ∧ 2 ^ 31 ≤ m.val) := by
  split at h
  · rename_i hz
    cases Result.ok_injective h
    rcases cm.mask hr with hu' | ⟨-, hm⟩ | ⟨hnz, -⟩
    · exact absurd hu' hu
    · exact ⟨from64_ne_all _, hm, fun hn => absurd hz hn⟩
    · exact absurd hz hnz
  · rename_i hz
    have hc := hwm.arenaCell_of_wide_masks_uncached h
    rw [cast_usize_val] at hc
    rcases cm.mask hr with hu' | ⟨hz', -⟩ | ⟨-, -, w, hw, hge31, hna, hm⟩
    · exact absurd hu' hu
    · exact absurd hz' hz
    · rw [hw] at hc
      cases hc
      exact ⟨hna, hm, fun _ => ⟨hw, hge31⟩⟩

/-- The combined mask of a binary write, `ma | (mb >> binder)`, is exact for the node. -/
theorem combined_mask {ma mb : U64} {binder : Bool} {Pa Pb P : Nat → Prop}
    (ha : MaskP ma Pa) (hb : MaskP mb Pb) (hnb : mb ≠ scope_backend.ALL_VARIABLES)
    (ho : ∀ k, P k ↔ Pa k ∨ Pb (k + if binder then 1 else 0)) :
    MaskP (ma ||| (if binder then UScalar.wrapping_shr_IScalar mb 1#i32 else mb)) P := by
  cases binder
  · exact (ha.or hb).congr (fun k => by rw [ho]; rfl)
  · exact (ha.or (hb.shr hnb (u64_wrapping_shr1_val mb))).congr (fun k => by rw [ho]; rfl)

theorem shl_one_31_val : (UScalar.wrapping_shl_IScalar 1#u64 31#i32).val = 2147483648 := by decide

theorem u16_lt_max_ne {x : U16} (h : x < core.num.U16.MAX) : x ≠ core.num.U16.MAX :=
  fun he => by rw [he] at h; exact absurd h (lt_irrefl _)

/-- The commit of a new wide mask inside `push_binary_inline`'s plan returns no planned cell. -/
theorem binWide_inl {s : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b : U32} {pa pb : scope_backend.PackedNode} {combined : U64} {x : U32}
    (h : binWide s kind binder a b pa pb combined = ok (.inl x)) : False := by
  unfold binWide at h
  unwind h <;> cases Result.ok_injective h

/-- The commit of a new wide mask inside `push_binary_inline`'s plan writes exact metadata. -/
theorem binWide_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {a b i : U32} {ra rb raw : RawTerm}
    {pa pb : scope_backend.PackedNode} {ma mb1 : U64}
    (hwf : TermStoreWF s) (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (cma : CellMetaOK L s a pa ra) (cmb : CellMetaOK L s b pb rb)
    (hl : raw.looseBound = max ra.looseBound (rb.looseBound - if binder then 1 else 0))
    (hf : raw.freeBound = max ra.freeBound rb.freeBound)
    (hp : ra.LevelsOK (LevelClosedA (arenaCell L)) → rb.LevelsOK (LevelClosedA (arenaCell L)) →
      raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32)
    (hra'' : pa.rng ≠ core.num.U16.MAX) (hrb'' : pb.rng ≠ core.num.U16.MAX)
    (hcomb : MaskP (ma ||| mb1) raw.Occurs) (hge31' : 2 ^ 31 ≤ (ma ||| mb1).val)
    (hnall : ¬ma ||| mb1 = scope_backend.ALL_VARIABLES)
    (hs6 : binWide s kind binder a b pa pb (ma ||| mb1) = ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold binWide at hs6
  simp only [lift, bind_ok, wide_bit_eq] at hs6
  simp only [inline_free_eq, flag_poly_eq, bind_ok] at hs6
  obtain ⟨len, hlen, hs7⟩ := bind_eq_ok hs6
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨o, hno, hs8⟩ := bind_eq_ok hs7
  cases o with
  | none => cases Result.ok_injective hs8
  | some index =>
  obtain ⟨hidx, -, hroom⟩ := next_index_some hno
  rw [hlenv] at hidx hroom
  simp only at hs8
  obtain ⟨wl, hwl, hs9⟩ := bind_eq_ok hs8
  have hwlv := arena_len_of_bounded hwf.wide_masks.bounded hwl
  obtain ⟨r, hr, hs10⟩ := bind_eq_ok hs9
  cases r with
  | Err _ => cases Result.ok_injective hs10
  | Ok widx =>
  obtain ⟨hwidx, -⟩ := try_from_ok hr
  simp only at hs10
  have hwb : (U32.wrapping_sub 2147483648#u32 1#u32).val = 2147483647 := by
    rw [U32.wrapping_sub_val_eq, UScalar.size_def]; rfl
  split at hs10
  · cases Result.ok_injective hs10
  · rename_i hwlt
    have hwlt' : widx.val < 2 ^ 31 - 1 := by
      have : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ widx.val := hwlt
      omega
    obtain ⟨a1, ha1, hs11⟩ := bind_eq_ok hs10
    have hwbd := hwf.wideMasksBound
    obtain ⟨-, hwc, -⟩ := SideStep.push hwf.wide_masks (by omega) ha1
    have hwcell : arenaCell a1 widx.val = some (ma ||| mb1) := by
      rw [hwidx, hwlv]; exact hwc
    obtain ⟨hw0, hl0, hna0⟩ := wide_ref_spec hwlt'
    have hmaskW : ∀ S : scope_backend.Storage, S.wide_masks = a1 →
        MaskEnc S (2147483648#u32 ||| widx) raw := fun S hS =>
      .inr (.inr ⟨hw0, hna0, _, by rw [hl0, hS]; exact hwcell, hge31', hnall, hcomb⟩)
    obtain ⟨s4, hs4', hs12⟩ := bind_eq_ok hs11
    cases s4 with
    | inr q4 =>
      split at hs4'
      · rename_i hfa
        split at hs4'
        · rename_i hfb
          obtain ⟨a2, ha2, hs4''⟩ := bind_eq_ok hs4'
          cases Result.ok_injective hs4''
          cases Result.ok_injective hs12
          obtain ⟨-, -, -, hc2, -⟩ := arena_push_wf hwf.packed (by omega) ha2
          refine ⟨tailKept_plain hbase rfl rfl rfl rfl, fun p hpc => ?_⟩
          change arenaCell a2 _ = some p at hpc
          rw [hidx, hc2] at hpc
          cases hpc
          exact binary_cell_meta cma cmb hra'' hrb'' (hmaskW _ rfl) hl hf hp
            (.inl ⟨hfa, hfb, rfl⟩) hunary hconst
        · cases Result.ok_injective hs4'
      · cases Result.ok_injective hs4'
    | inl _ =>
      have hsat : ¬ inlineFree pa < scope_backend.FREE_SAT ∨
          ¬ inlineFree pb < scope_backend.FREE_SAT := by
        by_contra hc
        rcases not_or.mp hc with ⟨hc1, hc2⟩
        simp only [not_not.mp hc1, not_not.mp hc2, ↓reduceIte] at hs4'
        obtain ⟨_, _, hs4''⟩ := bind_eq_ok hs4'
        cases Result.ok_injective hs4''
      simp only at hs12
      obtain ⟨fra, hfra, hs13⟩ := bind_eq_ok hs12
      obtain ⟨hfav, hfas⟩ := child_free (S := { s with wide_masks := a1 }) cma rfl rfl hfra
      have hcommit : ∀ (frb : U32), frb.val = rb.freeBound →
          (¬ inlineFree pb < scope_backend.FREE_SAT → 127 ≤ frb.val) →
          ∀ (a2 : verified_arena.Arena scope_backend.PackedNode) (self1 : scope_backend.Storage),
          verified_arena.Arena.push s.packed ⟨a, b, 2147483648#u32 ||| widx, kind,
            UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT |||
              ((pa.flags ||| pb.flags) &&& 1#u8), core.cmp.impls.OrdU16.max pa.rng
            (core.num.U16.saturating_sub pb.rng (core.convert.num.FromU16Bool.from binder))⟩ = ok a2 →
          scope_backend.Storage.record_free_bound { s with packed := a2, wide_masks := a1 } index
            (core.cmp.impls.OrdU32.max fra frb) = ok self1 →
          TailKept s self1 ∧ ∀ p, arenaCell self1.packed index.val = some p →
            CellMetaOK L self1 index p raw := by
        intro frb hfrb hfbs a2 self1 ha2 hrec
        have hmax := u32_max_val fra frb
        have h127 : 127 ≤ (core.cmp.impls.OrdU32.max fra frb).val := by
          rw [hmax]
          rcases hsat with hs | hs
          · have := hfas hs; omega
          · have := hfbs hs; omega
        have hnz : core.cmp.impls.OrdU32.max fra frb ≠ 0#u32 := fun hz => by
          rw [hz] at h127; simp at h127
        obtain ⟨hk, hp1, hw1, htb⟩ := commit_record
          (S := { s with packed := a2, wide_masks := a1 }) hbase rfl rfl rfl rfl
          (by rw [hidx]; rfl) (by rw [hidx]; omega) hnz hrec
        obtain ⟨-, -, -, hc2, -⟩ := arena_push_wf hwf.packed (by omega) ha2
        refine ⟨hk, fun p hpc => ?_⟩
        rw [hp1] at hpc
        change arenaCell a2 _ = some p at hpc
        rw [hidx, hc2] at hpc
        cases hpc
        exact binary_cell_meta cma cmb hra'' hrb'' (hmaskW _ hw1) hl hf hp
          (.inr ⟨hsat, rfl, _, htb, by rw [hmax, hfav, hfrb]⟩) hunary hconst
      split at hs13
      · rename_i hfb
        obtain ⟨a2, ha2, hs14⟩ := bind_eq_ok hs13
        obtain ⟨self1, hrec, hs15⟩ := bind_eq_ok hs14
        cases Result.ok_injective hs15
        exact hcommit _ (by rw [core.convert.num.FromU32U8.from_val_eq]; exact cmb.freeInline hfb)
          (fun hn => absurd hfb hn) a2 _ ha2 hrec
      · rename_i hfb
        obtain ⟨frb, hfrb, hs14⟩ := bind_eq_ok hs13
        obtain ⟨hfbv, hfbs⟩ := child_free (S := { s with wide_masks := a1 }) cmb rfl rfl
          (show (if inlineFree pb < scope_backend.FREE_SAT then
              ok (core.convert.num.FromU32U8.from (inlineFree pb)) else
              scope_backend.Storage.free_slow { s with wide_masks := a1 } b) = ok frb by
            simp only [hfb, ↓reduceIte]; exact hfrb)
        obtain ⟨a2, ha2, hs15⟩ := bind_eq_ok hs14
        obtain ⟨self1, hrec, hs16⟩ := bind_eq_ok hs15
        cases Result.ok_injective hs16
        exact hcommit frb hfbv hfbs a2 _ ha2 hrec

/-- A narrow mask combined from wide children in `push_binary_inline`'s plan encodes the term's loose
indices. -/
theorem binMask_meta_inl {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {a b : U32} {ra rb raw : RawTerm}
    {pa pb : scope_backend.PackedNode} {u1 : U32}
    (hwm : ArenaWF s.wide_masks)
    (cma : CellMetaOK L s a pa ra) (cmb : CellMetaOK L s b pb rb)
    (ho : ∀ k, raw.Occurs k ↔ ra.Occurs k ∨ rb.Occurs (k + if binder then 1 else 0))
    (hra' : pa.rng < core.num.U16.MAX) (hrb' : pb.rng < core.num.U16.MAX)
    (hpau : ¬pa.u = scope_backend.U_ALL) (hpbu : ¬pb.u = scope_backend.U_ALL)
    (hs1 : binMask s kind binder a b pa pb = ok (.inl u1)) : MaskEnc s u1 raw := by
  unfold binMask at hs1
  simp only [lift, bind_ok, wide_bit_eq] at hs1
  obtain ⟨ma, hma, hs2⟩ := bind_eq_ok hs1
  obtain ⟨mb, hmb, hs3⟩ := bind_eq_ok hs2
  obtain ⟨hna, hpa', hwa⟩ := child_mask hwm cma (u16_lt_max_ne hra') hpau hma
  obtain ⟨hnb, hpb', hwb⟩ := child_mask hwm cmb (u16_lt_max_ne hrb') hpbu hmb
  obtain ⟨mb1, hmb1, hs4⟩ := bind_eq_ok hs3
  have hmb1' : mb1 = if binder then UScalar.wrapping_shr_IScalar mb 1#i32 else mb := by
    cases binder <;> simpa using hmb1.symm
  have hcomb := combined_mask (binder := binder) hpa' hpb' hnb ho
  rw [← hmb1'] at hcomb
  split at hs4
  · rename_i hlt
    cases Result.ok_injective hs4
    have hlt' : (ma ||| mb1).val < 2 ^ 31 := by
      have := (UScalar.lt_equiv _ _).mp hlt
      rw [shl_one_31_val] at this; simpa using this
    obtain ⟨hround, hz⟩ := mask_inline hlt'
    exact .inr (.inl ⟨hz, by rw [hround]; exact hcomb⟩)
  · split at hs4
    · cases Result.ok_injective hs4; exact .inl rfl
    · rename_i hnall
      obtain ⟨s2, hs2', hs5⟩ := bind_eq_ok hs4
      cases s2 with
      | inr w =>
        cases Result.ok_injective hs5
        split at hs2'
        · rename_i heqa
          split at hs2'
          · rename_i hwbit
            cases Result.ok_injective hs2'
            have hwbit' : (pa.u &&& 2147483648#u32) ≠ 0#u32 := by simpa using hwbit
            exact .inr (.inr ⟨hwbit', hpau, ma, (hwa hwbit').1, (hwa hwbit').2, hna, by rw [← heqa]; exact hcomb⟩)
          · cases Result.ok_injective hs2'
        · cases Result.ok_injective hs2'
      | inl _ =>
        simp only at hs5
        obtain ⟨s3, hs3', hs6⟩ := bind_eq_ok hs5
        cases s3 with
        | inr w =>
          cases Result.ok_injective hs6
          split at hs3'
          · rename_i heqb
            split at hs3'
            · rename_i hwbit
              cases Result.ok_injective hs3'
              have hwbit' : (pb.u &&& 2147483648#u32) ≠ 0#u32 := by simpa using hwbit
              exact .inr (.inr ⟨hwbit', hpbu, mb, (hwb hwbit').1, (hwb hwbit').2, hnb, by rw [← heqb]; exact hcomb⟩)
            · cases Result.ok_injective hs3'
          · cases Result.ok_injective hs3'
        | inl _ =>
          simp only at hs6
          exact (binWide_inl hs6).elim

/-- A cell committed while combining the mask from wide children in `push_binary_inline`'s plan writes
exact metadata. -/
theorem binMask_meta_inr {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {a b i : U32} {ra rb raw : RawTerm}
    {pa pb : scope_backend.PackedNode}
    (hwf : TermStoreWF s) (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (cma : CellMetaOK L s a pa ra) (cmb : CellMetaOK L s b pb rb)
    (hl : raw.looseBound = max ra.looseBound (rb.looseBound - if binder then 1 else 0))
    (ho : ∀ k, raw.Occurs k ↔ ra.Occurs k ∨ rb.Occurs (k + if binder then 1 else 0))
    (hf : raw.freeBound = max ra.freeBound rb.freeBound)
    (hp : ra.LevelsOK (LevelClosedA (arenaCell L)) → rb.LevelsOK (LevelClosedA (arenaCell L)) →
      raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32)
    (hra'' : pa.rng ≠ core.num.U16.MAX) (hrb'' : pb.rng ≠ core.num.U16.MAX)
    (hpau : ¬pa.u = scope_backend.U_ALL) (hpbu : ¬pb.u = scope_backend.U_ALL)
    (hs1 : binMask s kind binder a b pa pb = ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  unfold binMask at hs1
  simp only [lift, bind_ok, wide_bit_eq] at hs1
  obtain ⟨ma, hma, hs2⟩ := bind_eq_ok hs1
  obtain ⟨mb, hmb, hs3⟩ := bind_eq_ok hs2
  obtain ⟨hna, hpa', -⟩ := child_mask hwf.wide_masks cma hra'' hpau hma
  obtain ⟨hnb, hpb', -⟩ := child_mask hwf.wide_masks cmb hrb'' hpbu hmb
  obtain ⟨mb1, hmb1, hs4⟩ := bind_eq_ok hs3
  have hmb1' : mb1 = if binder then UScalar.wrapping_shr_IScalar mb 1#i32 else mb := by
    cases binder <;> simpa using hmb1.symm
  have hcomb := combined_mask (binder := binder) hpa' hpb' hnb ho
  rw [← hmb1'] at hcomb
  split at hs4
  · cases Result.ok_injective hs4
  · rename_i hge31
    have hge31' : 2 ^ 31 ≤ (ma ||| mb1).val := by
      have hnl : ¬ (ma ||| mb1).val < (core.convert.num.FromU64U32.from 2147483648#u32).val := hge31
      rw [core.convert.num.FromU64U32.from_val_eq] at hnl
      have hv : (2147483648#u32 : U32).val = 2 ^ 31 := by decide
      omega
    split at hs4
    · cases Result.ok_injective hs4
    · rename_i hnall
      obtain ⟨s2, hs2', hs5⟩ := bind_eq_ok hs4
      cases s2 with
      | inr w => cases Result.ok_injective hs5
      | inl _ =>
      simp only at hs5
      obtain ⟨s3, hs3', hs6⟩ := bind_eq_ok hs5
      cases s3 with
      | inr w => cases Result.ok_injective hs6
      | inl _ =>
      simp only at hs6
      exact binWide_meta hwf hbase cma cmb hl hf hp hunary hconst hra'' hrb'' hcomb hge31' hnall hs6


/-- A narrow cell planned by `push_binary_inline` reuses its children's cells and encodes the mask. -/
theorem binPlan_meta_inl {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {a b : U32} {ra rb raw : RawTerm}
    {pa pb : scope_backend.PackedNode} {pn pn1 : scope_backend.PackedNode} {u : U32}
    (hwm : ArenaWF s.wide_masks)
    (cma : CellMetaOK L s a pa ra) (cmb : CellMetaOK L s b pb rb)
    (ho : ∀ k, raw.Occurs k ↔ ra.Occurs k ∨ rb.Occurs (k + if binder then 1 else 0))
    (hst : binPlan s kind binder a b pa pb ((pa.u ||| pb.u) &&& 2147483648#u32) = ok (.inl (pn, pn1, u))) :
    pn = pa ∧ pn1 = pb ∧ pa.rng ≠ core.num.U16.MAX ∧ pb.rng ≠ core.num.U16.MAX ∧ MaskEnc s u raw := by
  unfold binPlan at hst
  simp only [lift, bind_ok] at hst
  by_cases hz : ((pa.u ||| pb.u) &&& 2147483648#u32) = 0#u32
  · rw [ite_eq_left hz] at hst
    obtain ⟨hza, hzb⟩ := wide_zero_of_or hz
    obtain ⟨hra', hma⟩ := cma.inline_mask hza
    obtain ⟨hrb', hmb⟩ := cmb.inline_mask hzb
    cases binder
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hst
      cases Result.ok_injective hst
      obtain ⟨h0, h1⟩ := inline_or hza hzb hma hmb
      exact ⟨rfl, rfl, hra', hrb', .inr (.inl ⟨h0, h1.congr (fun k => by rw [ho]; simp)⟩)⟩
    · simp only [↓reduceIte, bind_ok] at hst
      cases Result.ok_injective hst
      obtain ⟨hs0, hs1⟩ := inline_shr hzb hmb
      obtain ⟨h0, h1⟩ := inline_or hza hs0 hma hs1
      exact ⟨rfl, rfl, hra', hrb', .inr (.inl ⟨h0, h1.congr (fun k => by rw [ho]; simp)⟩)⟩
  · rw [ite_eq_right hz] at hst
    by_cases hra' : pa.rng < core.num.U16.MAX
    · rw [ite_eq_left hra'] at hst
      by_cases hrb' : pb.rng < core.num.U16.MAX
      · rw [ite_eq_left hrb'] at hst
        obtain ⟨s1, hs1, hst'⟩ := bind_eq_ok hst
        cases s1 with
        | inr q => cases Result.ok_injective hst'
        | inl u1 =>
          cases Result.ok_injective hst'
          refine ⟨rfl, rfl, u16_lt_max_ne hra', u16_lt_max_ne hrb', ?_⟩
          split at hs1
          · cases Result.ok_injective hs1; exact .inl rfl
          · rename_i hpau
            split at hs1
            · cases Result.ok_injective hs1; exact .inl rfl
            · rename_i hpbu
              exact binMask_meta_inl hwm cma cmb ho hra' hrb' hpau hpbu hs1
      · rw [ite_eq_right hrb'] at hst
        cases Result.ok_injective hst
    · rw [ite_eq_right hra'] at hst
      cases Result.ok_injective hst

/-- A cell `push_binary_inline`'s plan commits itself writes exact metadata. -/
theorem binPlan_meta_inr {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {a b i : U32} {ra rb raw : RawTerm}
    {pa pb : scope_backend.PackedNode}
    (hwf : TermStoreWF s) (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (cma : CellMetaOK L s a pa ra) (cmb : CellMetaOK L s b pb rb)
    (hl : raw.looseBound = max ra.looseBound (rb.looseBound - if binder then 1 else 0))
    (ho : ∀ k, raw.Occurs k ↔ ra.Occurs k ∨ rb.Occurs (k + if binder then 1 else 0))
    (hf : raw.freeBound = max ra.freeBound rb.freeBound)
    (hp : ra.LevelsOK (LevelClosedA (arenaCell L)) → rb.LevelsOK (LevelClosedA (arenaCell L)) →
      raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32)
    (hst : binPlan s kind binder a b pa pb ((pa.u ||| pb.u) &&& 2147483648#u32) =
      ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold binPlan at hst
  simp only [lift, bind_ok] at hst
  by_cases hz : ((pa.u ||| pb.u) &&& 2147483648#u32) = 0#u32
  · rw [ite_eq_left hz] at hst
    cases binder <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hst <;>
      cases Result.ok_injective hst
  · rw [ite_eq_right hz] at hst
    by_cases hra' : pa.rng < core.num.U16.MAX
    · rw [ite_eq_left hra'] at hst
      by_cases hrb' : pb.rng < core.num.U16.MAX
      · rw [ite_eq_left hrb'] at hst
        obtain ⟨s1, hs1, hst'⟩ := bind_eq_ok hst
        cases s1 with
        | inl u1 => cases Result.ok_injective hst'
        | inr q' =>
        cases Result.ok_injective hst'
        have hra'' := u16_lt_max_ne hra'
        have hrb'' := u16_lt_max_ne hrb'
        split at hs1
        · cases Result.ok_injective hs1
        · rename_i hpau
          split at hs1
          · cases Result.ok_injective hs1
          · rename_i hpbu
            exact binMask_meta_inr hwf hbase cma cmb hl ho hf hp hunary hconst hra'' hrb'' hpau hpbu hs1
      · rw [ite_eq_right hrb'] at hst
        cases Result.ok_injective hst
    · rw [ite_eq_right hra'] at hst
      cases Result.ok_injective hst

/-- The commit after `push_binary_inline`'s plan writes exact metadata. -/
theorem binCommit_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {kind : scope_backend.PackedKind} {binder : Bool} {a b i : U32} {ra rb raw : RawTerm}
    {pa pb : scope_backend.PackedNode} {u : U32}
    (hwf : TermStoreWF s) (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (cma : CellMetaOK L s a pa ra) (cmb : CellMetaOK L s b pb rb)
    (hl : raw.looseBound = max ra.looseBound (rb.looseBound - if binder then 1 else 0))
    (hf : raw.freeBound = max ra.freeBound rb.freeBound)
    (hp : ra.LevelsOK (LevelClosedA (arenaCell L)) → rb.LevelsOK (LevelClosedA (arenaCell L)) →
      raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32)
    (hra' : pa.rng ≠ core.num.U16.MAX) (hrb' : pb.rng ≠ core.num.U16.MAX) (hmask : MaskEnc s u raw)
    (h3 : binCommit s kind binder a b (pa, pb, u) = ok (some (some i), s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold binCommit at h3
  simp only [lift, bind_ok] at h3
  simp only [inline_free_eq, flag_poly_eq, bind_ok] at h3
  obtain ⟨len, hlen, h4⟩ := bind_eq_ok h3
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨o, hno, h5⟩ := bind_eq_ok h4
  cases o with
  | none => cases Result.ok_injective h5
  | some index =>
  obtain ⟨hidx, -, hroom⟩ := next_index_some hno
  rw [hlenv] at hidx hroom
  simp only at h5
  obtain ⟨s1, hs1, h6⟩ := bind_eq_ok h5
  cases s1 with
  | inr q =>
    -- both free bounds inline
    split at hs1
    · rename_i hfa
      split at hs1
      · rename_i hfb
        obtain ⟨a1, ha1, hs1'⟩ := bind_eq_ok hs1
        cases Result.ok_injective hs1'
        have hpair := Prod.mk.inj (Result.ok_injective h6)
        have hii : index = i := Option.some.inj (Option.some.inj hpair.1)
        subst i
        have hs' := hpair.2
        subst hs'
        obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
        refine ⟨tailKept_plain hbase rfl rfl rfl rfl, fun p hpc => ?_⟩
        change arenaCell a1 _ = some p at hpc
        rw [hidx, hc1] at hpc
        cases hpc
        exact binary_cell_meta cma cmb hra' hrb' hmask hl hf hp (.inl ⟨hfa, hfb, rfl⟩) hunary hconst
      · cases Result.ok_injective hs1
    · cases Result.ok_injective hs1
  | inl poly1 =>
    have hpoly1 : poly1 = (pa.flags ||| pb.flags) &&& 1#u8 := by
      split at hs1
      · split at hs1
        · obtain ⟨_, _, hs1'⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1'
        · cases Result.ok_injective hs1; rfl
      · cases Result.ok_injective hs1; rfl
    have hsat : ¬ inlineFree pa < scope_backend.FREE_SAT ∨ ¬ inlineFree pb < scope_backend.FREE_SAT := by
      by_contra hc
      rcases not_or.mp hc with ⟨hc1, hc2⟩
      simp only [not_not.mp hc1, not_not.mp hc2, ↓reduceIte] at hs1
      obtain ⟨_, _, hs1'⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1'
    subst hpoly1
    simp only at h6
    obtain ⟨fra, hfra, h7⟩ := bind_eq_ok h6
    obtain ⟨hfav, hfas⟩ := child_free cma rfl rfl hfra
    have hcommit : ∀ (frb : U32), frb.val = rb.freeBound →
        (¬ inlineFree pb < scope_backend.FREE_SAT → 127 ≤ frb.val) →
        ∀ (a1 : verified_arena.Arena scope_backend.PackedNode) (self1 : scope_backend.Storage),
        index = i →
        verified_arena.Arena.push s.packed ⟨a, b, u, kind, UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT
          scope_backend.FREE_SHIFT ||| ((pa.flags ||| pb.flags) &&& 1#u8), core.cmp.impls.OrdU16.max pa.rng
          (core.num.U16.saturating_sub pb.rng (core.convert.num.FromU16Bool.from binder))⟩ = ok a1 →
        scope_backend.Storage.record_free_bound { s with packed := a1 } index
          (core.cmp.impls.OrdU32.max fra frb) = ok self1 → self1 = s' →
        TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
      intro frb hfrb hfbs a1 self1 hii ha1 hrec hs'
      subst s' i
      have hmax := u32_max_val fra frb
      have h127 : 127 ≤ (core.cmp.impls.OrdU32.max fra frb).val := by
        rw [hmax]
        rcases hsat with hs | hs
        · have := hfas hs; omega
        · have := hfbs hs; omega
      have hnz : core.cmp.impls.OrdU32.max fra frb ≠ 0#u32 := fun hz => by rw [hz] at h127; simp at h127
      obtain ⟨hk, hp1, hw1, htb⟩ := commit_record (S := { s with packed := a1 }) hbase rfl rfl rfl rfl
        (by rw [hidx]; rfl) (by rw [hidx]; omega) hnz hrec
      obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
      refine ⟨hk, fun p hpc => ?_⟩
      rw [hp1] at hpc
      change arenaCell a1 _ = some p at hpc
      rw [hidx, hc1] at hpc
      cases hpc
      exact binary_cell_meta cma cmb hra' hrb' (hmask.mono (by rw [hw1]; exact ArenaExtends.refl _)) hl hf hp
        (.inr ⟨hsat, rfl, _, htb, by rw [hmax, hfav, hfrb]⟩) hunary hconst
    split at h7
    · rename_i hfb
      obtain ⟨a1, ha1, h8⟩ := bind_eq_ok h7
      obtain ⟨self1, hrec, h9⟩ := bind_eq_ok h8
      have hpair := Prod.mk.inj (Result.ok_injective h9)
      exact hcommit _ (by rw [core.convert.num.FromU32U8.from_val_eq]; exact cmb.freeInline hfb)
        (fun hn => absurd hfb hn) a1 self1 (Option.some.inj (Option.some.inj hpair.1)) ha1 hrec hpair.2
    · rename_i hfb
      obtain ⟨frb, hfrb, h8⟩ := bind_eq_ok h7
      obtain ⟨hfbv, hfbs⟩ := child_free cmb rfl rfl
        (show (if inlineFree pb < scope_backend.FREE_SAT then
            ok (core.convert.num.FromU32U8.from (inlineFree pb)) else
            scope_backend.Storage.free_slow s b) = ok frb by simp only [hfb, ↓reduceIte]; exact hfrb)
      obtain ⟨a1, ha1, h9⟩ := bind_eq_ok h8
      obtain ⟨self1, hrec, h10⟩ := bind_eq_ok h9
      have hpair := Prod.mk.inj (Result.ok_injective h10)
      exact hcommit frb hfbv hfbs a1 self1 (Option.some.inj (Option.some.inj hpair.1)) ha1 hrec hpair.2

/-- `Storage::push_binary_inline` (`scope_backend.rs`): an `App`/`Lam`/`Pi` cell written inline
encodes exact metadata for its term. -/
theorem push_binary_inline_meta {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {kind : scope_backend.PackedKind} {binder : Bool}
    {a b i : U32} {ra rb raw : RawTerm} (hok : TermStoreOK L s)
    (hra : RawTermDenotes (termCell s) a ra) (hrb : RawTermDenotes (termCell s) b rb)
    (hl : raw.looseBound = max ra.looseBound (rb.looseBound - if binder then 1 else 0))
    (ho : ∀ k, raw.Occurs k ↔ ra.Occurs k ∨ rb.Occurs (k + if binder then 1 else 0))
    (hf : raw.freeBound = max ra.freeBound rb.freeBound)
    (hp : ra.LevelsOK (LevelClosedA (arenaCell L)) → rb.LevelsOK (LevelClosedA (arenaCell L)) →
      raw.LevelsOK (LevelClosedA (arenaCell L)))
    (hunary : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str) → b = 0#u32)
    (hconst : ∀ n, raw = .const n [] → b = 0#u32)
    (h : scope_backend.Storage.push_binary_inline s kind binder a b = ok (some (some i), s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hwf := hok.store
  have hbase := hok.tailBase
  rw [push_binary_inline_split] at h
  simp only [lift, bind_ok] at h
  obtain ⟨pa, hpa, h1⟩ := bind_eq_ok h
  obtain ⟨pb, hpb, h2⟩ := bind_eq_ok h1
  clear h h1
  have hca := hwf.packed.arenaCell_of_packed_uncached hpa
  have hcb := hwf.packed.arenaCell_of_packed_uncached hpb
  rw [cast_usize_val] at hca hcb
  have cma := hok.cells a pa ra hca hra
  have cmb := hok.cells b pb rb hcb hrb
  simp only [wide_bit_eq, bind_ok] at h2
  obtain ⟨st, hst, h3⟩ := bind_eq_ok h2
  rcases st with ⟨pn, pn1, u⟩ | q
  · obtain ⟨rfl, rfl, hra', hrb', hmask⟩ := binPlan_meta_inl hwf.wide_masks cma cmb ho hst
    exact binCommit_meta hwf hbase cma cmb hl hf hp hunary hconst hra' hrb' hmask h3
  · cases Result.ok_injective h3
    exact binPlan_meta_inr hwf hbase cma cmb hl ho hf hp hunary hconst hst

theorem inlineFree_le (p : scope_backend.PackedNode) : (inlineFree p).val ≤ 127 := by
  unfold inlineFree
  rw [free_shift_val]
  change (UScalar.wrapping_shr_UScalar p.flags 1#u8).bv.toNat ≤ 127
  rw [UScalar.wrapping_shr_UScalar_bv_eq]
  have h1 : (1#u8 : U8).bv.toNat % UScalarTy.U8.numBits = 1 := by decide
  rw [h1]
  change (p.flags.bv >>> 1).toNat ≤ 127
  rw [BitVec.toNat_ushiftRight]
  have : p.flags.bv.toNat < 256 := p.flags.bv.isLt
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- The `Let` cell written from children `pt`, `pv`, `pb` with short loose bounds. -/
theorem let_cell_meta {L : verified_arena.Arena level_ast.Univ} {s S : scope_backend.Storage}
    {et ev eb i a b u : U32} {pt pv pb : scope_backend.PackedNode} {flags : U8} {rt rv rb : RawTerm}
    (cmt : CellMetaOK L s et pt rt) (cmv : CellMetaOK L s ev pv rv) (cmb : CellMetaOK L s eb pb rb)
    (hrt : pt.rng ≠ core.num.U16.MAX) (hrv : pv.rng ≠ core.num.U16.MAX) (hrb : pb.rng ≠ core.num.U16.MAX)
    (hmask : MaskEnc S u (.letE rt rv rb))
    (hflags : (inlineFree pt < scope_backend.FREE_SAT ∧ inlineFree pv < scope_backend.FREE_SAT ∧
        inlineFree pb < scope_backend.FREE_SAT ∧
        flags = UScalar.wrapping_shl_UScalar (core.cmp.impls.OrdU8.max (core.cmp.impls.OrdU8.max
          (inlineFree pt) (inlineFree pv)) (inlineFree pb)) scope_backend.FREE_SHIFT |||
          ((pt.flags ||| pv.flags ||| pb.flags) &&& 1#u8)) ∨
      ((¬ inlineFree pt < scope_backend.FREE_SAT ∨ ¬ inlineFree pv < scope_backend.FREE_SAT ∨
          ¬ inlineFree pb < scope_backend.FREE_SAT) ∧
        flags = UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT |||
          ((pt.flags ||| pv.flags ||| pb.flags) &&& 1#u8) ∧
        ∃ free : U32, tailBound S i.val = some free ∧
          free.val = max (max rt.freeBound rv.freeBound) rb.freeBound)) :
    CellMetaOK L S i ⟨a, b, u, .Let, flags, core.cmp.impls.OrdU16.max
      (core.cmp.impls.OrdU16.max pt.rng pv.rng) (core.num.U16.saturating_sub pb.rng 1#u16)⟩
      (.letE rt rv rb) := by
  have hlt : ∀ x : U16, x ≠ core.num.U16.MAX → x.val < 65535 := fun x hx => by
    have : x.val ≠ 65535 := fun he => hx (UScalar.eq_of_val_eq (by rw [he, u16max_val]))
    have : x.val < 65536 := by scalar_tac
    omega
  have ht := hlt _ hrt
  have hv := hlt _ hrv
  have hb := hlt _ hrb
  have hrng : (core.cmp.impls.OrdU16.max (core.cmp.impls.OrdU16.max pt.rng pv.rng)
      (core.num.U16.saturating_sub pb.rng 1#u16)).val = max (max pt.rng.val pv.rng.val) (pb.rng.val - 1) := by
    rw [u16_max_val, u16_max_val, u16_sat_sub_val]; rfl
  have hne : core.cmp.impls.OrdU16.max (core.cmp.impls.OrdU16.max pt.rng pv.rng)
      (core.num.U16.saturating_sub pb.rng 1#u16) ≠ core.num.U16.MAX :=
    u16_ne_max_of_lt (by rw [hrng]; omega)
  have hfb : (RawTerm.letE rt rv rb).freeBound = max (max rt.freeBound rv.freeBound) rb.freeBound := by
    simp only [RawTerm.freeBound]; omega
  have hlb : (RawTerm.letE rt rv rb).looseBound = max rt.looseBound (max rv.looseBound (rb.looseBound - 1)) := rfl
  refine ⟨fun hlt' => ?_, fun hns => ?_, fun _ => ?_, fun hm => absurd hm hne, fun _ => hmask, fun hz => ?_,
    (fun hk => by rcases hk with hk | hk | hk | hk | hk <;> cases hk), fun _ h => nomatch h⟩
  · rcases hflags with ⟨hft, hfv, hfb', rfl⟩ | ⟨-, rfl, -⟩
    · rw [lt_free_sat_iff] at hft hfv hfb'
      obtain ⟨k1, -⟩ := flags_inline (f := pt.flags ||| pv.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
        (core.cmp.impls.OrdU8.max (inlineFree pt) (inlineFree pv)) (inlineFree pb))
        (by rw [u8_max_val, u8_max_val]; omega)
      change (UScalar.wrapping_shr_UScalar _ scope_backend.FREE_SHIFT).val = _
      rw [k1, u8_max_val, u8_max_val, cmt.freeInline ((lt_free_sat_iff _).mpr hft),
        cmv.freeInline ((lt_free_sat_iff _).mpr hfv), cmb.freeInline ((lt_free_sat_iff _).mpr hfb'), hfb]
    · exact absurd hlt' (flags_sat _).1
  · rcases hflags with ⟨hft, hfv, hfb', rfl⟩ | ⟨hsat, rfl, free, htb, hfv⟩
    · rw [lt_free_sat_iff] at hft hfv hfb'
      obtain ⟨k1, -⟩ := flags_inline (f := pt.flags ||| pv.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
        (core.cmp.impls.OrdU8.max (inlineFree pt) (inlineFree pv)) (inlineFree pb))
        (by rw [u8_max_val, u8_max_val]; omega)
      refine absurd ?_ hns
      change UScalar.wrapping_shr_UScalar _ scope_backend.FREE_SHIFT < _
      rw [k1, lt_free_sat_iff, u8_max_val, u8_max_val]
      omega
    · refine ⟨free, free_slow_of_tail htb, hfv.trans hfb.symm, ?_⟩
      rcases hsat with h | h | h
      · obtain ⟨f, -, hfv', h127⟩ := cmt.freeSat h; omega
      · obtain ⟨f, -, hfv', h127⟩ := cmv.freeSat h; omega
      · obtain ⟨f, -, hfv', h127⟩ := cmb.freeSat h; omega
  · rw [hrng, cmt.short hrt, cmv.short hrv, cmb.short hrb, hlb]; omega
  · have hz' : ((pt.flags ||| pv.flags ||| pb.flags) &&& 1#u8) = 0#u8 := by
      rcases hflags with ⟨hft, hfv, hfb', rfl⟩ | ⟨-, rfl, -⟩
      · rw [lt_free_sat_iff] at hft hfv hfb'
        exact (flags_inline (f := pt.flags ||| pv.flags ||| pb.flags) (x := core.cmp.impls.OrdU8.max
          (core.cmp.impls.OrdU8.max (inlineFree pt) (inlineFree pv)) (inlineFree pb))
          (by rw [u8_max_val, u8_max_val]; omega)).2 hz
      · exact (flags_sat _).2 hz
    obtain ⟨c12, c3⟩ := or_low_zero hz'
    obtain ⟨c1, c2⟩ := or_low_zero c12
    exact ⟨cmt.poly c1, cmv.poly c2, cmb.poly c3⟩

/-- A `Proj` cell copies its structure's metadata fields. -/
theorem proj_cell_meta {L : verified_arena.Arena level_ast.Univ} {s S : scope_backend.Storage}
    {es i a b : U32} {n k : U32} {ps : scope_backend.PackedNode} {rs : RawTerm}
    (cms : CellMetaOK L s es ps rs) (hr : ps.rng ≠ core.num.U16.MAX)
    (hu : (ps.u &&& 2147483648#u32) = 0#u32 ∨ ps.u = scope_backend.U_ALL)
    (hsat : ¬ inlineFree ps < scope_backend.FREE_SAT → ∃ f : U32, tailBound S i.val = some f ∧
      f.val = rs.freeBound ∧ 127 ≤ f.val) :
    CellMetaOK L S i { ps with a := a, b := b, kind := .Proj } (.proj n k rs) := by
  refine ⟨fun hlt => cms.freeInline hlt, fun hns => ?_, fun _ => cms.short hr, fun hm => absurd hm hr,
    fun _ => ?_, fun hz => cms.poly hz, (fun hk => by rcases hk with hk | hk | hk | hk | hk <;> cases hk),
    fun _ h => nomatch h⟩
  · obtain ⟨f, htb, hfv, h127⟩ := hsat hns
    exact ⟨f, free_slow_of_tail htb, hfv, h127⟩
  · rcases hu with hz | hall
    · exact .inr (.inl ⟨hz, (cms.inline_mask hz).2⟩)
    · exact .inl hall

theorem range_contains_u32 {lo hi x : U32}
    (h : core.ops.range.Range.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
      { start := lo, «end» := hi } x = ok true) : lo.val ≤ x.val ∧ x.val < hi.val := by
  unfold core.ops.range.Range.contains at h
  simp only [liftFun2, core.cmp.impls.PartialOrdU32.le,
    core.cmp.impls.PartialOrdU32.lt, bind_ok] at h
  by_cases h1 : lo.val ≤ x.val
  · simp only [h1, decide_true, ↓reduceIte, Result.ok.injEq, decide_eq_true_eq] at h
    exact ⟨h1, h⟩
  · simp [h1] at h

theorem u16_max_minus_one_val :
    (U32.wrapping_sub (core.convert.num.FromU32U16.from core.num.U16.MAX) 1#u32).val = 65534 := by
  rw [U32.wrapping_sub_val_eq, core.convert.num.FromU32U16.from_val_eq, u16max_val, UScalar.size_def]
  rfl

/-- A closed leaf cell with empty mask, loose bound and free bound has exact metadata. -/
theorem cellMeta_closed0 {L : verified_arena.Arena level_ast.Univ} {S : scope_backend.Storage} {e a b : U32}
    {kind : scope_backend.PackedKind} {r : RawTerm} (hl : r.looseBound = 0) (ho : ∀ k, ¬ r.Occurs k)
    (hf : r.freeBound = 0) (hlv : r.LevelsOK (LevelClosedA (arenaCell L)))
    (hun : (kind = .Bound ∨ kind = .Free ∨ kind = .Sort ∨ kind = .Nat ∨ kind = .Str) → b = 0#u32)
    (hconst : ∀ n, r = .const n [] → b = 0#u32) :
    CellMetaOK L S e ⟨a, b, 0#u32, kind, 0#u8, 0#u16⟩ r := by
  obtain ⟨hlt, hv⟩ := inlineFree_zero _ _ 0#u32 _ 0#u16
  exact cellMeta_closed hl ho (fun _ => by rw [hv, hf]) (fun hns => absurd hlt hns) (fun _ => hlv) hun hconst

/-- The cell `try_push_inline` plans for a bound variable has exact metadata. -/
theorem tryBound_cell {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage} {j : U32} {pn : scope_backend.PackedNode} {e : U32} {raw : RawTerm}
    (hr : RawOfNode (termCell s) (.Bound j) raw)
    (hst : tryBound s j = ok (.inl pn)) : ∀ S, CellMetaOK L S e pn raw := by
  intro S
  unfold tryBound at hst
  simp only [RawOfNode] at hr
  subst hr
  simp only [lift, bind_ok] at hst
  obtain ⟨s1, hs1, hst'⟩ := bind_eq_ok hst
  cases s1 with
  | inr q => cases Result.ok_injective hst'
  | inl t =>
    obtain ⟨j1, j2, j3⟩ := t
    simp only at hst'
    cases Result.ok_injective hst'
    split at hs1
    · rename_i hlt
      cases Result.ok_injective hs1
      exact bound_short_cell (by have := (UScalar.lt_equiv _ _).mp hlt; simpa using this)
    · split at hs1
      · unwind hs1
        all_goals cases Result.ok_injective hs1
      · obtain ⟨b, hb, hs2⟩ := bind_eq_ok hs1
        split at hs2
        · rename_i hbt
          subst hbt
          cases Result.ok_injective hs2
          obtain ⟨-, hlt⟩ := range_contains_u32 hb
          rw [u16_max_minus_one_val] at hlt
          exact bound_all_cell hlt
        · cases Result.ok_injective hs2

/-- The cell `try_push_inline` plans for a sort has exact metadata. -/
theorem trySort_cell {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage} {leaf : Bool} {l : U32} {pn : scope_backend.PackedNode} {e : U32} {raw : RawTerm}
    (hr : RawOfNode (termCell s) (.«Sort» l) raw)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) (.«Sort» l))
    (hst : trySort leaf l = ok (.inl pn)) : ∀ S, CellMetaOK L S e pn raw := by
  intro S
  unfold trySort at hst
  simp only [RawOfNode] at hr
  subst hr
  simp only [lift, bind_ok] at hst
  cases Result.ok_injective hst
  exact leaf_cell rfl (fun _ h => h) rfl (fun hl => hleaf hl) (fun _ => rfl) (fun _ h => nomatch h)

/-- The cell `try_push_inline` plans for a constant has exact metadata. -/
theorem tryConst_cell {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage} {leaf : Bool} {n : U32} {us : expr_ast.universe_args.UniverseArgs} {pn : scope_backend.PackedNode} {e : U32} {raw : RawTerm}
    (hr : RawOfNode (termCell s) (.Const n us) raw)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) (.Const n us))
    (hst : tryConst s leaf n us = ok (.inl pn)) : ∀ S, CellMetaOK L S e pn raw := by
  intro S
  unfold tryConst at hst
  simp only [RawOfNode] at hr
  subst hr
  obtain ⟨sl, hsl, hst1⟩ := bind_eq_ok hst
  obtain ⟨emp, hemp, hst2⟩ := bind_eq_ok hst1
  obtain ⟨s1, hs1, hst3⟩ := bind_eq_ok hst2
  cases s1 with
  | inr q => cases Result.ok_injective hst3
  | inl b1 =>
    simp only [lift, bind_ok] at hst3
    cases Result.ok_injective hst3
    have hconst : ∀ n', RawTerm.const n (UniverseArgs.toList us) = .const n' [] → b1 = 0#u32 := by
      intro n' hraw
      have hnil : UniverseArgs.toList us = [] := (RawTerm.const.inj hraw).2
      have hslv := as_slice_val hsl
      simp only [core.slice.Slice.is_empty] at hemp
      cases Result.ok_injective hemp
      have hz : sl.length = 0 := by
        change sl.val.length = 0
        rw [hslv, hnil]; rfl
      simp only [hz, decide_true, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      rfl
    exact leaf_cell rfl (fun _ h => h) rfl (fun hl => hleaf hl)
      (fun hk => by rcases hk with hk | hk | hk | hk | hk <;> cases hk) hconst

/-- The final commit of `try_push_inline` writes the planned cell, which has exact metadata. -/
theorem tryCommit_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage} {pn : scope_backend.PackedNode} {i : U32} {raw : RawTerm}
    (hwf : TermStoreWF s) (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (hcell : ∀ S, CellMetaOK L S i pn raw)
    (h1 : tryCommit s pn = ok (some (some i), s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold tryCommit at h1
  obtain ⟨len, hlen, h2⟩ := bind_eq_ok h1
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨o, hno, h3⟩ := bind_eq_ok h2
  cases o with
  | none => cases Result.ok_injective h3
  | some index =>
  obtain ⟨hidx, -, hroom⟩ := next_index_some hno
  rw [hlenv] at hidx hroom
  simp only at h3
  obtain ⟨a1, ha1, h4⟩ := bind_eq_ok h3
  have hpair := Prod.mk.inj (Result.ok_injective h4)
  have hii : index = i := Option.some.inj (Option.some.inj hpair.1)
  subst i
  have hs' := hpair.2
  subst hs'
  obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
  refine ⟨tailKept_plain hbase rfl rfl rfl rfl, fun p hpc => ?_⟩
  change arenaCell a1 _ = some p at hpc
  rw [hidx, hc1] at hpc
  cases hpc
  exact hcell _

/-- A cell `try_push_inline` commits for a bound variable has exact metadata. -/
theorem tryBound_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage} {j : U32} {i : U32} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (hr : RawOfNode (termCell s) (.Bound j) raw)
    (hst : tryBound s j = ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hwf := hok.store
  have hbase := hok.tailBase
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold tryBound at hst
  simp only [RawOfNode] at hr
  subst hr
  simp only [lift, bind_ok] at hst
  obtain ⟨s1, hs1, hst'⟩ := bind_eq_ok hst
  cases s1 with
  | inl t =>
    obtain ⟨j1, j2, j3⟩ := t
    simp only at hst'
    cases Result.ok_injective hst'
  | inr p =>
    simp only at hst'
    cases Result.ok_injective hst'
    split at hs1
    · cases Result.ok_injective hs1
    · rename_i hge
      split at hs1
      · rename_i hlt64
        have hge' : 31 ≤ j.val := by have := (UScalar.lt_equiv _ _).not.mp hge; simp at this; omega
        have hlt64' : j.val < 64 := by have := (UScalar.lt_equiv _ _).mp hlt64; simpa using this
        obtain ⟨len, hlen, hs2⟩ := bind_eq_ok hs1
        have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
        obtain ⟨o, hno, hs3⟩ := bind_eq_ok hs2
        cases o with
        | none => cases Result.ok_injective hs3
        | some index =>
        obtain ⟨hidx, -, hroom⟩ := next_index_some hno
        rw [hlenv] at hidx hroom
        simp only at hs3
        obtain ⟨wl, hwl, hs4⟩ := bind_eq_ok hs3
        have hwlv := arena_len_of_bounded hwf.wide_masks.bounded hwl
        obtain ⟨r, hr, hs5⟩ := bind_eq_ok hs4
        cases r with
        | Err _ => cases Result.ok_injective hs5
        | Ok widx =>
        obtain ⟨hwidx, -⟩ := try_from_ok hr
        simp only [wide_bit_eq, bind_ok] at hs5
        have hwb : (U32.wrapping_sub 2147483648#u32 1#u32).val = 2147483647 := by
          rw [U32.wrapping_sub_val_eq, UScalar.size_def]; rfl
        split at hs5
        · cases Result.ok_injective hs5
        · rename_i hwlt
          have hwlt' : widx.val < 2 ^ 31 - 1 := by
            have : ¬ (U32.wrapping_sub 2147483648#u32 1#u32).val ≤ widx.val := hwlt
            omega
          obtain ⟨wa, hwa, hs6⟩ := bind_eq_ok hs5
          obtain ⟨a1, ha1, hs7⟩ := bind_eq_ok hs6
          cases Result.ok_injective hs7
          have hwbd := hwf.wideMasksBound
          obtain ⟨-, hwc, -⟩ := SideStep.push hwf.wide_masks (by omega) hwa
          obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
          refine ⟨tailKept_plain hbase rfl rfl rfl rfl, fun p hpc => ?_⟩
          change arenaCell a1 _ = some p at hpc
          rw [hidx, hc1] at hpc
          cases hpc
          exact bound_wide_cell hge' hlt64' hwlt' (by
            change arenaCell wa widx.val = _; rw [hwidx, hwlv]; exact hwc)
      · obtain ⟨b, -, hs2⟩ := bind_eq_ok hs1
        split at hs2 <;> cases Result.ok_injective hs2

/-- A cell `try_push_inline` commits for a numeral has exact metadata. -/
theorem tryNat_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage} {v : alloc.sync.Arc num_bigint.biguint.BigUint} {i : U32} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (hr : RawOfNode (termCell s) (.Nat v) raw)
    (hst : tryNat s v = ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hwf := hok.store
  have hbase := hok.tailBase
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold tryNat at hst
  simp only [RawOfNode] at hr
  subst hr
  simp only [lift, bind_ok] at hst
  obtain ⟨len, hlen, hs2⟩ := bind_eq_ok hst
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨o, hno, hs3⟩ := bind_eq_ok hs2
  cases o with
  | none => cases Result.ok_injective hs3
  | some index =>
  obtain ⟨hidx, -, hroom⟩ := next_index_some hno
  rw [hlenv] at hidx hroom
  simp only at hs3
  obtain ⟨nl, -, hs4⟩ := bind_eq_ok hs3
  obtain ⟨r, -, hs5⟩ := bind_eq_ok hs4
  cases r with
  | Err _ => cases Result.ok_injective hs5
  | Ok nidx =>
  simp only at hs5
  obtain ⟨n1, -, hs6⟩ := bind_eq_ok hs5
  obtain ⟨a1, ha1, hs7⟩ := bind_eq_ok hs6
  cases Result.ok_injective hs7
  obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
  refine ⟨tailKept_plain hbase rfl rfl rfl rfl, fun p hpc => ?_⟩
  change arenaCell a1 _ = some p at hpc
  rw [hidx, hc1] at hpc
  cases hpc
  exact cellMeta_closed0 rfl (fun _ h => h) rfl trivial (fun _ => rfl) (fun _ h => nomatch h)

/-- A cell `try_push_inline` commits for a string has exact metadata. -/
theorem tryStr_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage} {v : alloc.sync.Arc String} {i : U32} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (hr : RawOfNode (termCell s) (.Str v) raw)
    (hst : tryStr s v = ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hwf := hok.store
  have hbase := hok.tailBase
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold tryStr at hst
  simp only [RawOfNode] at hr
  subst hr
  simp only [lift, bind_ok] at hst
  obtain ⟨len, hlen, hs2⟩ := bind_eq_ok hst
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨o, hno, hs3⟩ := bind_eq_ok hs2
  cases o with
  | none => cases Result.ok_injective hs3
  | some index =>
  obtain ⟨hidx, -, hroom⟩ := next_index_some hno
  rw [hlenv] at hidx hroom
  simp only at hs3
  obtain ⟨nl, -, hs4⟩ := bind_eq_ok hs3
  obtain ⟨r, -, hs5⟩ := bind_eq_ok hs4
  cases r with
  | Err _ => cases Result.ok_injective hs5
  | Ok nidx =>
  simp only at hs5
  obtain ⟨n1, -, hs6⟩ := bind_eq_ok hs5
  obtain ⟨a1, ha1, hs7⟩ := bind_eq_ok hs6
  cases Result.ok_injective hs7
  obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
  refine ⟨tailKept_plain hbase rfl rfl rfl rfl, fun p hpc => ?_⟩
  change arenaCell a1 _ = some p at hpc
  rw [hidx, hc1] at hpc
  cases hpc
  exact cellMeta_closed0 rfl (fun _ h => h) rfl trivial (fun _ => rfl) (fun _ h => nomatch h)

/-- A cell `try_push_inline` commits for a projection has exact metadata. -/
theorem tryProj_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage} {n k x : U32} {i : U32} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (hr : RawOfNode (termCell s) (.Proj n k x) raw)
    (hst : tryProj s n k x = ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hwf := hok.store
  have hbase := hok.tailBase
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold tryProj at hst
  obtain ⟨rs, rfl, hrs⟩ := hr
  simp only [lift, bind_ok] at hst
  obtain ⟨ps, hps, hst1⟩ := bind_eq_ok hst
  have hcs := hwf.packed.arenaCell_of_packed_uncached hps
  rw [cast_usize_val] at hcs
  have cms := hok.cells x ps rs hcs hrs
  split at hst1
  · cases Result.ok_injective hst1
  · rename_i hrmax
    simp only [wide_bit_eq, bind_ok] at hst1
    obtain ⟨s2, hs2, hst2⟩ := bind_eq_ok hst1
    cases s2 with
    | inr q2 =>
      simp only at hst2
      cases Result.ok_injective hst2
      split at hs2
      · split at hs2
        · cases Result.ok_injective hs2
        · cases Result.ok_injective hs2
      · cases Result.ok_injective hs2
    | inl _ =>
    have hu' : (ps.u &&& 2147483648#u32) = 0#u32 ∨ ps.u = scope_backend.U_ALL := by
      split at hs2
      · split at hs2
        · cases Result.ok_injective hs2
        · rename_i hall
          right
          simpa only [bne_iff_ne, ne_eq, not_not] using hall
      · rename_i hz
        left
        simpa only [bne_iff_ne, ne_eq, not_not] using hz
    simp only at hst2
    obtain ⟨len, hlen, hs3⟩ := bind_eq_ok hst2
    have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
    obtain ⟨o, hno, hs4⟩ := bind_eq_ok hs3
    cases o with
    | none => cases Result.ok_injective hs4
    | some index =>
    obtain ⟨hidx, -, hroom⟩ := next_index_some hno
    rw [hlenv] at hidx hroom
    simp only at hs4
    obtain ⟨el, -, hs5⟩ := bind_eq_ok hs4
    obtain ⟨r, -, hs6⟩ := bind_eq_ok hs5
    cases r with
    | Err _ => cases Result.ok_injective hs6
    | Ok eidx =>
    simp only at hs6
    obtain ⟨ea, hea, hs7⟩ := bind_eq_ok hs6
    obtain ⟨a1, ha1, hs8⟩ := bind_eq_ok hs7
    simp only [inline_free_eq, bind_ok] at hs8
    obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
    have hlt' : ps.rng ≠ core.num.U16.MAX := hrmax
    split at hs8
    · rename_i hsat
      obtain ⟨fr, hfr, hs9⟩ := bind_eq_ok hs8
      obtain ⟨self1, hrec, hs10⟩ := bind_eq_ok hs9
      cases Result.ok_injective hs10
      have hns : ¬ inlineFree ps < scope_backend.FREE_SAT := by
        rw [hsat]; exact lt_irrefl _
      obtain ⟨f, hf, hfv, h127⟩ := cms.freeSat hns
      have hf' : scope_backend.Storage.free_slow { s with packed := a1, extra := ea } x = ok f :=
        free_slow_mono (s := s) rfl rfl hf
      rw [hf'] at hfr
      have hfr' := Result.ok_injective hfr
      subst fr
      have hnz : f ≠ 0#u32 := fun hz => by rw [hz] at h127; simp at h127
      obtain ⟨hk, hp1, -, htb⟩ := commit_record (S := { s with packed := a1, extra := ea }) hbase
        rfl rfl rfl rfl (by rw [hidx]; rfl) (by rw [hidx]; omega) hnz hrec
      refine ⟨hk, fun p hpc => ?_⟩
      rw [hp1] at hpc
      change arenaCell a1 _ = some p at hpc
      rw [hidx, hc1] at hpc
      cases hpc
      exact proj_cell_meta cms hlt' hu' (fun _ => ⟨f, htb, hfv, h127⟩)
    · rename_i hsat
      cases Result.ok_injective hs8
      refine ⟨tailKept_plain hbase rfl rfl rfl rfl, fun p hpc => ?_⟩
      change arenaCell a1 _ = some p at hpc
      rw [hidx, hc1] at hpc
      cases hpc
      refine proj_cell_meta cms hlt' hu' (fun hns => absurd ?_ hns)
      have hle := inlineFree_le ps
      rw [lt_free_sat_iff]
      have hne : (inlineFree ps).val ≠ 127 := fun he => hsat (UScalar.eq_of_val_eq (by
        rw [he, free_sat_val]; rfl))
      omega

/-- The plan of a `let`'s inline write declines with no handle and the store it was given. -/
theorem tryLetPlan_inr_none {s : scope_backend.Storage} {pt pv pb : scope_backend.PackedNode} {i6 : U32}
    {p : Option (Option U32) × scope_backend.Storage} (hs1 : tryLetPlan s pt pv pb i6 = ok (.inr p)) :
    p = (none, s) := by
  unfold tryLetPlan at hs1
  unwind hs1 <;> cases Result.ok_injective hs1
  all_goals rfl

/-- A `let` cell planned by `try_push_inline` reuses its children's cells and encodes the mask. -/
theorem tryLetPlan_meta_inl {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage} {t v b : U32}
    {rt rv rb : RawTerm} {pt pv pb pn pn1 pn2 : scope_backend.PackedNode} {u : U32}
    (cmt : CellMetaOK L s t pt rt) (cmv : CellMetaOK L s v pv rv) (cmb : CellMetaOK L s b pb rb)
    (hs1 : tryLetPlan s pt pv pb ((pt.u ||| pv.u ||| pb.u) &&& 2147483648#u32) = ok (.inl (pn, pn1, pn2, u))) :
    pn = pt ∧ pn1 = pv ∧ pn2 = pb ∧ pt.rng ≠ core.num.U16.MAX ∧ pv.rng ≠ core.num.U16.MAX ∧
      pb.rng ≠ core.num.U16.MAX ∧ MaskEnc s u (.letE rt rv rb) := by
  have hocc : ∀ k, (RawTerm.letE rt rv rb).Occurs k ↔ (rt.Occurs k ∨ rv.Occurs k) ∨ rb.Occurs (k + 1) := by
    intro k; simp only [RawTerm.Occurs]; tauto
  unfold tryLetPlan at hs1
  simp only [lift, bind_ok, wide_bit_eq] at hs1
  split at hs1
  · rename_i hz
    cases Result.ok_injective hs1
    obtain ⟨hz12, hz3⟩ := wide_zero_of_or hz
    obtain ⟨hz1, hz2⟩ := wide_zero_of_or hz12
    obtain ⟨h1r, h1m⟩ := cmt.inline_mask hz1
    obtain ⟨h2r, h2m⟩ := cmv.inline_mask hz2
    obtain ⟨h3r, h3m⟩ := cmb.inline_mask hz3
    obtain ⟨hs0, hs1'⟩ := inline_shr hz3 h3m
    obtain ⟨ho12, hm12⟩ := inline_or hz1 hz2 h1m h2m
    obtain ⟨ho, hm⟩ := inline_or ho12 hs0 hm12 hs1'
    exact ⟨rfl, rfl, rfl, h1r, h2r, h3r, .inr (.inl ⟨ho, hm.congr (fun k => (hocc k).symm)⟩)⟩
  · split at hs1
    · rename_i h1
      split at hs1
      · rename_i h2
        split at hs1
        · rename_i h3
          refine ?_
          unwind hs1
          all_goals first
            | (cases Result.ok_injective hs1; done)
            | (have hs1' := Sum.inl.inj (Result.ok_injective hs1)
               simp only [Prod.mk.injEq] at hs1'
               obtain ⟨rfl, rfl, rfl, rfl⟩ := hs1'
               exact ⟨rfl, rfl, rfl, u16_lt_max_ne h1, u16_lt_max_ne h2, u16_lt_max_ne h3, .inl rfl⟩)
        · cases Result.ok_injective hs1
      · cases Result.ok_injective hs1
    · cases Result.ok_injective hs1

/-- The commit of a `let`'s inline write after its plan writes exact metadata. -/
theorem tryLetCommit_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage} {t v b i u : U32}
    {rt rv rb : RawTerm} {pt pv pb : scope_backend.PackedNode}
    (hwf : TermStoreWF s) (hbase : s.free_tail.val ≠ [] → s.free_tail_base.val ≤ termLen s)
    (cmt : CellMetaOK L s t pt rt) (cmv : CellMetaOK L s v pv rv) (cmb : CellMetaOK L s b pb rb)
    (hrt' : pt.rng ≠ core.num.U16.MAX) (hrv' : pv.rng ≠ core.num.U16.MAX) (hrb' : pb.rng ≠ core.num.U16.MAX)
    (hmask : MaskEnc s u (.letE rt rv rb))
    (hst4 : tryLetCommit s t v b (pt, pv, pb, u) = ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p (.letE rt rv rb) := by
  have hu := u32_max_le_usize_max
  have hU32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  unfold tryLetCommit at hst4
  simp only [lift, bind_ok] at hst4
  simp only [inline_free_eq, flag_poly_eq, bind_ok] at hst4
  obtain ⟨len, hlen, h5⟩ := bind_eq_ok hst4
  have hlenv := arena_len_of_bounded hwf.packed.bounded hlen
  obtain ⟨o, hno, h6⟩ := bind_eq_ok h5
  cases o with
  | none => cases Result.ok_injective h6
  | some index =>
  obtain ⟨hidx, -, hroom⟩ := next_index_some hno
  rw [hlenv] at hidx hroom
  simp only at h6
  obtain ⟨el, -, h7⟩ := bind_eq_ok h6
  obtain ⟨r, -, h8⟩ := bind_eq_ok h7
  cases r with
  | Err _ => cases Result.ok_injective h8
  | Ok eidx =>
  simp only at h8
  obtain ⟨s2, hs2, h9⟩ := bind_eq_ok h8
  cases s2 with
  | inr q2 =>
    simp only at h9
    cases Result.ok_injective h9
    split at hs2
    · rename_i hft
      obtain ⟨s3, hs3, hs2'⟩ := bind_eq_ok hs2
      cases s3 with
      | inl _ => cases Result.ok_injective hs2'
      | inr q3 =>
        cases Result.ok_injective hs2'
        split at hs3
        · rename_i hfv
          split at hs3
          · rename_i hfb
            obtain ⟨ea, -, hs3a⟩ := bind_eq_ok hs3
            obtain ⟨a1, ha1, hs3b⟩ := bind_eq_ok hs3a
            cases Result.ok_injective hs3b
            obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
            refine ⟨tailKept_plain hbase rfl rfl rfl rfl, fun p hpc => ?_⟩
            change arenaCell a1 _ = some p at hpc
            rw [hidx, hc1] at hpc
            cases hpc
            exact let_cell_meta cmt cmv cmb hrt' hrv' hrb' hmask (.inl ⟨hft, hfv, hfb, rfl⟩)
          · cases Result.ok_injective hs3
        · cases Result.ok_injective hs3
    · cases Result.ok_injective hs2
  | inl _ =>
    have hsat : ¬ inlineFree pt < scope_backend.FREE_SAT ∨ ¬ inlineFree pv < scope_backend.FREE_SAT ∨
        ¬ inlineFree pb < scope_backend.FREE_SAT := by
      by_contra hc
      rcases not_or.mp hc with ⟨hc1, hc23⟩
      rcases not_or.mp hc23 with ⟨hc2, hc3⟩
      simp only [not_not.mp hc1, not_not.mp hc2, not_not.mp hc3, ↓reduceIte] at hs2
      obtain ⟨w, hw, hs2'⟩ := bind_eq_ok hs2
      obtain ⟨_, _, hw1⟩ := bind_eq_ok hw
      obtain ⟨_, _, hw2⟩ := bind_eq_ok hw1
      cases Result.ok_injective hw2
      cases Result.ok_injective hs2'
    simp only at h9
    obtain ⟨frt, hfrt, h10⟩ := bind_eq_ok h9
    obtain ⟨frv, hfrv, h11⟩ := bind_eq_ok h10
    obtain ⟨hftv, hfts⟩ := child_free cmt rfl rfl hfrt
    obtain ⟨hfvv, hfvs⟩ := child_free cmv rfl rfl hfrv
    have hcommit : ∀ (frb : U32), frb.val = rb.freeBound →
        (¬ inlineFree pb < scope_backend.FREE_SAT → 127 ≤ frb.val) →
        ∀ (ea : verified_arena.Arena (Std.Array U32 2#usize))
          (a1 : verified_arena.Arena scope_backend.PackedNode) (self1 : scope_backend.Storage),
        verified_arena.Arena.push s.packed ⟨t, eidx, u, .Let,
          UScalar.wrapping_shl_UScalar scope_backend.FREE_SAT scope_backend.FREE_SHIFT |||
            ((pt.flags ||| pv.flags ||| pb.flags) &&& 1#u8),
          core.cmp.impls.OrdU16.max (core.cmp.impls.OrdU16.max pt.rng pv.rng)
            (core.num.U16.saturating_sub pb.rng 1#u16)⟩ = ok a1 →
        scope_backend.Storage.record_free_bound { s with packed := a1, extra := ea } index
          (core.cmp.impls.OrdU32.max (core.cmp.impls.OrdU32.max frt frv) frb) = ok self1 →
        TailKept s self1 ∧ ∀ p, arenaCell self1.packed index.val = some p →
          CellMetaOK L self1 index p (.letE rt rv rb) := by
      intro frb hfrb hfbs ea a1 self1 ha1 hrec
      have hmax : (core.cmp.impls.OrdU32.max (core.cmp.impls.OrdU32.max frt frv) frb).val =
          max (max frt.val frv.val) frb.val := by rw [u32_max_val, u32_max_val]
      have h127 : 127 ≤ (core.cmp.impls.OrdU32.max (core.cmp.impls.OrdU32.max frt frv) frb).val := by
        rw [hmax]
        rcases hsat with hs | hs | hs
        · have := hfts hs; omega
        · have := hfvs hs; omega
        · have := hfbs hs; omega
      have hnz : core.cmp.impls.OrdU32.max (core.cmp.impls.OrdU32.max frt frv) frb ≠ 0#u32 :=
        fun hz => by rw [hz] at h127; simp at h127
      obtain ⟨hk, hp1, hw1, htb⟩ := commit_record (S := { s with packed := a1, extra := ea }) hbase
        rfl rfl rfl rfl (by rw [hidx]; rfl) (by rw [hidx]; omega) hnz hrec
      obtain ⟨-, -, -, hc1, -⟩ := arena_push_wf hwf.packed (by omega) ha1
      refine ⟨hk, fun p hpc => ?_⟩
      rw [hp1] at hpc
      change arenaCell a1 _ = some p at hpc
      rw [hidx, hc1] at hpc
      cases hpc
      exact let_cell_meta cmt cmv cmb hrt' hrv' hrb' (hmask.mono (by rw [hw1]; exact ArenaExtends.refl _))
        (.inr ⟨hsat, rfl, _, htb, by rw [hmax, hftv, hfvv, hfrb]⟩)
    split at h11
    · rename_i hfb
      obtain ⟨ea, -, h12⟩ := bind_eq_ok h11
      obtain ⟨a1, ha1, h13⟩ := bind_eq_ok h12
      obtain ⟨self1, hrec, h14⟩ := bind_eq_ok h13
      cases Result.ok_injective h14
      exact hcommit _ (by rw [core.convert.num.FromU32U8.from_val_eq]; exact cmb.freeInline hfb)
        (fun hn => absurd hfb hn) ea a1 _ ha1 hrec
    · rename_i hfb
      obtain ⟨frb, hfrb, h12⟩ := bind_eq_ok h11
      obtain ⟨hfbv, hfbs⟩ := child_free cmb rfl rfl
        (show (if inlineFree pb < scope_backend.FREE_SAT then
            ok (core.convert.num.FromU32U8.from (inlineFree pb)) else
            scope_backend.Storage.free_slow s b) = ok frb by simp only [hfb, ↓reduceIte]; exact hfrb)
      obtain ⟨ea, -, h13⟩ := bind_eq_ok h12
      obtain ⟨a1, ha1, h14⟩ := bind_eq_ok h13
      obtain ⟨self1, hrec, h15⟩ := bind_eq_ok h14
      cases Result.ok_injective h15
      exact hcommit frb hfbv hfbs ea a1 _ ha1 hrec

/-- A cell `try_push_inline` commits for a `let` has exact metadata. -/
theorem tryLet_meta {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage} {t v b : U32} {i : U32}
    {raw : RawTerm} (hok : TermStoreOK L s) (hr : RawOfNode (termCell s) (.Let t v b) raw)
    (hst : tryLet s t v b = ok (.inr (some (some i), s'))) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hwf := hok.store
  have hbase := hok.tailBase
  unfold tryLet at hst
  obtain ⟨rt, rv, rb, rfl, hrt, hrv, hrb⟩ := hr
  simp only [lift, bind_ok, wide_bit_eq] at hst
  obtain ⟨pt, hpt, hst1⟩ := bind_eq_ok hst
  obtain ⟨pv, hpv, hst2⟩ := bind_eq_ok hst1
  obtain ⟨pb, hpb, hst3⟩ := bind_eq_ok hst2
  have hct := hwf.packed.arenaCell_of_packed_uncached hpt
  have hcv := hwf.packed.arenaCell_of_packed_uncached hpv
  have hcb := hwf.packed.arenaCell_of_packed_uncached hpb
  rw [cast_usize_val] at hct hcv hcb
  have cmt := hok.cells t pt rt hct hrt
  have cmv := hok.cells v pv rv hcv hrv
  have cmb := hok.cells b pb rb hcb hrb
  obtain ⟨s1, hs1, hst4⟩ := bind_eq_ok hst3
  rcases s1 with ⟨pn, pn1, pn2, u⟩ | q1
  · obtain ⟨rfl, rfl, rfl, hrt', hrv', hrb', hmask⟩ := tryLetPlan_meta_inl cmt cmv cmb hs1
    simp only at hst4
    exact tryLetCommit_meta hwf hbase cmt cmv cmb hrt' hrv' hrb' hmask hst4
  · cases tryLetPlan_inr_none hs1
    simp only at hst4
    cases Result.ok_injective hst4

/-- A constant's inline write commits no cell of its own. -/
theorem tryConst_inr_some {s s' : scope_backend.Storage} {leaf : Bool} {n i : U32}
    {us : expr_ast.universe_args.UniverseArgs}
    (hst : tryConst s leaf n us = ok (.inr (some (some i), s'))) : False := by
  unfold tryConst at hst
  obtain ⟨sl, -, hst1⟩ := bind_eq_ok hst
  obtain ⟨emp, -, hst2⟩ := bind_eq_ok hst1
  obtain ⟨s1, hs1, hst3⟩ := bind_eq_ok hst2
  cases s1 with
  | inl b1 =>
    simp only [lift, bind_ok] at hst3
    cases Result.ok_injective hst3
  | inr q =>
    simp only at hst3
    cases Result.ok_injective hst3
    unwind hs1
    all_goals cases Result.ok_injective hs1

/-- `Storage::try_push_inline` (`scope_backend.rs`): a cell written inline encodes exact metadata for
the term its node decodes to. -/
theorem try_push_inline_meta {L : verified_arena.Arena level_ast.Univ}
    {s s' : scope_backend.Storage} {node : expr_ast.Node} {leaf : Bool} {i : U32} {raw : RawTerm}
    (hok : TermStoreOK L s) (hr : RawOfNode (termCell s) node raw)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (h : scope_backend.Storage.try_push_inline s node leaf = ok (some (some i), s')) :
    TailKept s s' ∧ ∀ p, arenaCell s'.packed i.val = some p → CellMetaOK L s' i p raw := by
  have hwf := hok.store
  have hbase := hok.tailBase
  rw [try_push_inline_split] at h
  obtain ⟨st, hst, h1⟩ := bind_eq_ok h
  clear h
  rcases st with pn | q
  · refine tryCommit_meta hwf hbase ?_ h1
    cases node with
    | Bound j => exact tryBound_cell hr hst
    | «Sort» l => exact trySort_cell hr hleaf hst
    | Const n us => exact tryConst_cell hr hleaf hst
    | Free x => cases Result.ok_injective hst
    | App x y | Lam x y | Pi x y =>
      obtain ⟨⟨o, s1⟩, -, hst'⟩ := bind_eq_ok hst
      cases Result.ok_injective hst'
    | Let x y z => exact (tryLet_inl hst).elim
    | Proj x y z => exact (tryProj_inl hst).elim
    | Nat x => exact (tryNat_inl hst).elim
    | Str x => exact (tryStr_inl hst).elim
  · cases Result.ok_injective h1
    cases node with
    | Bound j => exact tryBound_meta hok hr hst
    | «Sort» l => exact (trySort_inr hst).elim
    | Const n us => exact (tryConst_inr_some hst).elim
    | Free x => cases Result.ok_injective hst
    | App x y | Lam x y | Pi x y =>
      obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
      obtain ⟨⟨o, s1⟩, hbin, hst'⟩ := bind_eq_ok hst
      have hq := Sum.inr.inj (Result.ok_injective hst')
      simp only [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact push_binary_inline_meta hok ha hb (by simp [RawTerm.looseBound])
        (fun k => by simp [RawTerm.Occurs]) (by simp [RawTerm.freeBound])
        (fun h1 h2 => ⟨h1, h2⟩) (fun hk => by rcases hk with hk | hk | hk | hk | hk <;> cases hk)
        (fun _ h => nomatch h) hbin
    | Nat v => exact tryNat_meta hok hr hst
    | Str v => exact tryStr_meta hok hr hst
    | Proj n k x => exact tryProj_meta hok hr hst
    | Let t v b => exact tryLet_meta hok hr hst

end Layered.Terms
