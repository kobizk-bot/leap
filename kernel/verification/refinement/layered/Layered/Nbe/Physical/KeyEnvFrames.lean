import Layered.Nbe.Physical.Inv
import Layered.Nbe.Physical.FailureTac
import Layered.Nbe.LookupPeelBE
import Layered.Nbe.SpineNeutralBE

/-!
# Batch A2 Part 1: Bit-Mask Pruning, `intern_frame`, `collect_values_slice`, `prune`, `masked_key`

Proves:
- Bit-manipulation helpers (`maskIndices`, `maskIndices_at`, `maskIndices_clear`, `bitsBelow_maskIndices`,
  `u64_trailing_zeros_val`, `u64_leading_zeros_bound`, `u64_count_ones_eq_maskIndices_len`),
- `CEnv.sparseWindow` and `sparse_window_frame` (building `EnvRep` for pruned `frame` and `chain` nodes),
- `intern_frame_spec` (preserving `Inv`, `FrameIdsOK`, `EnvOriginOK`, `EnvsReadOK`),
- `collect_values_slice_spec` (all 3 loops: `loop0`, `loop0_loop0`, `loop0_loop1`),
- `prune_spec` (mutating only `pruned`/`pruned_before`, preserving `EngineRd` and `PrunedCacheOK`),
- `masked_key_spec`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels Leap.Refinement.Models

namespace Layered.Nbe.Physical

/-! ### 1. Bit-Mask, `maskIndices`, and `U64` Helpers -/

/-- Selected variable indices in increasing order within `[0, width)`. -/
def maskIndices (width mask : Nat) : List Nat :=
  (List.range width).filter (mask.testBit ·)

theorem maskIndices_mem {width mask i : Nat} :
    i ∈ maskIndices width mask ↔ i < width ∧ mask.testBit i = true := by
  simp [maskIndices]

theorem maskIndices_length_eq_bitsBelow (width mask : Nat) :
    (maskIndices width mask).length = bitsBelow mask width := rfl

theorem maskIndices_at {width mask i : Nat} (hi : i < width) (hb : mask.testBit i = true) :
    (maskIndices width mask)[bitsBelow mask i]? = some i := by
  induction width with
  | zero => omega
  | succ w ih =>
    by_cases hlt : i < w
    · have hrec := ih hlt
      have hidx := (List.getElem?_eq_some_iff.mp hrec).1
      simp only [maskIndices, List.range_succ, List.filter_append] at hrec hidx ⊢
      rw [List.getElem?_append_left hidx]
      exact hrec
    · have heq : i = w := by omega
      subst heq
      simp [maskIndices, List.range_succ, List.filter_append, hb, bitsBelow]

theorem maskIndices_pairwise (width mask : Nat) :
    (maskIndices width mask).Pairwise (· < ·) := by
  induction width with
  | zero => simp [maskIndices]
  | succ w ih =>
    simp only [maskIndices, List.range_succ, List.filter_append]
    rw [List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · by_cases hb : mask.testBit w = true <;> simp [hb]
    · intro a ha b hb
      have haw : a < w := (List.mem_filter.mp ha).1 |> List.mem_range.mp
      by_cases hbw : mask.testBit w = true
      · simp only [List.filter_cons, hbw, ↓reduceIte, List.filter_nil, List.mem_singleton] at hb
        omega
      · simp [hbw] at hb

theorem bitsBelow_maskIndices {width mask k i : Nat}
    (hget : (maskIndices width mask)[k]? = some i) :
    bitsBelow mask i = k := by
  have hmem : i ∈ maskIndices width mask := List.mem_of_getElem? hget
  obtain ⟨hi, hb⟩ := maskIndices_mem.mp hmem
  have hget2 := maskIndices_at hi hb
  have hlt1 : k < (maskIndices width mask).length := (List.getElem?_eq_some_iff.mp hget).1
  have hlt2 : bitsBelow mask i < (maskIndices width mask).length := (List.getElem?_eq_some_iff.mp hget2).1
  have hnodup : (maskIndices width mask).Nodup :=
    (maskIndices_pairwise width mask).imp (fun h => Nat.ne_of_lt h)
  have hval : (maskIndices width mask)[k]'hlt1 = (maskIndices width mask)[bitsBelow mask i]'hlt2 := by
    have h1 := List.getElem?_eq_getElem hlt1
    have h2 := List.getElem?_eq_getElem hlt2
    rw [h1] at hget; rw [h2] at hget2
    exact (Option.some.inj hget).trans (Option.some.inj hget2).symm
  exact ((List.Nodup.getElem_inj_iff hnodup).mp hval).symm

theorem maskIndices_succ (width mask : Nat) :
    maskIndices (width + 1) mask =
      (if mask % 2 = 1 then [0] else []) ++ (maskIndices width (mask / 2)).map Nat.succ := by
  simp only [maskIndices, List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have heq : (List.range width).filter ((mask.testBit ·) ∘ Nat.succ) =
      (List.range width).filter ((mask / 2).testBit ·) := by
    apply List.filter_congr
    intro i _
    simp [Function.comp, Nat.testBit_succ]
  rw [heq]
  rcases Nat.mod_two_eq_zero_or_one mask with h | h <;> simp [Nat.testBit_zero, h]

theorem maskIndices_clear {width mask : Nat} (hb : mask < 2 ^ width) (hz : 0 < mask) :
    maskIndices width mask = StdModel.trailingZeros width mask ::
      maskIndices width (mask &&& (mask - 1)) := by
  induction width generalizing mask with
  | zero => simp at hb; omega
  | succ width ih =>
    have hq : mask / 2 < 2 ^ width := by rw [Nat.pow_succ] at hb; omega
    by_cases heven : mask % 2 = 0
    · have hqp : 0 < mask / 2 := by omega
      have hclear : (mask &&& (mask - 1)) / 2 = (mask / 2) &&& (mask / 2 - 1) := by
        rw [Nat.and_div_two, show (mask - 1) / 2 = mask / 2 - 1 by omega]
      have hbit : (mask &&& (mask - 1)) % 2 = 0 := by
        have hn : ¬ (mask &&& (mask - 1)) % 2 = 1 := by
          simp [Nat.and_mod_two_eq_one, heven]
        omega
      rw [maskIndices_succ, maskIndices_succ, hclear, hbit]
      simp only [show (0 : Nat) ≠ 1 by decide, ↓reduceIte, List.nil_append, ih hq hqp,
        List.map_cons, StdModel.trailingZeros, heven, Nat.succ_eq_add_one, Nat.add_comm]
    · have hodd : mask % 2 = 1 := by omega
      have hclear : (mask &&& (mask - 1)) / 2 = mask / 2 := by
        rw [Nat.and_div_two, show (mask - 1) / 2 = mask / 2 by omega, Nat.and_self]
      have hbit : (mask &&& (mask - 1)) % 2 = 0 := by
        have hm : (mask - 1) % 2 = 0 := by omega
        have hn : ¬ (mask &&& (mask - 1)) % 2 = 1 := by
          simp [Nat.and_mod_two_eq_one, hm]
        omega
      rw [maskIndices_succ, maskIndices_succ, hclear, hbit]
      simp [StdModel.trailingZeros, hodd]

theorem trailingZeros_le {width mask i : Nat} (hi : i < width)
    (hb : mask.testBit i = true) : StdModel.trailingZeros width mask ≤ i := by
  induction width generalizing mask i with
  | zero => omega
  | succ width ih =>
    by_cases heven : mask % 2 = 0
    · simp only [StdModel.trailingZeros, heven, ↓reduceIte]
      cases i with
      | zero => simp [Nat.testBit_zero, heven] at hb
      | succ i =>
        have hrec := ih (mask := mask / 2) (i := i) (by omega)
          (by simpa only [Nat.testBit_succ] using hb)
        omega
    · simp [StdModel.trailingZeros, heven]

theorem maskIndices_add (a b mask : Nat) :
    maskIndices (a + b) mask = maskIndices a mask ++
      (maskIndices b (mask >>> a)).map (a + ·) := by
  simp only [maskIndices, List.range_add, List.filter_append, List.filter_map]
  congr 2
  apply List.filter_congr
  intro i _
  simp [Nat.testBit_shiftRight]

theorem maskIndices_truncate {a b mask : Nat} (hab : a ≤ b)
    (hz : ∀ i, a ≤ i → mask.testBit i = false) : maskIndices b mask = maskIndices a mask := by
  rw [show b = a + (b - a) by omega, maskIndices_add]
  have hempty : maskIndices (b - a) (mask >>> a) = [] := by
    simp only [maskIndices, List.filter_eq_nil_iff, List.mem_range]
    intro i _
    simp [Nat.testBit_shiftRight, hz (a + i) (by omega)]
  simp [hempty]

theorem maskIndices_shift {width offset mask : Nat} (hoff : offset ≤ width)
    (hb : mask < 2 ^ width) (hlo : ∀ i ∈ maskIndices width mask, offset ≤ i) :
    maskIndices width mask = (maskIndices width (mask >>> offset)).map (offset + ·) := by
  have hlozero : maskIndices offset mask = [] := by
    simp only [maskIndices, List.filter_eq_nil_iff, List.mem_range]
    intro i hi hbit
    have hm : i ∈ maskIndices width mask := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hbit⟩
    have := hlo i hm
    omega
  have hhi : maskIndices width (mask >>> offset) = maskIndices (width - offset) (mask >>> offset) := by
    apply maskIndices_truncate (by omega)
    intro i hi
    rw [Nat.testBit_shiftRight]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
  conv_lhs => rw [show width = offset + (width - offset) by omega, maskIndices_add]
  rw [hlozero, List.nil_append, hhi]

theorem u64_trailing_zeros_val {m : U64} {r : U32}
    (h : core.num.U64.trailing_zeros m = ok r) :
    r.val = StdModel.trailingZeros 64 m.val := by
  unfold core.num.U64.trailing_zeros at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp [U64.numBits]
  · simp at h

theorem u64_sub_one_and_val {m m1 m2 : U64} (hne : m ≠ 0#u64)
    (hsub : lift (U64.wrapping_sub m 1#u64) = ok m1) (hand : m &&& m1 = m2) :
    m2.val = m.val &&& (m.val - 1) := by
  have hpos : 1 ≤ m.val := by
    by_contra h0
    exact hne (UScalar.eq_of_val_eq (by change m.val = 0; omega))
  cases Result.ok_injective hsub
  rw [← hand, UScalar.val_and]
  exact congrArg (m.val &&& ·) (uscalar_wrapping_sub_val m 1#u64 hpos)

theorem u64_leading_zeros_bound (m : U64) :
    let len := U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros m)
    len.val ≤ 64 ∧ m.val < 2 ^ len.val := by
  have hlt64 : m.val < 2 ^ 64 := m.hBounds
  have hzeros : (core.num.U64.leading_zeros m).val = if m.val = 0 then 64 else 64 - Nat.log 2 m.val - 1 := by
    unfold core.num.U64.leading_zeros Aeneas.Std.BitVec.leadingZeros
    by_cases h0 : m.val = 0
    · have hzero : m.bv = 0 := BitVec.eq_of_toNat_eq h0
      rw [hzero, ite_eq_left h0]
      rfl
    · have hdiff : ¬ (m.bv = 0) := fun hz => h0 (congrArg BitVec.toNat hz)
      change m.bv.toNat ≠ 0 at h0
      simp only [hdiff, h0, ↓reduceIte, UScalar.val]
      change (64 - Nat.log 2 m.val - 1) % 2 ^ 32 = 64 - Nat.log 2 m.val - 1
      exact Nat.mod_eq_of_lt (by omega)
  have heq : (U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros m)).val =
      64 - (core.num.U64.leading_zeros m).val :=
    uscalar_wrapping_sub_val _ _ (by change _ ≤ 64; rw [hzeros]; split <;> omega)
  dsimp only
  rw [heq, hzeros]
  by_cases hm0 : m.val = 0
  · simp [hm0]
  · have hlogLt : Nat.log 2 m.val < 64 := Nat.log_lt_of_lt_pow hm0 hlt64
    simp only [hm0, ↓reduceIte]
    rw [show 64 - (64 - Nat.log 2 m.val - 1) = Nat.log 2 m.val + 1 by omega]
    exact ⟨by omega, Nat.lt_pow_succ_log_self (by decide : 1 < 2) m.val⟩

private theorem countOnes_eq_bitsBelow_k (w m : Nat) : StdModel.countOnes w m = bitsBelow m w := by
  induction w generalizing m with
  | zero => rfl
  | succ w ih =>
    simp only [StdModel.countOnes, bitsBelow, List.range_succ_eq_map, List.filter_cons,
      List.filter_map]
    have hmap : ((List.range w).filter (fun x => m.testBit (Nat.succ x))).length =
        ((List.range w).filter (fun x => (m / 2).testBit x)).length := by
      congr 1; apply List.filter_congr; intro x _
      simp [Nat.testBit_succ]
    have hih := ih (m / 2)
    simp only [bitsBelow] at hih
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · simp only [h, Nat.testBit_zero, show (0 : Nat) ≠ 1 by decide, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_map, Function.comp_def, hmap, hih, Nat.zero_add]
    · simp only [h, Nat.testBit_zero, decide_true, ↓reduceIte, List.length_cons,
        List.length_map, Function.comp_def, hmap, hih]
      omega

theorem u64_count_ones_eq_maskIndices_len {m : U64} {r : U32}
    (h : core.num.U64.count_ones m = ok r) :
    r.val = (maskIndices 64 m.val).length := by
  unfold core.num.U64.count_ones at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    exact countOnes_eq_bitsBelow_k 64 m.val
  · simp at h

theorem u64_bit_below_count_ones {mask : U64} {i : U32} {p p1 below : U64} {r : U32}
    (hi : i.val < 64)
    (hp : lift (U64.wrapping_shl 1#u64 i) = ok p)
    (hp1 : lift (U64.wrapping_sub p 1#u64) = ok p1)
    (hbelow : mask &&& p1 = below)
    (hcnt : core.num.U64.count_ones below = ok r) :
    r.val = bitsBelow mask.val i.val := by
  have hpVal : p.val = 2 ^ i.val := by
    rw [← Result.ok_injective hp]
    exact u64_shift_one_val hi
  have hp1Val : p1.val = 2 ^ i.val - 1 := by
    rw [← Result.ok_injective hp1]
    have hpos : 1 ≤ p.val := by rw [hpVal]; exact Nat.one_le_two_pow
    exact (uscalar_wrapping_sub_val p 1#u64 hpos).trans (by rw [hpVal]; rfl)
  have hbelowVal : below.val = mask.val &&& (2 ^ i.val - 1) := by
    rw [← hbelow, UScalar.val_and, hp1Val]
  rw [u64_count_ones_eq_maskIndices_len hcnt, maskIndices_length_eq_bitsBelow, hbelowVal]
  simp only [bitsBelow]
  have hsplit : List.range 64 = List.range i.val ++ (List.range (64 - i.val)).map (i.val + ·) :=
    (congrArg List.range (show (64 : Nat) = i.val + (64 - i.val) by omega)).trans
      (@List.range_add i.val (64 - i.val))
  rw [hsplit, List.filter_append, List.length_append]
  have hleft : (List.range i.val).filter (fun x => (mask.val &&& (2 ^ i.val - 1)).testBit x) =
      (List.range i.val).filter (fun x => mask.val.testBit x) := by
    apply List.filter_congr
    intro x hx
    have hxi : x < i.val := List.mem_range.mp hx
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hxi, Bool.and_true]
  have hright : ((List.range (64 - i.val)).map (i.val + ·)).filter
      (fun x => (mask.val &&& (2 ^ i.val - 1)).testBit x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    have hnot : ¬ (i.val + y < i.val) := by omega
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false hnot, Bool.and_false]
    decide
  rw [hleft, hright, List.length_nil, Nat.add_zero]

theorem u64_testBit_not {x : U64} {j : Nat} (hj : j < 64) :
    (~~~x).val.testBit j = !(x.val.testBit j) := by
  have hbv : (~~~x).bv = ~~~x.bv := rfl
  change (~~~x).bv.getLsbD j = !(x.bv.getLsbD j)
  rw [hbv, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and]

theorem u64_and_not_zero_subset {m p : U64} (h : (m &&& ~~~p) = 0#u64) :
    ∀ i, i < 64 → m.val.testBit i = true → p.val.testBit i = true := by
  intro i hi hmi
  have h0 : (m &&& ~~~p).val.testBit i = false := by rw [h]; simp
  rw [UScalar.val_and, Nat.testBit_and, u64_testBit_not hi, hmi, Bool.true_and, Bool.not_eq_false'] at h0
  exact h0

theorem u64_shiftRight_u32_val {m r : U64} {k : U32}
    (hk : k.val < 64) (h : lift (U64.wrapping_shr m k) = ok r) :
    r.val = m.val >>> k.val := by
  rw [← Result.ok_injective h]
  change (U64.wrapping_shr m k).bv.toNat = _
  rw [U64.wrapping_shr_bv_eq, Nat.mod_eq_of_lt hk]
  rfl

theorem u64_shiftRight_i32_one_val {m r : U64}
    (h : lift (UScalar.wrapping_shr_IScalar m 1#i32) = ok r) :
    r.val = m.val >>> 1 := by
  rw [← Result.ok_injective h]
  change (UScalar.wrapping_shr_IScalar m 1#i32).bv.toNat = _
  rw [UScalar.wrapping_shr_IScalar_bv_eq]
  rfl

theorem u64_and_one_val (m : U64) :
    ((m &&& 1#u64) != 0#u64) = true ↔ m.val % 2 = 1 := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    have hval : (m &&& 1#u64).val ≠ 0 := fun h0 => hne (UScalar.eq_of_val_eq h0)
    rw [UScalar.val_and] at hval
    change m.val &&& 1 ≠ 0 at hval
    rw [Nat.and_one_is_mod] at hval
    omega
  · intro hodd h0
    have := congrArg UScalar.val h0
    rw [UScalar.val_and] at this
    change m.val &&& 1 = 0 at this
    rw [Nat.and_one_is_mod] at this
    omega

/-! ### 2. `CEnv.sparseWindow` and `sparse_window_frame` -/

/-- A pruned slice of `σ` over `[base, base + width)`, keeping only indices in `indices`. -/
def _root_.Layered.Nbe.CEnv.sparseWindow (σ : CEnv) (indices : List Nat) (base width : Nat) : CEnv :=
  .mk σ.substOpt ((List.range width).map fun i => if base + i ∈ indices then σ.cell (base + i) else none)

theorem _root_.Layered.Nbe.CEnv.sparseWindow_length (σ : CEnv) (indices : List Nat) (base width : Nat) :
    (σ.sparseWindow indices base width).cells.length = width := by
  simp [CEnv.sparseWindow, CEnv.cells]

theorem _root_.Layered.Nbe.CEnv.sparseWindow_get {σ : CEnv} {indices : List Nat} {base width i : Nat} (hi : i < width) :
    (σ.sparseWindow indices base width).cells[i]? =
      some (if base + i ∈ indices then σ.cell (base + i) else none) := by
  simp [CEnv.sparseWindow, CEnv.cells, hi]

theorem _root_.Layered.Nbe.CEnv.sparseWindow_cell {σ : CEnv} {indices : List Nat} {base width i : Nat} :
    (σ.sparseWindow indices base width).cell i =
      if i < width ∧ base + i ∈ indices then σ.cell (base + i) else none := by
  by_cases hi : i < width
  · simp only [CEnv.cell, CEnv.sparseWindow_get hi, Option.join_some, hi, true_and]
  · have hnone : (σ.sparseWindow indices base width).cells[i]? = none :=
      List.getElem?_eq_none (by rw [CEnv.sparseWindow_length]; omega)
    simp [CEnv.cell, hnone, hi]

theorem _root_.Layered.Nbe.CEnv.sparseWindow_append (σ : CEnv) (indices : List Nat) (base left right : Nat) :
    (σ.sparseWindow indices base left).cells ++ (σ.sparseWindow indices (base + left) right).cells =
      (σ.sparseWindow indices base (left + right)).cells := by
  apply List.ext_getElem
  · simp [CEnv.sparseWindow_length]
  · intro i hi1 hi2
    have hi : i < left + right := by simpa [CEnv.sparseWindow_length] using hi2
    by_cases hlt : i < left
    · have h1 := CEnv.sparseWindow_get (σ := σ) (indices := indices) (base := base) (width := left) hlt
      have h2 := CEnv.sparseWindow_get (σ := σ) (indices := indices) (base := base) (width := left + right) hi
      have hL : ((σ.sparseWindow indices base left).cells ++
          (σ.sparseWindow indices (base + left) right).cells)[i]? =
          (σ.sparseWindow indices base (left + right)).cells[i]? := by
        rw [List.getElem?_append_left (by rw [CEnv.sparseWindow_length]; exact hlt), h1, h2]
      exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using hL)
    · have hr : i - left < right := by omega
      have h1 := CEnv.sparseWindow_get (σ := σ) (indices := indices) (base := base + left) (width := right) hr
      have h2 := CEnv.sparseWindow_get (σ := σ) (indices := indices) (base := base) (width := left + right) hi
      have hR : ((σ.sparseWindow indices base left).cells ++
          (σ.sparseWindow indices (base + left) right).cells)[i]? =
          (σ.sparseWindow indices base (left + right)).cells[i]? := by
        rw [List.getElem?_append_right (by rw [CEnv.sparseWindow_length]; omega),
          CEnv.sparseWindow_length, h1, h2, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_lt hlt)]
      exact Option.some.inj (by simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using hR)

/-- Variant of `sparse_window_frame` taking value readings directly instead of a `source` env handle. -/
theorem sparse_window_frame_vals {R R' : Rd} {target : nbe.EnvId} {σ : CEnv}
    {indices : List Nat} {base width tail : Nat} {node : Rd.EnvCore} {fr : FrameRegion}
    (hx : StoreExtends R R')
    (hnd : R'.envAt target = some node)
    (hframed : node.frame_start ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord node.frame_start = false)
    (hreg : node.region = fr)
    (hsub : R'.SubstOptReads node.subst σ.substOpt)
    (hlen : node.len.val = width + tail)
    (hbits : ∀ i, i < width → (fr.mask.val.testBit i = true ↔ base + i ∈ indices))
    (hcap : ∀ i, i < width → fr.mask.val.testBit i = true →
      ∃ v a, frameValue R'.s fr i = some v ∧ σ.cell (base + i) = some a ∧ ReadsVal R v a)
    (hlast : tail = 0 → width ≤ 64 ∧ fr.mask.val < 2 ^ width)
    (hcont : 0 < tail → 64 ≤ width ∧ EnvRep R' node.parent (σ.sparseWindow indices (base + width) tail)) :
    EnvRep R' target (σ.sparseWindow indices base (width + tail)) := by
  let cells := (σ.sparseWindow indices base width).cells
  have hclen : cells.length = width := CEnv.sparseWindow_length _ _ _ _
  have hholes : ∀ i, i < cells.length → (cells[i]? = some none ↔ fr.mask.val.testBit i = false) := by
    intro i hi
    rw [hclen] at hi
    rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi]
    by_cases hsel : base + i ∈ indices
    · have hbit := (hbits i hi).mpr hsel
      obtain ⟨v, a, _, hσc, _⟩ := hcap i hi hbit
      simp only [hsel, ↓reduceIte, hσc, Option.some.injEq, reduceCtorEq, hbit, Bool.true_eq_false]
    · have hbit : fr.mask.val.testBit i = false :=
        Bool.eq_false_iff.mpr (fun ht => hsel ((hbits i hi).mp ht))
      simp only [hsel, ↓reduceIte, hbit]
  have havail : ∀ i a, cells[i]? = some (some a) → (frameValue R'.s fr i).isSome := by
    intro i a hp
    have hi : i < width := by rw [← hclen]; exact (List.getElem?_eq_some_iff.mp hp).1
    have hsel : base + i ∈ indices := by
      rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi] at hp
      split at hp
      · assumption
      · cases hp
    obtain ⟨v, _, hst, _, _⟩ := hcap i hi ((hbits i hi).mpr hsel)
    exact Option.isSome_iff_exists.mpr ⟨v, hst⟩
  have hvals : ∀ i a, cells[i]? = some (some a) → ∀ v, frameValue R'.s fr i = some v → ReadsVal R' v a := by
    intro i a hp v hst
    have hi : i < width := by rw [← hclen]; exact (List.getElem?_eq_some_iff.mp hp).1
    rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi] at hp
    split at hp
    · rename_i hsel
      obtain ⟨v0, b, hst0, hσc, hrb⟩ := hcap i hi ((hbits i hi).mpr hsel)
      cases hst.symm.trans hst0
      cases (Option.some.inj hp).symm.trans hσc
      exact hrb.mono hx
    · cases hp
  by_cases hempty : tail = 0
  · subst hempty
    simp only [Nat.add_zero]
    change EnvRep R' target (.mk σ.substOpt cells)
    have hterm := hlast rfl
    exact Reads.frame hnd hframed hnotDense hreg (by simpa only [hlen, Nat.add_zero] using hterm.2)
      hsub (by simpa only [hlen, Nat.add_zero] using hclen) hholes havail hvals
      (by simpa only [hlen, Nat.add_zero] using hterm.1)
  · have hpos : 0 < tail := by omega
    obtain ⟨hwide, hpar⟩ := hcont hpos
    have hch := Reads.chain hnd hframed hnotDense hreg hwide hsub hpar
      (by simp; exact hpos) hclen
      (by simp; exact hlen) hholes havail hvals
    change EnvRep R' target (.mk σ.substOpt
      ((σ.sparseWindow indices base width).cells ++ (σ.sparseWindow indices (base + width) tail).cells)) at hch
    rw [CEnv.sparseWindow_append] at hch
    exact hch

/-- A packed non-dense frame node represents `σ.sparseWindow indices base (width + tail)`. -/
theorem sparse_window_frame {R R' : Rd} {source target : nbe.EnvId} {σ : CEnv}
    {indices : List Nat} {base width tail : Nat} {node : Rd.EnvCore} {fr : FrameRegion}
    (hsrc : EnvRep R source σ) (hx : StoreExtends R R')
    (hnd : R'.envAt target = some node)
    (hframed : node.frame_start ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord node.frame_start = false)
    (hreg : node.region = fr)
    (hsub : R'.SubstOptReads node.subst σ.substOpt)
    (hlen : node.len.val = width + tail)
    (hbits : ∀ i, i < width → (fr.mask.val.testBit i = true ↔ base + i ∈ indices))
    (hcap : ∀ i, i < width → fr.mask.val.testBit i = true →
      ∃ v, frameValue R'.s fr i = some v ∧ EnvHasCell R source (base + i) v)
    (hlast : tail = 0 → width ≤ 64 ∧ fr.mask.val < 2 ^ width)
    (hcont : 0 < tail → 64 ≤ width ∧ EnvRep R' node.parent (σ.sparseWindow indices (base + width) tail)) :
    EnvRep R' target (σ.sparseWindow indices base (width + tail)) := by
  let cells := (σ.sparseWindow indices base width).cells
  have hclen : cells.length = width := CEnv.sparseWindow_length _ _ _ _
  have hholes : ∀ i, i < cells.length → (cells[i]? = some none ↔ fr.mask.val.testBit i = false) := by
    intro i hi
    rw [hclen] at hi
    rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi]
    by_cases hsel : base + i ∈ indices
    · have hbit := (hbits i hi).mpr hsel
      obtain ⟨v, _, hcell⟩ := hcap i hi hbit
      obtain ⟨a, hσc, _⟩ := hcell.reads hsrc
      simp only [hsel, ↓reduceIte, hσc, Option.some.injEq, reduceCtorEq, hbit, Bool.true_eq_false]
    · have hbit : fr.mask.val.testBit i = false :=
        Bool.eq_false_iff.mpr (fun ht => hsel ((hbits i hi).mp ht))
      simp only [hsel, ↓reduceIte, hbit]
  have havail : ∀ i a, cells[i]? = some (some a) → (frameValue R'.s fr i).isSome := by
    intro i a hp
    have hi : i < width := by rw [← hclen]; exact (List.getElem?_eq_some_iff.mp hp).1
    have hsel : base + i ∈ indices := by
      rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi] at hp
      split at hp
      · assumption
      · cases hp
    obtain ⟨v, hst, _⟩ := hcap i hi ((hbits i hi).mpr hsel)
    exact Option.isSome_iff_exists.mpr ⟨v, hst⟩
  have hvals : ∀ i a, cells[i]? = some (some a) → ∀ v, frameValue R'.s fr i = some v → ReadsVal R' v a := by
    intro i a hp v hst
    have hi : i < width := by rw [← hclen]; exact (List.getElem?_eq_some_iff.mp hp).1
    rw [show cells[i]? = some (if base + i ∈ indices then σ.cell (base + i) else none) from CEnv.sparseWindow_get hi] at hp
    split at hp
    · rename_i hsel
      obtain ⟨v0, hst0, hcell⟩ := hcap i hi ((hbits i hi).mpr hsel)
      cases hst.symm.trans hst0
      obtain ⟨b, hσc, hrb⟩ := hcell.reads hsrc
      cases (Option.some.inj hp).symm.trans hσc
      exact hrb.mono hx
    · cases hp
  by_cases hempty : tail = 0
  · subst hempty
    simp only [Nat.add_zero]
    change EnvRep R' target (.mk σ.substOpt cells)
    have hterm := hlast rfl
    exact Reads.frame hnd hframed hnotDense hreg (by simpa only [hlen, Nat.add_zero] using hterm.2)
      hsub (by simpa only [hlen, Nat.add_zero] using hclen) hholes havail hvals
      (by simpa only [hlen, Nat.add_zero] using hterm.1)
  · have hpos : 0 < tail := by omega
    obtain ⟨hwide, hpar⟩ := hcont hpos
    have hch := Reads.chain hnd hframed hnotDense hreg hwide hsub hpar
      (by simp; exact hpos) hclen
      (by simp; exact hlen) hholes havail hvals
    change EnvRep R' target (.mk σ.substOpt
      ((σ.sparseWindow indices base width).cells ++ (σ.sparseWindow indices (base + width) tail).cells)) at hch
    rw [CEnv.sparseWindow_append] at hch
    exact hch

/-! ### 3. `intern_frame_spec` -/

private theorem vec_index_usize_eq_k {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · cases Result.ok_injective h; assumption

theorem vec_index_range_eq_k {α : Type} {v : alloc.vec.Vec α} {s e : Usize} {sl : Slice α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v { start := s, «end» := e } = ok sl) :
    s.val ≤ e.val ∧ e.val ≤ v.val.length ∧
    sl.val.length = e.val - s.val ∧
    ∀ (k : Nat) (hk : k < sl.val.length), v.val[s.val + k]? = some (sl.val[k]'hk) := by
  obtain ⟨hle1, hle2, hsl⟩ := vec_index_range_spec h
  have hlen : sl.val.length = e.val - s.val := by
    rw [hsl, List.length_take, List.length_drop]; omega
  refine ⟨hle1, hle2, hlen, fun k hk => ?_⟩
  have hlt : s.val + k < v.val.length := by omega
  rw [List.getElem?_eq_getElem hlt]
  congr 1
  have hk' : k < ((v.val.drop s.val).take (e.val - s.val)).length := by rw [← hsl]; exact hk
  have heq : sl.val[k]'hk = ((v.val.drop s.val).take (e.val - s.val))[k]'hk' := by
    congr 1
  rw [heq, List.getElem_take, List.getElem_drop]

theorem env_node_sparse_frame_start_spec {n : nbe.EnvNode} {s : U32}
    (h : nbe.EnvNode.frame_start n = ok s)
    (hfs : frameWord n.link ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord (frameWord n.link) = false) :
    s = frameWord n.link := by
  unfold nbe.EnvNode.frame_start at h
  rw [env_link_mask_val, bind_ok] at h
  cases Result.ok_injective h
  have hge : ¬ n.link.val < 2 ^ 30 := fun hlt => hfs (frameWord_of_lt hlt)
  have hnd0 : (n.link &&& DENSE_FRAME_MASK) = 0#u32 := by
    by_contra hne
    unfold frameWord at hnotDense
    simp only [hge, hne, ↓reduceIte, ne_eq, not_false_eq_true] at hnotDense
    have hneNone : DENSE_FRAME_MASK ||| (n.link &&& 0x3fffffff#u32) ≠ nbe.NONE := by
      intro heq
      have hnone : nbe.NONE = 4294967295#u32 := by unfold nbe.NONE; decide
      rw [hnone] at heq
      have h30 := congrArg (fun x : U32 => x.bv.getLsbD 30) heq
      simp [DENSE_FRAME_MASK] at h30
    have hbit : (DENSE_FRAME_MASK ||| (n.link &&& 0x3fffffff#u32)) &&& DENSE_FRAME_MASK ≠ 0#u32 := by
      intro hz
      have h31 := congrArg (fun x : U32 => x.bv.getLsbD 31) hz
      simp [DENSE_FRAME_MASK] at h31
    have htrue : isDenseFrameWord (DENSE_FRAME_MASK ||| (n.link &&& 0x3fffffff#u32)) = true := by
      simp [isDenseFrameWord, bne_iff_ne.mpr hneNone, bne_iff_ne.mpr hbit]
    rw [htrue] at hnotDense; cases hnotDense
  unfold frameWord
  simp only [hge, hnd0, ↓reduceIte, ne_eq, not_true_eq_false]

private theorem frameWord_env_pruned : frameWord 1073741824#u32 = 0#u32 := by
  unfold frameWord
  have hge : ¬ (1073741824#u32).val < 2 ^ 30 := by decide
  have hnd : (1073741824#u32 &&& DENSE_FRAME_MASK) = 0#u32 := by
    unfold DENSE_FRAME_MASK; decide
  simp only [hge, hnd, ↓reduceIte, ne_eq, not_true_eq_false]
  decide

theorem frameWord_sparse_or {start : U32} (hlt : start.val < 2 ^ 30) :
    frameWord (start ||| 1073741824#u32) = start := by
  have hge : ¬ (start ||| 1073741824#u32).val < 2 ^ 30 := by
    intro hlt'
    have h30 := Nat.testBit_lt_two_pow hlt'
    rw [UScalar.val_or, Nat.testBit_or] at h30
    have h1 : (1073741824 : Nat).testBit 30 = true := by decide
    change (start.val.testBit 30 || (1073741824 : Nat).testBit 30) = false at h30
    rw [h1, Bool.or_true] at h30; cases h30
  have hnd : ((start ||| 1073741824#u32) &&& DENSE_FRAME_MASK) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro k
    rw [UScalar.val_and, UScalar.val_or, Nat.testBit_and, Nat.testBit_or]
    change ((start.val.testBit k || (1073741824 : Nat).testBit k) && DENSE_FRAME_MASK.val.testBit k) =
      (0 : Nat).testBit k
    rw [Nat.zero_testBit]
    by_cases hk : k = 31
    · subst hk
      have hs : start.val.testBit 31 = false := Nat.testBit_lt_two_pow (by omega)
      have hp : (1073741824 : Nat).testBit 31 = false := by decide
      rw [hs, hp]; rfl
    · have hd : DENSE_FRAME_MASK.val.testBit k = false := by
        have : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
        rw [this, Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]
      rw [hd, Bool.and_false]
  unfold frameWord
  simp only [hge, hnd, ↓reduceIte, ne_eq, not_true_eq_false]
  apply UScalar.eq_of_val_eq
  apply Nat.eq_of_testBit_eq
  intro k
  rw [UScalar.val_and, UScalar.val_or, Nat.testBit_and, Nat.testBit_or]
  change ((start.val.testBit k || (1073741824 : Nat).testBit k) && (1073741823 : Nat).testBit k) =
    start.val.testBit k
  by_cases hk : k < 30
  · have hm : (1073741823 : Nat).testBit k = true := by
      have : (1073741823 : Nat) = 2 ^ 30 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
    have hp : (1073741824 : Nat).testBit k = false := by
      have : (1073741824 : Nat) = 2 ^ 30 := by decide
      rw [this, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
    rw [hp, hm, Bool.or_false, Bool.and_true]
  · have hm : (1073741823 : Nat).testBit k = false := by
      have : (1073741823 : Nat) = 2 ^ 30 - 1 := by decide
      rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hk
    have hs : start.val.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
    rw [hm, hs, Bool.and_false]

theorem maskIndices_pow2 {i : Nat} (hi : i < 64) :
    maskIndices 64 (2 ^ i) = [i] := by
  have haux : ∀ n, n ≤ 64 →
      (List.range n).filter (fun k => (2 ^ i).testBit k) = if i < n then [i] else [] := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, ih (by omega), List.filter_cons, List.filter_nil]
      rw [Nat.testBit_two_pow]
      by_cases hik : i = k
      · subst hik
        simp
      · by_cases hlt : i < k
        · have hne : ¬ (i = k) := hik
          have hlt' : i < k + 1 := by omega
          simp [hlt, hlt', hne]
        · have hlt' : ¬ (i < k + 1) := by omega
          have hne : ¬ (i = k) := hik
          simp [hlt, hlt', hne]
  simpa [maskIndices, hi] using haux 64 (Nat.le_refl 64)

private theorem u64_eq_pow2_of_maskIndices_singleton {m : U64} {idx : Nat}
    (h : maskIndices 64 m.val = [idx]) :
    idx < 64 ∧ m.val = 2 ^ idx := by
  have hmem : idx ∈ maskIndices 64 m.val := by rw [h]; exact List.mem_cons_self
  obtain ⟨hidx64, hbit⟩ := maskIndices_mem.mp hmem
  refine ⟨hidx64, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_two_pow]
  by_cases hk : k = idx
  · subst hk; simp [hbit]
  · simp only [Ne.symm hk, decide_false]
    by_cases hk64 : k < 64
    · by_contra hne
      have ht : m.val.testBit k = true := by cases htb : m.val.testBit k <;> simp_all
      have hkMem : k ∈ maskIndices 64 m.val := maskIndices_mem.mpr ⟨hk64, ht⟩
      rw [h] at hkMem
      exact hk (List.mem_singleton.mp hkMem)
    · exact Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le m.hBounds (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk64)))

theorem u64_isPowerOfTwo_iff_len_one {m : U64} :
    m.val.isPowerOfTwo ↔ (maskIndices 64 m.val).length = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    have hi64 : i < 64 := by
      by_contra hge
      have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
      have hb : m.val < 2 ^ 64 := m.hBounds
      omega
    rw [hi, maskIndices_pow2 hi64]; rfl
  · intro hlen
    match hm : maskIndices 64 m.val with
    | [idx] =>
      obtain ⟨_, heq⟩ := u64_eq_pow2_of_maskIndices_singleton hm
      exact ⟨idx, heq⟩
    | [] => simp [hm] at hlen
    | _ :: _ :: _ => simp [hm] at hlen

theorem u64_is_power_of_two_eq {m : U64} {b : Bool}
    (h : core.num.U64.is_power_of_two m = ok b) :
    (b = true) ↔ m.val.isPowerOfTwo := by
  have hsp := core.num.U64.is_power_of_two.spec m
  rw [h, WP.spec_ok] at hsp
  exact Iff.of_eq hsp

private theorem intern_frame_one_match {envs : alloc.vec.Vec nbe.EnvNode} {subst : U32} {m : U64}
    {v : nbe.V} {f : nbe.EnvId}
    (h : nbe.Engine.intern_frame_one_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
      (envs, subst, m, v) f = ok true) :
    ∃ fnd, envs.val[f.val]? = some fnd ∧ fnd.subst = subst ∧ fnd.presence = m ∧ fnd.value = v := by
  unfold nbe.Engine.intern_frame_one_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call at h
  simp only [lift, bind_ok] at h
  obtain ⟨fnd, hfnd, h⟩ := bind_eq_ok h
  have hget := vec_index_usize_eq_k hfnd
  rw [cast_u32_usize_val] at hget
  split at h
  · rename_i hsubEq
    split at h
    · rename_i hmEq
      unfold nbe.V.Insts.CoreCmpPartialEqV.eq at h
      have hvEq : fnd.value = v := by
        simpa [beq_iff_eq] using Result.ok_injective h
      exact ⟨fnd, hget, hsubEq, hmEq, hvEq⟩
    · cases Result.ok_injective h
  · cases Result.ok_injective h

private theorem intern_frame_match {envs : alloc.vec.Vec nbe.EnvNode} {subst : U32} {m : U64}
    {fv : alloc.vec.Vec nbe.V} {captured : Slice nbe.V} {f : nbe.EnvId}
    (h : nbe.Engine.intern_frame_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
      (envs, subst, m, fv, captured) f = ok true) :
    ∃ fnd start, envs.val[f.val]? = some fnd ∧ nbe.EnvNode.frame_start fnd = ok start ∧
      fnd.subst = subst ∧ fnd.presence = m ∧
      ∀ (k : Nat) (hk : k < captured.val.length),
        fv.val[start.val + k]? = some (captured.val[k]'hk) := by
  unfold nbe.Engine.intern_frame_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call at h
  simp only [lift, bind_ok] at h
  obtain ⟨fnd, hfnd, h⟩ := bind_eq_ok h
  have hget := vec_index_usize_eq_k hfnd
  rw [cast_u32_usize_val] at hget
  obtain ⟨start, hstart, h⟩ := bind_eq_ok h
  split at h
  · rename_i hsubEq
    split at h
    · rename_i hmEq
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      have hs1Eq : s1.val = captured.val := slice_v_eq_true h
      obtain ⟨_, _, _, hsliceAt⟩ := vec_index_range_eq_k hs1
      refine ⟨fnd, start, hget, hstart, hsubEq, hmEq, fun k hk => ?_⟩
      have hk1 : k < s1.val.length := hs1Eq ▸ hk
      have hat := hsliceAt k hk1
      rw [cast_u32_usize_val] at hat
      simpa [hs1Eq] using hat
    · cases Result.ok_injective h
  · cases Result.ok_injective h

private theorem vec_push_val_k {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

theorem frame_id_not_dense {n : Usize} {start : U32} (h : nbe.frame_id n = ok start) :
    start.val = n.val ∧ start ≠ nbe.NONE ∧ isDenseFrameWord start = false := by
  obtain ⟨hval, hlt⟩ := frame_id_spec h
  have hdm : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
  have hnone : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
  have hne : start ≠ nbe.NONE := fun heq => by
    have := congrArg UScalar.val heq; omega
  have hand0 : (start &&& DENSE_FRAME_MASK) = 0#u32 := by
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq
    intro k
    rw [UScalar.val_and, Nat.testBit_and]
    change (start.val.testBit k && DENSE_FRAME_MASK.val.testBit k) = (0 : Nat).testBit k
    rw [Nat.zero_testBit]
    by_cases hk : k = 31
    · subst hk
      rw [Nat.testBit_lt_two_pow (by omega : start.val < 2 ^ 31), Bool.false_and]
    · have hd : DENSE_FRAME_MASK.val.testBit k = false := by
        rw [hdm, Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]
      rw [hd, Bool.and_false]
  refine ⟨hval, hne, ?_⟩
  simp [isDenseFrameWord, hand0]

private abbrev FrameIndex := nbe.env_index.IdIndex nbe.EnvId
private abbrev ActiveFrame := Option nbe.region.RegionFrame

/-- Probing may rebuild one index. Insertion adds at most the new frame. -/
private structure FrameChange (en : nbe.Engine) (ei : FrameIndex) (region : ActiveFrame)
    (fresh : nbe.EnvId → Prop) : Prop where
  ready : IdIndexReady ei
  base : ∀ i, EnvIndexHas ei i → EnvIndexHas en.s.frame_ids i ∨ fresh i
  edit : ScratchEdit en.region region (fun t u =>
    ei = en.s.frame_ids ∧ u = { t with frame_ids := u.frame_ids } ∧ IdIndexReady u.frame_ids ∧
    ∀ i, EnvIndexHas u.frame_ids i → EnvIndexHas t.frame_ids i ∨ fresh i)

private theorem FrameChange.intern {W G G' ctx en} {en' : nbe.Engine} {fresh}
    (c : FrameChange en en'.s.frame_ids en'.region fresh)
    (before : InternState W G ctx en) (hx : StoreExtends (EngineRd en) (EngineRd en'))
    (hg : GhostExtends G G' (EngineRd en)) (env : en'.env = en.env)
    (valid : ∀ i, fresh i → FrameEntry G' (EngineRd en') i) : InternState W G' ctx en' := by
  apply before.update hx hg env c.edit
  rintro t u ⟨_, shape, ready, entries⟩ mark old
  rw [shape]
  exact { old with ready := { old.ready with frame_ids := ready }, frameIds := fun i hit =>
    (entries i hit).elim (old.frameIds i) (valid i) }

private def FrameVacant (ei : FrameIndex) (region : ActiveFrame) (slot : Usize) : Prop :=
  match region with
  | none => ei.slots.val[slot.val]? = some 0#u32
  | some f => f.scratch.frame_ids.slots.val[slot.val]? = some 0#u32

/-- A read-only base hit returns the original engine. A destructive probe
can only rearrange the selected index, and preserves every surviving key. -/
private theorem select_frame {W G Δ} {en : nbe.Engine} {T U A : Type}
    (hinv : Inv W G Δ en) (hash : U32)
    (matchesFrame : core.ops.function.Fn T nbe.EnvId Bool)
    (hashOf : core.ops.function.Fn U nbe.EnvId U32) (key : T) (source : U)
    (check : Usize → Result Bool) (pack : FrameIndex → ActiveFrame → table.Probe nbe.EnvId → A)
    {action}
    (sel : (if en.region.isSome then do
          let (o, back) ← core.option.Option.as_mut en.region
          let (active, put) ← core.option.Option.expect0Mut1T0 o (toStr "active region")
          let old ← check active.vals_mark
          let first ←
            if old then do
              let hit ← nbe.env_index.IdIndex.get envIdCodec.inst matchesFrame en.s.frame_ids hash key
              match hit with
              | none => ok (Sum.inl ())
              | some x => ok (Sum.inr (x, { en with region := back (put active) }))
            else ok (Sum.inl ())
          match first with
          | .inl _ =>
            let (p, ei) ← nbe.env_index.IdIndex.probe envIdCodec.inst matchesFrame hashOf
              active.scratch.frame_ids hash key source
            let region := back (put { active with scratch := { active.scratch with frame_ids := ei } })
            ok (Sum.inl (pack en.s.frame_ids region p))
          | .inr hit => ok (Sum.inr hit)
        else do
          let (p, ei) ← nbe.env_index.IdIndex.probe envIdCodec.inst matchesFrame hashOf
            en.s.frame_ids hash key source
          ok (Sum.inl (pack ei en.region p))) = ok action) :
    (∃ x, action = Sum.inr (x, en) ∧ FrameEntry G (EngineRd en) x ∧ matchesFrame.call key x = ok true) ∨
    ∃ ei region p, action = Sum.inl (pack ei region p) ∧
      FrameChange en ei region (fun _ => False) ∧
      (match p with
       | table.Probe.Found x => FrameEntry G (EngineRd en) x ∧ matchesFrame.call key x = ok true
       | .Vacant slot => FrameVacant ei region slot) := by
  cases mode : en.region with
  | none =>
    rw [mode] at sel
    obtain ⟨⟨p, ei⟩, searched, sel⟩ := bind_eq_ok sel
    cases Result.ok_injective sel
    obtain ⟨ready, sub, result⟩ := id_index_probe_spec envIdCodec _ _ hinv.clearable.frame_ids searched
    refine .inr ⟨ei, none, p, rfl, ⟨ready, fun i hit => .inl (sub i hit), by rw [mode]; rfl⟩, ?_⟩
    cases p with
    | Found x => exact ⟨hinv.cache.keyEnv.frameIds x (sub x result.1), result.2⟩
    | Vacant => exact result
  | some a =>
    rw [mode] at sel
    obtain ⟨_, borrow, sel⟩ := bind_eq_ok sel
    cases Result.ok_injective borrow
    obtain ⟨_, unwrap, sel⟩ := bind_eq_ok sel
    cases Result.ok_injective unwrap
    obtain ⟨_, _, sel⟩ := bind_eq_ok sel
    obtain ⟨first, base, sel⟩ := bind_eq_ok sel
    cases first with
    | inr hit =>
      split at base
      · obtain ⟨o, read, base⟩ := bind_eq_ok base
        cases o with
        | none => cases Result.ok_injective base
        | some x =>
          cases Result.ok_injective base
          cases Result.ok_injective sel
          obtain ⟨mem, eq⟩ := id_index_get_spec envIdCodec _ read
          refine .inl ⟨x, ?_, hinv.cache.keyEnv.frameIds x mem, eq⟩
          have restore : { en with region := some a } = en := by rw [← mode]
          exact congrArg (fun e => Sum.inr (x, e)) restore
      · cases Result.ok_injective base
    | inl _ =>
      obtain ⟨⟨p, ei⟩, searched, sel⟩ := bind_eq_ok sel
      cases Result.ok_injective sel
      have initial := hinv.intern a mode
      obtain ⟨ready, sub, result⟩ := id_index_probe_spec envIdCodec _ _ initial.ready.frame_ids searched
      refine .inr ⟨_, _, p, rfl, ⟨hinv.clearable.frame_ids, fun _ mem => .inl mem, ?_⟩, ?_⟩
      · rw [mode]
        exact ⟨_, rfl, rfl, rfl, ready, fun i hit => .inl (sub i hit)⟩
      · cases p with
        | Found x => exact ⟨initial.frameIds x (sub x result.1), result.2⟩
        | Vacant => exact result

private theorem frame_insert {en : nbe.Engine} {ei : FrameIndex} {region : ActiveFrame}
    {slot : Usize} {i : nbe.EnvId} (hash : U32) (envs : alloc.vec.Vec nbe.EnvNode)
    (frame_values : alloc.vec.Vec nbe.V) {v out}
    (change : FrameChange en ei region (fun _ => False))
    (vacant : FrameVacant ei region slot) (live : i ≠ 0#u32)
    (h : (if en.region.isSome then do
          let (o, back) ← core.option.Option.as_mut region
          let (active, put) ← core.option.Option.expect0Mut1T0 o (toStr "active region")
          let added ← nbe.env_index.IdIndex.insert_at envIdCodec.inst active.scratch.frame_ids slot hash i
          let r := back (put { active with scratch := { active.scratch with frame_ids := added } })
          ok (i, { en with s := { en.s with envs, frame_values, frame_ids := ei }, region := r })
        else do
          let added ← nbe.env_index.IdIndex.insert_at envIdCodec.inst ei slot hash i
          ok (i, { en with s := { en.s with envs, frame_values, frame_ids := added }, region })) = ok (v, out)) :
    ∃ ei' r, v = i ∧ out = { en with s := { en.s with envs, frame_values, frame_ids := ei' }, region := r } ∧
      FrameChange en ei' r (fun x => x = i) := by
  obtain ⟨ready, base, edit⟩ := change
  cases mode : en.region with
  | none =>
    rw [mode] at h edit
    have eq : region = none := edit
    subst region
    obtain ⟨ei', added, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨valid, entries⟩ := id_index_insert_spec envIdCodec ready vacant live added
    refine ⟨_, _, rfl, rfl, valid, ?_, by rw [mode]; rfl⟩
    exact fun i hit => (entries i hit).imp_left fun mem => (base i mem).resolve_right id
  | some f =>
    rw [mode] at h edit
    obtain ⟨t, rfl, rfl, shape, valid, entries⟩ := edit
    simp only [Option.isSome_some, ↓reduceIte, core.option.Option.as_mut,
      core.option.Option.expect0Mut1T0, bind_ok] at h
    obtain ⟨_, unwrap, h⟩ := bind_eq_ok h
    cases Result.ok_injective unwrap
    obtain ⟨ei', added, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨valid', entries'⟩ := id_index_insert_spec envIdCodec valid vacant live added
    refine ⟨_, _, rfl, rfl, ready, fun _ mem => .inl mem, ?_⟩
    rw [mode]
    refine ⟨_, rfl, rfl, by rw [shape], valid', ?_⟩
    exact fun i hit => (entries' i hit).imp_left fun mem => (entries i mem).resolve_right id

private theorem Inv.frame_ids_probe {W G Δ} {en : nbe.Engine}
    {ei : nbe.env_index.IdIndex nbe.EnvId} (hinv : Inv W G Δ en)
    {region : ActiveFrame} (change : FrameChange en ei region (fun _ => False)) :
    Inv W G Δ { en with s := { en.s with frame_ids := ei }, region } := by
  have hready1 := change.ready
  have hsub1 := fun i hit => (change.base i hit).resolve_right id
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with frame_ids := ei }, region }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hcl' : StoreClearable { en.s with frame_ids := ei } := by
    exact { hinv.clearable with frame_ids := hready1 }
  have hc' : CacheOK W G (EngineRd { en with s := { en.s with frame_ids := ei }, region }) :=
    hinv.cache.of_cache_only hx rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (hinv.cache.constSubstLists.mono hx (fun _ _ h => h)) rfl rfl rfl rfl rfl rfl
      (hinv.cache.keyEnv.mono hx (.refl _ _) (fun _ _ h => h) hsub1 (fun _ _ h => .inl h)
        (fun _ h _ => h) (fun _ _ _ h => h) (fun _ _ h => h))
      (fun hne => let ⟨hr, ho⟩ := hinv.cache.propVal hne; ⟨hr.mono hx, ho⟩)
      (fun u b hlk => let ⟨a, ha, hev⟩ := hinv.cache.props u b hlk; ⟨a, ha.mono hx, hev⟩)
      (fun k u hk => let ⟨e0, ex, σ0, a0, h0, he0, ha0, h1, h2, h3⟩ := hinv.cache.eval k u hk
        ⟨e0, ex, σ0, a0, h0, he0.mono hx, ha0.mono hx, h1, h2, h3⟩)
      (fun k u hk => let ⟨s0, ex, f0, a0, h0, hs0, ha0, h1, h2, h3⟩ := hinv.cache.consts k u hk
        ⟨s0, ex, f0, a0, h0, hx.subst hs0, ha0.mono hx, h1, h2, h3⟩)
  have hinv' : Inv W G Δ { en with s := { en.s with frame_ids := ei }, region } :=
    { intern := change.intern hinv.intern hx (.refl _ _) rfl (fun _ h => h.elim)
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl change.edit.mark
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl'
      localEvalClearable := hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := ⟨fun e0 nd he0 => let ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0; ⟨σ0, hσ0.mono hx⟩, hinv.envsRead.2⟩
      envOrigin := fun e0 σ0 j u hr0 hc0 => by
        obtain ⟨nd0, hnd0, _, _⟩ := hr0.node
        obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
        exact hinv.envOrigin e0 σOld j u hσOld (hc0.back_of_envRep hx hσOld)
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact hinv'

private theorem Inv.append_frame {W G Δ} {en : nbe.Engine} {newNode : nbe.EnvNode}
    {envs1 : alloc.vec.Vec nbe.EnvNode} {values : alloc.vec.Vec nbe.V}
    {ei1 : nbe.env_index.IdIndex nbe.EnvId} {i2 : nbe.EnvId} {oNew : LocalOrigin} {σ : CEnv}
    (hinv : Inv W G Δ en) (henvs1Val : envs1.val = en.s.envs.val ++ [newNode])
    (hroot : newNode.pruned = nbe.ROOT) (hparent : newNode.parent = nbe.ROOT)
    (hfwNe : frameWord newNode.link ≠ nbe.NONE)
    (hi2Len : i2.val = en.s.envs.val.length) (hi2Lt : i2.val < 2 ^ 30)
    (hi2NeNone : i2 ≠ nbe.NONE) {region : ActiveFrame}
    (change : FrameChange en ei1 region (fun x => x = i2)) :
    let en1 := { en with s := { en.s with envs := envs1, frame_values := values, frame_ids := ei1 }, region }
    let G' := G.withEnv i2 oNew
    StoreExtends (EngineRd en) (EngineRd en1) → GhostExtends G G' (EngineRd en) →
    EnvRep (EngineRd en1) i2 σ → FrameEntry G' (EngineRd en1) i2 →
    (∀ j v, EnvHasCell (EngineRd en1) i2 j v → UsableBy oNew (G.handles.val v)) →
    Inv W G' Δ en1 := by
  intro en1 G' hx hg hrepNew hfids hnewOrigin
  have hready2 := change.ready
  have valid : ∀ i, i = i2 → FrameEntry G' (EngineRd en1) i := fun _ eq => eq.symm ▸ hfids
  have allFrames : FrameIdsOK G' (EngineRd en1) := fun i mem =>
    (change.base i mem).elim (fun old => (hinv.cache.keyEnv.frameIds i old).mono hx hg) (valid i)
  have hprunedNew : ∀ (e0 : nbe.EnvId) (raw : nbe.EnvNode), en1.s.envs.val[e0.val]? = some raw →
      en.s.envs.val[e0.val]? = some raw ∨ raw.pruned = nbe.ROOT := by
    intro e0 raw hraw
    change envs1.val[e0.val]? = some raw at hraw
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < en.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw; exact .inl hraw
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_singleton] at hlenR
      have h0 : e0.val - en.s.envs.val.length = 0 := by omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw; exact .inr hroot
  have hcl1 : StoreClearable en1.s := by
    have bound : envs1.val.length ≤ U32.max := by
      rw [henvs1Val, List.length_append, List.length_singleton, ← hi2Len]
      have hmax : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      omega
    exact { hinv.clearable with
      frame_ids := hready2
      envsBound := bound
      initialized := fun hs => ⟨(hinv.clearable.initialized hs).1, by
        change envs1.val ≠ []; simp [henvs1Val]⟩ }
  have hch1 : EnvChainOK (EngineRd en1) := by
    intro e0 nd he0 hfs hlen0
    simp only [Rd.envAt, Option.map_eq_some_iff] at he0
    obtain ⟨raw, hraw, rfl⟩ := he0
    change envs1.val[e0.val]? = some raw at hraw
    rw [henvs1Val] at hraw
    by_cases hlt : e0.val < en.s.envs.val.length
    · rw [List.getElem?_append_left hlt] at hraw
      have he0Old : (EngineRd en).envAt e0 = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
      obtain ⟨bn, hbn, hltB, hbf, hpar⟩ := hinv.cache.envChain e0 _ he0Old hfs hlen0
      refine ⟨bn, hx.envs _ _ hbn, hltB, hbf, ?_⟩
      rcases hpar with ⟨h1, h2⟩ | ⟨pn, hpn, hpf, hltp, hpl, hpb⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨pn, hx.envs _ _ hpn, hpf, hltp, hpl, hpb⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
      have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
      simp only [List.length_singleton] at hlenR
      have h0 : e0.val - en.s.envs.val.length = 0 := by omega
      rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
      subst hraw
      change frameWord newNode.link = nbe.NONE at hfs
      exact absurd hfs hfwNe
  have hkey1 : KeyEnvCacheOK W G' (EngineRd en1) :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := allFrames
      pruned := ⟨fun e0 nd hget hne => by
        rcases hprunedNew e0 nd hget with hold | hp0
        · obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
            hinv.cache.keyEnv.pruned.1 e0 nd hold hne
          exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
            by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩
        · exact absurd hp0 hne,
        fun sl hsl =>
          ⟨(hinv.cache.keyEnv.pruned.2 sl hsl).1,
           fun hpne => by
             obtain ⟨σ0, σ0', pnd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
               (hinv.cache.keyEnv.pruned.2 sl hsl).2 hpne
             exact ⟨σ0, σ0', pnd, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9,
               by rw [hg.envOrigin h1, hg.envOrigin h2]; exact h10⟩⟩⟩
      sparseEnvs := fun s0 vs0 c0 hm0 => by
        obtain ⟨fo, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm0
        have hmapEq : vs0.val.map (fun p => G'.handles.val p.2) =
            vs0.val.map (fun p => G.handles.val p.2) := rfl
        exact ⟨fo, σ0, hx.substOpt h1, h2.mono hx, h3,
          fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
          fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩,
          by rw [hmapEq, hg.envOrigin h2]; exact h6⟩
      sparseKeys := fun k0 e0 htab0 => by
        obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k0 e0 htab0
        exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5,
          by rw [hg.envOrigin h2, hg.envOrigin h3]; exact h6⟩
      sparseFrameParent := fun e0 nd hnd hfs hnotDense hle64 => by
        simp only [Rd.envAt, Option.map_eq_some_iff] at hnd
        obtain ⟨raw, hraw, rfl⟩ := hnd
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < en.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw
          obtain ⟨pn, hpn, hlen0⟩ := hinv.cache.keyEnv.sparseFrameParent e0 _
            (by simp [Rd.envAt, hraw]) hfs hnotDense hle64
          exact ⟨pn, hx.envs _ _ hpn, hlen0⟩
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hraw
          have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_singleton] at hlenR
          have h0 : e0.val - en.s.envs.val.length = 0 := by omega
          rw [h0] at hraw; simp only [List.getElem?_cons_zero, Option.some.injEq] at hraw
          subst hraw
          obtain ⟨rn, hrn, _, hrnLen, _⟩ := hinv.cache.substRoots.1
          rw [show (Rd.EnvCore.ofNode newNode).parent = nbe.ROOT from hparent]
          exact ⟨rn, hx.envs _ _ hrn, hrnLen⟩ }
  have hc' : CacheOK W G' (EngineRd en1) :=
    hinv.cache.of_growth hx hg rfl
      (same_vals_whnf hinv.cache hx hg rfl)
      (same_vals_dom hinv.cache hx hg rfl)
      (same_vals_red hinv.cache hx hg rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono hg (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx hg (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx hg (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono hg (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono hg (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx hg (fun _ h => h)⟩
      hch1 (hinv.cache.substRoots_mono hx hg rfl) rfl hkey1 rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  have henvsRead1 : EnvsReadOK (EngineRd en1) := by
    refine ⟨fun e0 nd he0 => ?_, ?_⟩
    · simp only [Rd.envAt, Option.map_eq_some_iff] at he0
      obtain ⟨raw, hraw, rfl⟩ := he0
      change envs1.val[e0.val]? = some raw at hraw
      rw [henvs1Val] at hraw
      by_cases hlt : e0.val < en.s.envs.val.length
      · rw [List.getElem?_append_left hlt] at hraw
        have hrawAt : (EngineRd en).envAt e0 = some (Rd.EnvCore.ofNode raw) := by simp [Rd.envAt, hraw]
        obtain ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 _ hrawAt
        exact ⟨σ0, hσ0.mono hx⟩
      · have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
        simp only [List.length_append, List.length_singleton] at hlenR
        have heq : e0 = i2 := UScalar.eq_of_val_eq (by omega)
        subst heq; exact ⟨_, hrepNew⟩
    · change envs1.val[nbe.NONE.val]? = none
      rw [henvs1Val]
      have hge : en.s.envs.val.length ≤ nbe.NONE.val :=
        List.getElem?_eq_none_iff.mp hinv.envsRead.2
      have hltNone : en.s.envs.val.length < nbe.NONE.val := by
        have : i2.val ≠ nbe.NONE.val := fun h => hi2NeNone (UScalar.eq_of_val_eq h)
        omega
      exact List.getElem?_eq_none (by simp; omega)
  have henvOrigin1 : EnvOriginOK G' (EngineRd en1) := by
    intro e0 σ0 j u hrep0 hcell0
    obtain ⟨nd0, hnd0, _, _⟩ := hrep0.node
    by_cases heq : e0 = i2
    · subst e0
      rw [show G'.handles.env i2 = oNew by simp [G', Ghost.withEnv]]
      exact hnewOrigin j u hcell0
    · have hndOld : (EngineRd en).envAt e0 = some nd0 := by
        simp only [Rd.envAt, Option.map_eq_some_iff] at hnd0 ⊢
        obtain ⟨raw, hraw, rfl⟩ := hnd0
        change envs1.val[e0.val]? = some raw at hraw
        rw [henvs1Val] at hraw
        by_cases hlt : e0.val < en.s.envs.val.length
        · rw [List.getElem?_append_left hlt] at hraw; exact ⟨raw, hraw, rfl⟩
        · have hlenR := (List.getElem?_eq_some_iff.mp hraw).1
          simp only [List.length_append, List.length_singleton] at hlenR
          exact absurd (UScalar.eq_of_val_eq (by omega)) heq
      obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hndOld
      have hcellOld := hcell0.back_of_envRep hx hσOld
      have hOrigE : G'.handles.env e0 = G.handles.env e0 := hg.envOrigin hσOld
      rw [hOrigE]
      exact hinv.envOrigin e0 σOld j u hσOld hcellOld
  have hinv1 : Inv W G' Δ en1 :=
    { intern := change.intern hinv.intern hx hg rfl valid
      binders := hinv.binders.mono hx hg rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl change.edit.mark
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl1
      localEvalClearable := hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := henvsRead1
      envOrigin := henvOrigin1
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead hg rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx hg rfl
      localHead := localHead_mono hinv.localHead hx hg rfl
      frame := frame_mono hinv.frame hg rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx hg rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx hg rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx hg }
  exact hinv1

/-- Physical data preserved by both the hit and allocation branches of sparse interning. -/
structure PlacedFrame (en en' : nbe.Engine) (G G' : Ghost) (f : nbe.EnvId)
    (node : nbe.EnvNode) (subst : U32) (vs : List nbe.V) : Prop where
  trial : en'.first_trial_env = en.first_trial_env
  substitution : node.subst = subst
  width : node.len = U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros node.presence)
  origin : G'.handles.env f = LocalOrigin.joinList (vs.map G.handles.val)
  storage : FrameStorage (EngineRd en') (Rd.EnvCore.ofNode node) vs

def FrameTarget (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine)
    (foundId : nbe.EnvId) (o : LocalOrigin) (m : U64) (σ : CEnv)
    (subst : U32) (vs : List nbe.V) : Prop :=
    ∃ G' σ' fnd,
      EnginePost W G Δ en en' G' ∧
      EnvRep (EngineRd en') foundId σ' ∧
      en'.s.envs.val[foundId.val]? = some fnd ∧
      frameWord fnd.link ≠ nbe.NONE ∧ isDenseFrameWord (frameWord fnd.link) = false ∧
      fnd.len.val ≤ 64 ∧ fnd.presence = m ∧
      σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
      (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = σ.cell i) ∧
      UsableBy o (G'.handles.env foundId) ∧ PlacedFrame en en' G G' foundId fnd subst vs

private theorem intern_frame_one_found {W G Δ} {en : nbe.Engine} {foundId : nbe.EnvId}
    {subst : U32} {m : U64} {v : nbe.V} {idx : Nat} {σ : CEnv} {o : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hsub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (hmEq : m.val = 2 ^ idx)
    (hcell : ∃ a, σ.cell idx = some a ∧ ReadsVal (EngineRd en) v a)
    (hmaskList : maskIndices 64 m.val = [idx])
    (hcapRef : (LocalOrigin.joinList ([v].map G.handles.val)).Refines o)
    {ei : FrameIndex} {region : ActiveFrame}
    (change : FrameChange en ei region (fun _ => False))
    (entry : FrameEntry G (EngineRd en) foundId)
    (hmatch : nbe.Engine.intern_frame_one_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
      (en.s.envs, subst, m, v) foundId = ok true) :
    let en' := { en with s := { en.s with frame_ids := ei }, region }
    FrameTarget W G Δ en en' foundId o m σ subst [v] := by
  dsimp only
  obtain ⟨fnd, hfndGet, hsubEq, hmEqF, hvEq⟩ := intern_frame_one_match hmatch
  obtain ⟨node, σf, vs, hndAt, hfRep, hfsNe, hnotDense, ⟨hlen64, width⟩, hltPow, hvsLen, hfvVs, hfu⟩ :=
    entry
  have hndEq : node = Rd.EnvCore.ofNode fnd := by
    have : (EngineRd en).envAt foundId = some (Rd.EnvCore.ofNode fnd) := by simp [Rd.envAt, hfndGet]
    rw [this] at hndAt; exact Option.some.inj hndAt.symm
  subst hndEq
  have hvsLen1 : vs.length = 1 := by
    have hlenF : vs.length = (maskIndices 64 fnd.presence.val).length := hvsLen
    rw [hlenF, hmEqF, hmaskList]; rfl
  have hvsEq : vs = [v] := by
    rcases hfvVs with ⟨_, hvs1, _⟩ | ⟨hne1, _⟩
    · rw [hvs1, show (Rd.EnvCore.ofNode fnd).value = fnd.value from rfl, hvEq]
    · exact absurd hvsLen1 hne1
  subst hvsEq
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with frame_ids := ei }, region }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hσfWin : EnvRep (EngineRd en) foundId (σ.sparseWindow [idx] 0 fnd.len.val) := by
    have hsubF : (EngineRd en).SubstOptReads (Rd.EnvCore.ofNode fnd).subst σ.substOpt := by
      change (EngineRd en).SubstOptReads fnd.subst σ.substOpt
      rw [hsubEq]; exact hsub
    refine sparse_window_frame_vals (tail := 0) (.refl _) hndAt hfsNe hnotDense rfl
      hsubF (by simp [Rd.EnvCore.ofNode]) ?_ ?_ (fun _ => ⟨hlen64, hltPow⟩) (fun h0 => False.elim (Nat.lt_irrefl 0 h0))
    · intro i hi
      change fnd.presence.val.testBit i = true ↔ 0 + i ∈ [idx]
      rw [hmEqF, hmEq, Nat.zero_add, Nat.testBit_two_pow, List.mem_singleton]
      simp [eq_comm]
    · intro i hi hbit
      change fnd.presence.val.testBit i = true at hbit
      rw [hmEqF, hmEq, Nat.testBit_two_pow] at hbit
      have hiEq : i = idx := (decide_eq_true_eq.mp hbit).symm
      subst i
      obtain ⟨a0, hσa, hva⟩ := hcell
      refine ⟨v, a0, ?_, by simpa using hσa, hva⟩
      simp [frameValue, Rd.EnvCore.region, Rd.EnvCore.ofNode, hmEqF, hmEq, hvEq]
  have hσfEq : σf = σ.sparseWindow [idx] 0 fnd.len.val := Reads.functional hfRep hσfWin
  subst hσfEq
  have hinv' := hinv.frame_ids_probe change
  refine ⟨G, σ.sparseWindow [idx] 0 fnd.len.val, fnd,
    ⟨hinv', hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      .growth hx (.edit change.edit)
        (tables := by intro f hf _; rw [Region.edited_table change.edit hf]; rfl)⟩,
    hfRep.mono hx, hfndGet, hfsNe, hnotDense, hlen64, hmEqF, rfl, ?_, ?_, (by rw [hfu]; exact hcapRef),
    ⟨rfl, hsubEq, width, hfu, hfvVs⟩⟩
  · refine ⟨rfl, fun i a hc => ?_⟩
    rw [CEnv.sparseWindow_cell] at hc
    split at hc
    · simpa using hc
    · cases hc
  · intro i hi hbit
    have hiEq : i = idx := by
      rw [hmEq, Nat.testBit_two_pow] at hbit; exact (decide_eq_true_eq.mp hbit).symm
    subst i
    have hltLen : idx < fnd.len.val := by
      by_contra hge
      have hltPowM : m.val < 2 ^ fnd.len.val := by rw [← hmEqF]; exact hltPow
      have hfalse := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hltPowM (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
      rw [hbit] at hfalse; cases hfalse
    rw [CEnv.sparseWindow_cell]
    simp [hltLen]

/-- `nbe.Engine.intern_frame_one` interns an inline 1-bit sparse frame representing `σ` masked
by `m = 2 ^ idx`, preserving `Inv`, `FrameIdsOK`, `EnvOriginOK`, and returning a handle usable
wherever `env1` is. -/
theorem intern_frame_one_spec_gen {W G Δ} {en en' : nbe.Engine} {f : nbe.EnvId}
    {subst : U32} {m : U64} {v : nbe.V} {idx : Nat} {σ : CEnv} {o : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hne : 0 < en.s.envs.val.length)
    {scope : Ctx} (hallow : o.Allows scope)
    (hsub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (hiLt : idx < 64) (hmEq : m.val = 2 ^ idx)
    (hcell : ∃ a, σ.cell idx = some a ∧ ReadsVal (EngineRd en) v a)
    (hvUs : UsableBy o (G.handles.val v))
    (h : nbe.Engine.intern_frame_one en subst m v = ok (f, en')) :
    FrameTarget W G Δ en en' f o m σ subst [v] := by
  have hmaskList : maskIndices 64 m.val = [idx] := hmEq ▸ maskIndices_pow2 hiLt
  have hvAllow : (G.handles.val v).Allows scope := hvUs scope hallow
  have hcapRef : (LocalOrigin.joinList ([v].map G.handles.val)).Refines o := by
    apply origin_joinList_refines
    intro o ho
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at ho
    subst ho; exact hvUs
  rw [Region.intern_frame_one_route] at h; unfold nbe.Engine.intern_frame_one_inner at h
  obtain ⟨hash, _, h⟩ := bind_eq_ok h
  obtain ⟨action, sel, h⟩ := bind_eq_ok h
  let matchesFrame := nbe.Engine.intern_frame_one_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
    (en.s.envs, subst, m, v)
  have selected := select_frame hinv hash
    nbe.Engine.intern_frame_one_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool
    nbe.Engine.intern_frame_one_inner.closure_1.Insts.CoreOpsFunctionFnTupleEnvIdU32
    (en.s.envs, subst, m, v) (en.s.envs, en.s.frame_values)
    (fun mark => ok (decide (UScalar.cast .Usize v < mark)))
    (fun ei r p => (ei, r, v, p)) (action := action)
    (by simpa only [Aeneas.Std.bind_assoc, lift, bind_ok, decide_eq_true_eq, envIdCodec] using! sel)
  have found :
      ∀ (ei : FrameIndex) (region : ActiveFrame), FrameChange en ei region (fun _ => False) →
      ∀ x, FrameEntry G (EngineRd en) x → matchesFrame x = ok true →
        FrameTarget W G Δ en { en with s := { en.s with frame_ids := ei }, region } x o m σ subst [v] := by
    intro ei region change x entry eq
    exact intern_frame_one_found hinv hsub hmEq hcell hmaskList hcapRef change entry eq
  rcases selected with ⟨x, rfl, entry, matched⟩ | ⟨ei, region, p, rfl, change, hres⟩
  · cases Result.ok_injective h
    apply found en.s.frame_ids en.region _ _ entry matched
    refine ⟨hinv.clearable.frame_ids, fun _ mem => .inl mem, ?_⟩
    cases mode : en.region with
    | none => rfl
    | some a => exact ⟨_, rfl, rfl, rfl, (hinv.intern a mode).ready.frame_ids, fun _ mem => .inl mem⟩
  cases p with
  | Found foundId =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact found ei region change _ hres.1 hres.2
  | Vacant slot =>
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    let i4 := U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros m)
    rw [env_pruned_val, bind_ok] at h
    obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
    obtain ⟨hi2Val, hi2Lt⟩ := env_id_spec hi2
    have hi2NeNone : i2 ≠ nbe.NONE := fun heq => by
      have : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
      exact (Nat.ne_of_lt (Nat.lt_trans hi2Lt (by decide : 2 ^ 30 < 2 ^ 32 - 1))) ((congrArg UScalar.val heq).trans this)
    obtain ⟨hi4Le64, hmLtPow⟩ := u64_leading_zeros_bound m
    have hi4Le64' : i4.val ≤ 64 := hi4Le64
    let newNode : nbe.EnvNode :=
      { parent := nbe.ROOT, value := v, len := i4, subst := subst,
        link := 1073741824#u32, pruned := nbe.ROOT, presence := m }
    have henvs1Val : envs1.val = en.s.envs.val ++ [newNode] := vec_push_val_k henvs1
    have hfw0 : frameWord newNode.link = 0#u32 := frameWord_env_pruned
    have hfwNe : frameWord newNode.link ≠ nbe.NONE := by rw [hfw0]; unfold nbe.NONE; decide
    have hfwNotDense : isDenseFrameWord (frameWord newNode.link) = false := by
      rw [hfw0]; unfold isDenseFrameWord DENSE_FRAME_MASK nbe.NONE; decide
    have live : i2 ≠ 0#u32 := by
      intro eq
      rw [eq] at hi2Val
      change 0 = en.s.envs.val.length at hi2Val
      exact (Nat.ne_of_lt hne) hi2Val
    obtain ⟨ei1, region1, hf, he, inserted⟩ :=
      frame_insert hash envs1 en.s.frame_values change hres live h
    subst f en'
    let en1 : nbe.Engine := { en with s := { en.s with envs := envs1, frame_ids := ei1 }, region := region1 }
    have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
      { levels := fun _ _ h => h
        vals := fun _ _ h => h
        envs := fun e0 x he0 => by
          simp only [Rd.envAt, Option.map_eq_some_iff] at he0 ⊢
          obtain ⟨raw, hraw, rfl⟩ := he0
          have hlt := (List.getElem?_eq_some_iff.mp hraw).1
          exact ⟨raw, by change envs1.val[e0.val]? = _; rw [henvs1Val, List.getElem?_append_left hlt]; exact hraw, rfl⟩
        spines := fun _ _ h => h
        spine_args := fun _ _ h => h
        frame_values := fun _ _ h => h
        lists := fun _ _ h => h
        nats := fun _ _ h => h
        substs := fun _ _ h => h
        locals := fun _ _ h => h }
    have hi2Len : i2.val = en.s.envs.val.length := by simpa [alloc.vec.Vec.len] using hi2Val
    have hnewGet : en1.s.envs.val[i2.val]? = some newNode := by
      change envs1.val[i2.val]? = some newNode
      rw [henvs1Val, hi2Len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hnewAt : (EngineRd en1).envAt i2 = some (Rd.EnvCore.ofNode newNode) := by simp [Rd.envAt, hnewGet]
    have hrepNew : EnvRep (EngineRd en1) i2 (σ.sparseWindow [idx] 0 i4.val) := by
      refine sparse_window_frame_vals (tail := 0) hx hnewAt hfwNe hfwNotDense rfl
        (hx.substOpt hsub) (by change i4.val = i4.val + 0; rfl) ?_ ?_
        (fun _ => ⟨hi4Le64, hmLtPow⟩) (fun h0 => False.elim (Nat.lt_irrefl 0 h0))
      · intro i hi
        change m.val.testBit i = true ↔ 0 + i ∈ [idx]
        rw [hmEq, Nat.zero_add, Nat.testBit_two_pow, List.mem_singleton]
        simp [eq_comm]
      · intro i hi hbit
        change m.val.testBit i = true at hbit
        rw [hmEq, Nat.testBit_two_pow] at hbit
        have hiEq : i = idx := (decide_eq_true_eq.mp hbit).symm
        subst i
        obtain ⟨a0, hσa, hva⟩ := hcell
        refine ⟨v, a0, ?_, by simpa using hσa, hva⟩
        simp [frameValue, Rd.EnvCore.region, Rd.EnvCore.ofNode, newNode, hmEq]
    have hfresh : (EngineRd en).envAt i2 = none := by
      simp only [Rd.envAt, Option.map_eq_none_iff]
      exact List.getElem?_eq_none (Nat.le_of_eq hi2Len.symm)
    let oNew := LocalOrigin.joinList ([v].map G.handles.val)
    let G' := G.withEnv i2 oNew
    have hg : GhostExtends G G' (EngineRd en) := Ghost.withEnv_extends hfresh
    have hGi2 : G'.handles.env i2 = oNew := by simp [G', Ghost.withEnv]
    have storage : FrameStorage (EngineRd en1) (Rd.EnvCore.ofNode newNode) [v] := by
      refine .inl ⟨rfl, rfl, ?_⟩
      obtain ⟨a, _, ha⟩ := hcell
      exact ReadsVal.isSome (ha.mono hx)
    have hfids : FrameEntry G' (EngineRd en1) i2 := by
      refine ⟨Rd.EnvCore.ofNode newNode, σ.sparseWindow [idx] 0 i4.val, [v],
        hnewAt, hrepNew, hfwNe, hfwNotDense, ⟨hi4Le64, rfl⟩, hmLtPow,
        by change 1 = (maskIndices 64 m.val).length; rw [hmaskList]; rfl, storage, hGi2⟩
    have henvOrigin1 : ∀ j u, EnvHasCell (EngineRd en1) i2 j u → UsableBy oNew (G.handles.val u) := by
      intro j u hcell0
      have huEq : u = v := by
        cases hcell0 with
        | consZero he hf _ => rw [hnewAt] at he; cases he; exact absurd hf hfwNe
        | consSucc he hf _ _ => rw [hnewAt] at he; cases he; exact absurd hf hfwNe
        | dense he _ hd _ _ =>
          rw [hnewAt] at he; cases he
          change isDenseFrameWord (frameWord newNode.link) = true at hd
          rw [hfwNotDense] at hd; cases hd
        | frame he _ _ hj64 hjLen htb hfv =>
          rw [hnewAt] at he; cases he
          change m.val.testBit j = true at htb
          rw [hmEq, Nat.testBit_two_pow] at htb
          have hjEq : j = idx := (decide_eq_true_eq.mp htb).symm
          subst hjEq
          simp [frameValue, Rd.EnvCore.region, Rd.EnvCore.ofNode, newNode, hmEq] at hfv
          exact hfv.symm
        | chain he _ _ _ hpos hge _ =>
          rw [hnewAt] at he; cases he
          change 64 + _ ≤ i4.val at hge; omega
      subst huEq
      change (G.handles.val u).Refines (LocalOrigin.joinList ([u].map G.handles.val))
      exact origin_mem_joinList_refines (by simp) (by intro o ho; simp at ho; subst ho; exact hvAllow)
    have hinv1 : Inv W G' Δ en1 :=
      hinv.append_frame (values := en.s.frame_values) (oNew := oNew) henvs1Val rfl rfl
        hfwNe hi2Len hi2Lt hi2NeNone inserted hx hg hrepNew hfids henvOrigin1
    refine ⟨G', σ.sparseWindow [idx] 0 i4.val, newNode,
      ⟨hinv1, hx, hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        .growth hx (.edit inserted.edit)
          (envs := fun _ _ _ _ p => p.envs.trans ⟨_, henvs1Val.symm⟩)
          (tables := by intro f hf _; rw [Region.edited_table inserted.edit hf]; rfl)⟩,
      hrepNew, hnewGet, hfwNe, hfwNotDense, hi4Le64, rfl, rfl, ?_, ?_, hGi2 ▸ hcapRef,
      ⟨rfl, rfl, rfl, hGi2, storage⟩⟩
    · refine ⟨rfl, fun i a hc => ?_⟩
      rw [CEnv.sparseWindow_cell] at hc
      split at hc
      · simpa using hc
      · cases hc
    · intro i hi hbit
      have hiEq : i = idx := by
        rw [hmEq, Nat.testBit_two_pow] at hbit; exact (decide_eq_true_eq.mp hbit).symm
      subst i
      have hltLen : idx < i4.val := by
        by_contra hge
        have hfalse := Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hmLtPow (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
        rw [hbit] at hfalse; cases hfalse
      rw [CEnv.sparseWindow_cell]
      simp [hltLen]


theorem intern_frame_one_spec {W G Δ} {en en' : nbe.Engine} {env1 f : nbe.EnvId}
    {subst : U32} {m : U64} {v : nbe.V} {idx : Nat} {σ : CEnv}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hsub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (hiLt : idx < 64) (hmEq : m.val = 2 ^ idx)
    (hcell : EnvHasCell (EngineRd en) env1 idx v)
    (h : nbe.Engine.intern_frame_one en subst m v = ok (f, en')) :
    ∃ G' σ' fnd,
      EnginePost W G Δ en en' G' ∧
      EnvRep (EngineRd en') f σ' ∧
      en'.s.envs.val[f.val]? = some fnd ∧
      frameWord fnd.link ≠ nbe.NONE ∧ isDenseFrameWord (frameWord fnd.link) = false ∧
      fnd.len.val ≤ 64 ∧ fnd.presence = m ∧
      σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
      (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = σ.cell i) ∧
      UsableBy (G.handles.env env1) (G'.handles.env f) := by
  have hne : 0 < en.s.envs.val.length := by
    obtain ⟨_, read, _, _⟩ := hrep.node
    unfold Rd.envAt at read
    obtain ⟨_, entry, _⟩ := Option.map_eq_some_iff.mp read
    have := (List.getElem?_eq_some_iff.mp entry).1
    dsimp only [EngineRd] at this; omega
  obtain ⟨J, τ, node, post, rep, entry, sparse, kind, len, mask, sub, res, cells, usable, _⟩ :=
    intern_frame_one_spec_gen hinv hne hallow hsub hiLt hmEq (hcell.reads hrep)
      (hinv.envOrigin env1 σ idx v hrep hcell) h
  exact ⟨J, τ, node, post, rep, entry, sparse, kind, len, mask, sub, res, cells, usable⟩

private theorem sparse_window_mask {m : U64} {width : Nat} (σ : CEnv)
    (hlt : m.val < 2 ^ width) :
    (σ.sparseWindow (maskIndices 64 m.val) 0 width).Restricts σ ∧
    ∀ i, i < 64 → m.val.testBit i = true →
      (σ.sparseWindow (maskIndices 64 m.val) 0 width).cell i = σ.cell i := by
  constructor
  · refine ⟨rfl, fun i a hc => ?_⟩
    rw [CEnv.sparseWindow_cell] at hc
    split at hc
    · simpa using hc
    · cases hc
  · intro i hi hbit
    have hltLen : i < width := by
      by_contra hge
      have hfalse := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
      rw [hbit] at hfalse; cases hfalse
    rw [CEnv.sparseWindow_cell]
    simp [hltLen, maskIndices_mem, hi, hbit]

private theorem captured_window {R S : Rd} {f : nbe.EnvId} {node : nbe.EnvNode}
    {σ : CEnv} {m : U64} {vs : List nbe.V}
    (hx : StoreExtends R S)
    (read : S.envAt f = some (Rd.EnvCore.ofNode node))
    (framed : frameWord node.link ≠ nbe.NONE)
    (sparse : isDenseFrameWord (frameWord node.link) = false)
    (hs : R.SubstOptReads node.subst σ.substOpt)
    (mask : node.presence = m) (width : node.len.val ≤ 64)
    (bound : node.presence.val < 2 ^ node.len.val)
    (many : ∀ i, m.val ≠ 2 ^ i)
    (hlen : vs.length = (maskIndices 64 m.val).length)
    (cells : ∀ k (hk : k < vs.length),
      ∃ a, σ.cell ((maskIndices 64 m.val)[k]'(hlen ▸ hk)) = some a ∧ ReadsVal R (vs[k]'hk) a)
    (values : ∀ k (hk : k < vs.length),
      S.s.frame_values.val[(frameWord node.link).val + k]? = some (vs[k]'hk)) :
    EnvRep S f (σ.sparseWindow (maskIndices 64 m.val) 0 node.len.val) := by
  refine sparse_window_frame_vals (tail := 0) hx read framed sparse rfl (hx.substOpt hs) rfl
    ?_ ?_ (fun _ => ⟨width, bound⟩) (fun h => False.elim (Nat.lt_irrefl 0 h))
  · intro i hi
    change node.presence.val.testBit i = true ↔ 0 + i ∈ maskIndices 64 m.val
    rw [mask, Nat.zero_add, maskIndices_mem]
    exact ⟨fun ht => ⟨Nat.lt_of_lt_of_le hi width, ht⟩, fun ⟨_, ht⟩ => ht⟩
  · intro i hi hbit
    change node.presence.val.testBit i = true at hbit
    rw [mask] at hbit
    have idx := maskIndices_at (Nat.lt_of_lt_of_le hi width) hbit
    have lt : bitsBelow m.val i < vs.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp idx).1
    rw [List.getElem?_eq_getElem (hlen ▸ lt)] at idx
    obtain ⟨a, cell, value⟩ := cells _ lt
    rw [Option.some.inj idx] at cell
    refine ⟨_, a, ?_, by simpa using cell, value⟩
    unfold frameValue
    simp only [Rd.EnvCore.region, Rd.EnvCore.ofNode, mask, many i, ↓reduceIte]
    exact values _ lt

private theorem intern_frame_found {W G Δ} {en : nbe.Engine} {foundId : nbe.EnvId}
    {subst : U32} {m : U64} {captured : Slice nbe.V} {σ : CEnv} {o : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hsub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (hlen : captured.val.length = (maskIndices 64 m.val).length)
    (hcells : ∀ (k : Nat) (hk : k < captured.val.length),
      ∃ a, σ.cell ((maskIndices 64 m.val)[k]'(hlen ▸ hk)) = some a ∧
        ReadsVal (EngineRd en) (captured.val[k]'hk) a ∧ UsableBy o (G.handles.val (captured.val[k]'hk)))
    (hcapLenNe1 : captured.val.length ≠ 1) (hnotPow : ∀ i, m.val ≠ 2 ^ i)
    (hcapRef : (LocalOrigin.joinList (captured.val.map G.handles.val)).Refines o)
    {ei : FrameIndex} {region : ActiveFrame}
    (change : FrameChange en ei region (fun _ => False))
    (entry : FrameEntry G (EngineRd en) foundId)
    (hmatch : nbe.Engine.intern_frame_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
      (en.s.envs, subst, m, en.s.frame_values, captured) foundId = ok true) :
    let en' := { en with s := { en.s with frame_ids := ei }, region }
    FrameTarget W G Δ en en' foundId o m σ subst captured.val := by
  dsimp only
  obtain ⟨fnd, start, hfndGet, hstartOk, hsubEq, hmEq, hfvMatch⟩ := intern_frame_match hmatch
  obtain ⟨node, σf, vs, hndAt, hfRep, hfsNe, hnotDense, ⟨hlen64, width⟩, hltPow, hvsLen, hfvVs, hfu⟩ :=
    entry
  have hndEq : node = Rd.EnvCore.ofNode fnd := by
    have : (EngineRd en).envAt foundId = some (Rd.EnvCore.ofNode fnd) := by simp [Rd.envAt, hfndGet]
    rw [this] at hndAt; exact Option.some.inj hndAt.symm
  subst hndEq
  have hstartEq : start = frameWord fnd.link :=
    env_node_sparse_frame_start_spec hstartOk hfsNe hnotDense
  subst hstartEq
  have hvsLenEq : vs.length = captured.val.length := by
    have hlenF : vs.length = (maskIndices 64 fnd.presence.val).length := hvsLen
    rw [hlenF, hmEq]; exact hlen.symm
  have hvsNe1 : vs.length ≠ 1 := by omega
  have hfvVs' : ∀ (k : Nat) (hk : k < vs.length),
      en.s.frame_values.val[(frameWord fnd.link).val + k]? = some (vs[k]'hk) ∧
      ((EngineRd en).slotVal (vs[k]'hk)).isSome := by
    rcases hfvVs with ⟨h1, _, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hvsNe1
    · exact h2
  have hvsEq : vs = captured.val := by
    apply List.ext_getElem hvsLenEq
    intro k hk1 hk2
    have h1 := (hfvVs' k hk1).1
    have h2 := hfvMatch k hk2
    rw [h1] at h2
    exact Option.some.inj h2
  subst hvsEq
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with frame_ids := ei }, region }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hσfWin := captured_window (σ := σ) (vs := captured.val) (.refl _) hndAt hfsNe hnotDense
    (by rw [hsubEq]; exact hsub) hmEq hlen64 hltPow hnotPow hlen
    (fun k hk => let ⟨a, cell, value, _⟩ := hcells k hk; ⟨a, cell, value⟩) hfvMatch
  have hσfEq : σf = σ.sparseWindow (maskIndices 64 m.val) 0 fnd.len.val :=
    Reads.functional hfRep hσfWin
  subst hσfEq
  have hinv' := hinv.frame_ids_probe change
  have hmask := sparse_window_mask (m := m) (width := fnd.len.val) σ (by rw [← hmEq]; exact hltPow)
  refine ⟨G, σ.sparseWindow (maskIndices 64 m.val) 0 fnd.len.val, fnd,
    ⟨hinv', hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      .growth hx (.edit change.edit)
        (tables := by intro f hf _; rw [Region.edited_table change.edit hf]; rfl)⟩,
    hfRep.mono hx, hfndGet, hfsNe, hnotDense, hlen64, hmEq, rfl, hmask.1, hmask.2, (by rw [hfu]; exact hcapRef),
    ⟨rfl, hsubEq, width, hfu, hfvVs⟩⟩

private theorem captured_frame_cell {R : Rd} {i2 : nbe.EnvId} {newNode : nbe.EnvNode}
    {captured : Slice nbe.V} {j : Nat} {v : nbe.V}
    (hnewAt : R.envAt i2 = some (Rd.EnvCore.ofNode newNode))
    (hstartNe : frameWord newNode.link ≠ nbe.NONE)
    (hstartNotDense : isDenseFrameWord (frameWord newNode.link) = false)
    (hi4Le64 : newNode.len.val ≤ 64)
    (hlen : captured.val.length = (maskIndices 64 newNode.presence.val).length)
    (hnotPow : ∀ i, newNode.presence.val ≠ 2 ^ i)
    (hfvAt : ∀ (k : Nat) (hk : k < captured.val.length),
      R.s.frame_values.val[(frameWord newNode.link).val + k]? = some (captured.val[k]'hk))
    (hcell0 : EnvHasCell R i2 j v) : v ∈ captured.val := by
  cases hcell0 with
  | consZero he hf _ =>
    rw [hnewAt] at he; cases he
    change frameWord newNode.link = nbe.NONE at hf
    exact absurd hf hstartNe
  | consSucc he hf _ _ =>
    rw [hnewAt] at he; cases he
    change frameWord newNode.link = nbe.NONE at hf
    exact absurd hf hstartNe
  | dense he _ hd _ _ =>
    rw [hnewAt] at he; cases he
    change isDenseFrameWord (frameWord newNode.link) = true at hd
    rw [hstartNotDense] at hd; cases hd
  | frame he _ _ hj64 hjLen htb hfv =>
    rw [hnewAt] at he; cases he
    have hbi : bitsBelow newNode.presence.val j < captured.val.length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp (maskIndices_at hj64 htb)).1
    have hat := hfvAt (bitsBelow newNode.presence.val j) hbi
    unfold frameValue at hfv
    simp only [Rd.EnvCore.region, Rd.EnvCore.ofNode, hnotPow j, ↓reduceIte] at hfv
    rw [hat] at hfv; cases hfv
    exact List.getElem_mem hbi
  | chain he _ _ _ hpos hge _ =>
    rw [hnewAt] at he; cases he
    change 64 + _ ≤ newNode.len.val at hge; omega

private theorem intern_frame_many {W G Δ} {en en' : nbe.Engine} {f : nbe.EnvId}
    {subst : U32} {m : U64} {captured : Slice nbe.V} {σ : CEnv} {o : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hne : 0 < en.s.envs.val.length)
    {scope : Ctx} (hallow : o.Allows scope)
    (hsub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (hlen : captured.val.length = (maskIndices 64 m.val).length)
    (hcells : ∀ (k : Nat) (hk : k < captured.val.length),
      ∃ a, σ.cell ((maskIndices 64 m.val)[k]'(hlen ▸ hk)) = some a ∧
        ReadsVal (EngineRd en) (captured.val[k]'hk) a ∧ UsableBy o (G.handles.val (captured.val[k]'hk)))
    (hlen1 : Slice.len captured ≠ 1#usize)
    (h : nbe.Engine.intern_frame en subst m captured = ok (f, en')) :
    FrameTarget W G Δ en en' f o m σ subst captured.val := by
  rw [Region.intern_frame_route] at h; unfold nbe.Engine.intern_frame_inner at h
  simp only [hlen1, ↓reduceIte] at h
  have hcapLenNe1 : captured.val.length ≠ 1 := by
    intro heq
    apply hlen1
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using heq
  have hnotPow : ∀ i, m.val ≠ 2 ^ i := by
    intro i heq
    have hpow : m.val.isPowerOfTwo := ⟨i, heq⟩
    have h1 := u64_isPowerOfTwo_iff_len_one.mp hpow
    exact hcapLenNe1 (hlen.trans h1)
  have hcapUs : ∀ v ∈ captured.val, UsableBy o (G.handles.val v) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    exact (hcells k hk).choose_spec.2.2
  have hcapAllow : ∀ v ∈ captured.val, (G.handles.val v).Allows scope :=
    fun v hv => hcapUs v hv scope hallow
  have hcapRef : (LocalOrigin.joinList (captured.val.map G.handles.val)).Refines o := by
    apply origin_joinList_refines
    intro o ho
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ho
    exact hcapUs v hv
  obtain ⟨hash, _, h⟩ := bind_eq_ok h
  obtain ⟨action, sel, h⟩ := bind_eq_ok h
  let matchesFrame := nbe.Engine.intern_frame_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool.call
    (en.s.envs, subst, m, en.s.frame_values, captured)
  have selected := select_frame hinv hash
    nbe.Engine.intern_frame_inner.closure.Insts.CoreOpsFunctionFnTupleEnvIdBool
    nbe.Engine.intern_frame_inner.closure_1.Insts.CoreOpsFunctionFnTupleEnvIdU32
    (en.s.envs, subst, m, en.s.frame_values, captured) (en.s.envs, en.s.frame_values)
    (fun mark => do
      let last ← core.slice.Slice.last captured
      core.option.Option.is_none_or
        nbe.Engine.intern_frame_inner.closure_2.Insts.CoreOpsFunctionFnOnceTupleShared1VBool last mark)
    (fun ei r p => (ei, r, p)) (action := action)
    (by simpa only [Aeneas.Std.bind_assoc, lift, bind_ok, decide_eq_true_eq, envIdCodec] using! sel)
  have found :
      ∀ (ei : FrameIndex) (region : ActiveFrame), FrameChange en ei region (fun _ => False) →
      ∀ x, FrameEntry G (EngineRd en) x → matchesFrame x = ok true →
        FrameTarget W G Δ en { en with s := { en.s with frame_ids := ei }, region } x o m σ subst captured.val := by
    intro ei region change x entry eq
    exact intern_frame_found hinv hsub hlen hcells hcapLenNe1 hnotPow hcapRef change entry eq
  rcases selected with ⟨x, rfl, entry, matched⟩ | ⟨ei, region, p, rfl, change, hres⟩
  · cases Result.ok_injective h
    apply found en.s.frame_ids en.region _ _ entry matched
    refine ⟨hinv.clearable.frame_ids, fun _ mem => .inl mem, ?_⟩
    cases mode : en.region with
    | none => rfl
    | some a => exact ⟨_, rfl, rfl, rfl, (hinv.intern a mode).ready.frame_ids, fun _ mem => .inl mem⟩
  cases p with
  | Found foundId =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact found ei region change _ hres.1 hres.2
  | Vacant slot =>
    obtain ⟨start, hstart, h⟩ := bind_eq_ok h
    obtain ⟨values, hvalues, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    let i4 := U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros m)
    rw [env_pruned_val, bind_ok] at h
    obtain ⟨envs1, henvs1, h⟩ := bind_eq_ok h
    obtain ⟨hstartVal, hstartLt30⟩ := frame_id_spec hstart
    obtain ⟨_, hstartNe, hstartNotDense⟩ := frame_id_not_dense hstart
    have hfvVal : values.val = en.s.frame_values.val ++ captured.val :=
      vec_extend_from_slice_v hvalues
    obtain ⟨hi2Val, hi2Lt⟩ := env_id_spec hi2
    have hi2NeNone : i2 ≠ nbe.NONE := fun heq => by
      have : nbe.NONE.val = 2 ^ 32 - 1 := by unfold nbe.NONE; decide
      exact (Nat.ne_of_lt (Nat.lt_trans hi2Lt (by decide : 2 ^ 30 < 2 ^ 32 - 1))) ((congrArg UScalar.val heq).trans this)
    obtain ⟨hi4Le64, hmLtPow⟩ := u64_leading_zeros_bound m
    have hi4Le64' : i4.val ≤ 64 := hi4Le64
    let newNode : nbe.EnvNode :=
      { parent := nbe.ROOT, value := 0#u32, len := i4, subst := subst,
        link := start ||| 1073741824#u32, pruned := nbe.ROOT, presence := m }
    have hfwNew : frameWord newNode.link = start := frameWord_sparse_or hstartLt30
    have henvs1Val : envs1.val = en.s.envs.val ++ [newNode] := vec_push_val_k henvs1
    have live : i2 ≠ 0#u32 := by
      intro eq
      rw [eq] at hi2Val
      change 0 = en.s.envs.val.length at hi2Val
      exact (Nat.ne_of_lt hne) hi2Val
    obtain ⟨ei1, region1, hf, he, inserted⟩ :=
      frame_insert hash envs1 values change hres live h
    subst f en'
    let en1 : nbe.Engine := { en with s := { en.s with envs := envs1, frame_values := values, frame_ids := ei1 }, region := region1 }
    have hx : StoreExtends (EngineRd en) (EngineRd en1) :=
      { levels := fun _ _ h => h
        vals := fun _ _ h => h
        envs := fun e0 x he0 => by
          simp only [Rd.envAt, Option.map_eq_some_iff] at he0 ⊢
          obtain ⟨raw, hraw, rfl⟩ := he0
          have hlt := (List.getElem?_eq_some_iff.mp hraw).1
          exact ⟨raw, by change envs1.val[e0.val]? = _; rw [henvs1Val, List.getElem?_append_left hlt]; exact hraw, rfl⟩
        spines := fun _ _ h => h
        spine_args := fun _ _ h => h
        frame_values := fun j x hj => by
          have hlt := (List.getElem?_eq_some_iff.mp hj).1
          change values.val[j]? = some x
          rw [hfvVal, List.getElem?_append_left hlt]; exact hj
        lists := fun _ _ h => h
        nats := fun _ _ h => h
        substs := fun _ _ h => h
        locals := fun _ _ h => h }
    have hi2Len : i2.val = en.s.envs.val.length := by simpa [alloc.vec.Vec.len] using hi2Val
    have hstartLen : start.val = en.s.frame_values.val.length := by
      simpa [alloc.vec.Vec.len] using hstartVal
    have hnewGet : en1.s.envs.val[i2.val]? = some newNode := by
      change envs1.val[i2.val]? = some newNode
      rw [henvs1Val, hi2Len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hnewAt : (EngineRd en1).envAt i2 = some (Rd.EnvCore.ofNode newNode) := by simp [Rd.envAt, hnewGet]
    have hfvAt : ∀ (k : Nat) (hk : k < captured.val.length),
        en1.s.frame_values.val[start.val + k]? = some (captured.val[k]'hk) := by
      intro k hk
      change values.val[start.val + k]? = some (captured.val[k]'hk)
      rw [hfvVal, hstartLen, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
    have hrepNew := captured_window (σ := σ) (vs := captured.val) hx hnewAt
      (by rw [hfwNew]; exact hstartNe) (by rw [hfwNew]; exact hstartNotDense)
      hsub rfl hi4Le64 hmLtPow hnotPow hlen
      (fun k hk => let ⟨a, cell, value, _⟩ := hcells k hk; ⟨a, cell, value⟩)
      (by rw [hfwNew]; exact hfvAt)
    have hfresh : (EngineRd en).envAt i2 = none := by
      simp only [Rd.envAt, Option.map_eq_none_iff]
      exact List.getElem?_eq_none (Nat.le_of_eq hi2Len.symm)
    let oNew := LocalOrigin.joinList (captured.val.map G.handles.val)
    let G' := G.withEnv i2 oNew
    have hg : GhostExtends G G' (EngineRd en) := Ghost.withEnv_extends hfresh
    have hGi2 : G'.handles.env i2 = oNew := by simp [G', Ghost.withEnv]
    have storage : FrameStorage (EngineRd en1) (Rd.EnvCore.ofNode newNode) captured.val := by
      refine .inr ⟨hcapLenNe1, fun k hk => ?_⟩
      refine ⟨by change en1.s.frame_values.val[(frameWord newNode.link).val + k]? = _; rw [hfwNew]; exact hfvAt k hk, ?_⟩
      obtain ⟨a, _, ha, _⟩ := hcells k hk
      exact ReadsVal.isSome (ha.mono hx)
    have hfids : FrameEntry G' (EngineRd en1) i2 := by
      refine ⟨Rd.EnvCore.ofNode newNode, σ.sparseWindow (maskIndices 64 m.val) 0 i4.val,
        captured.val, hnewAt, hrepNew,
        by change frameWord newNode.link ≠ nbe.NONE; rw [hfwNew]; exact hstartNe,
        by change isDenseFrameWord (frameWord newNode.link) = false; rw [hfwNew]; exact hstartNotDense,
        ⟨hi4Le64, rfl⟩, hmLtPow, hlen, storage, hGi2⟩
    have henvOrigin1 : ∀ j v, EnvHasCell (EngineRd en1) i2 j v → UsableBy oNew (G.handles.val v) := by
      intro j v hcell0
      have hmemV : v ∈ captured.val :=
        captured_frame_cell hnewAt (by rw [hfwNew]; exact hstartNe)
          (by rw [hfwNew]; exact hstartNotDense) hi4Le64 hlen hnotPow
          (by rw [hfwNew]; exact hfvAt) hcell0
      change (G.handles.val v).Refines (LocalOrigin.joinList (captured.val.map G.handles.val))
      exact origin_mem_joinList_refines (List.mem_map.mpr ⟨v, hmemV, rfl⟩)
        (fun o ho => let ⟨u, hu, huEq⟩ := List.mem_map.mp ho; huEq ▸ hcapAllow u hu)
    have hinv1 : Inv W G' Δ en1 :=
      hinv.append_frame (values := values) (oNew := oNew) henvs1Val rfl rfl
        (by rw [hfwNew]; exact hstartNe) hi2Len hi2Lt hi2NeNone inserted hx hg hrepNew hfids henvOrigin1
    have hmask := sparse_window_mask (m := m) (width := i4.val) σ hmLtPow
    refine ⟨G', σ.sparseWindow (maskIndices 64 m.val) 0 i4.val, newNode,
      ⟨hinv1, hx, hg, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        .growth hx (.edit inserted.edit)
          (envs := fun _ _ _ _ p => p.envs.trans ⟨_, henvs1Val.symm⟩)
          (tables := by intro f hf _; rw [Region.edited_table inserted.edit hf]; rfl)⟩,
      hrepNew, hnewGet, hfwNew ▸ hstartNe, hfwNew ▸ hstartNotDense, hi4Le64, rfl, rfl, hmask.1, hmask.2, hGi2 ▸ hcapRef,
      ⟨rfl, rfl, rfl, hGi2, storage⟩⟩

/-- `nbe.Engine.intern_frame` interns a pruned sparse frame representing `σ` masked by `m`,
preserving `Inv`, `FrameIdsOK`, `EnvOriginOK`, and returning a handle usable wherever `env1` is. -/
theorem intern_frame_spec_gen {W G Δ} {en en' : nbe.Engine} {f : nbe.EnvId}
    {subst : U32} {m : U64} {captured : Slice nbe.V} {σ : CEnv} {o : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hne : 0 < en.s.envs.val.length)
    {scope : Ctx} (hallow : o.Allows scope)
    (hsub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (hlen : captured.val.length = (maskIndices 64 m.val).length)
    (hcells : ∀ (k : Nat) (hk : k < captured.val.length),
      ∃ a, σ.cell ((maskIndices 64 m.val)[k]'(hlen ▸ hk)) = some a ∧
        ReadsVal (EngineRd en) (captured.val[k]'hk) a ∧ UsableBy o (G.handles.val (captured.val[k]'hk)))
    (h : nbe.Engine.intern_frame en subst m captured = ok (f, en')) :
    FrameTarget W G Δ en en' f o m σ subst captured.val := by
  by_cases hlen1 : Slice.len captured = 1#usize
  · rw [Region.intern_frame_route] at h; unfold nbe.Engine.intern_frame_inner at h
    simp only [hlen1, ↓reduceIte] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    have hcapLen1 : captured.val.length = 1 := by
      have := congrArg UScalar.val hlen1; simpa [Slice.len] using this
    have hv0 : v = captured.val[0]'(by omega) := by
      have hsp := Slice.index_usize_spec captured 0#usize (by simp [hcapLen1])
      rw [hv, WP.spec_ok] at hsp; exact hsp
    have hmlen1 : (maskIndices 64 m.val).length = 1 := hlen.symm.trans hcapLen1
    match hm : maskIndices 64 m.val with
    | [idx] =>
      obtain ⟨hidx64, hmPow⟩ := u64_eq_pow2_of_maskIndices_singleton hm
      have hcell0 : ∃ a, σ.cell idx = some a ∧ ReadsVal (EngineRd en) v a ∧ UsableBy o (G.handles.val v) := by
        have hc := hcells 0 (by omega)
        rw [← hv0] at hc
        have hget : (maskIndices 64 m.val)[0]'(hlen ▸ (by omega)) = idx := by simp [hm]
        rwa [hget] at hc
      obtain ⟨a0, hσ0, hv0', hu0⟩ := hcell0
      have eq : captured.val = [v] := by
        apply List.ext_getElem hcapLen1
        intro i hi _
        obtain rfl : i = 0 := by omega
        exact hv0.symm
      rw [eq]
      exact intern_frame_one_spec_gen hinv hne hallow hsub hidx64 hmPow ⟨a0, hσ0, hv0'⟩ hu0 h
    | [] => simp [hm] at hmlen1
    | _ :: _ :: _ => simp [hm] at hmlen1
  · exact intern_frame_many hinv hne hallow hsub hlen hcells hlen1 h

theorem intern_frame_spec {W G Δ} {en en' : nbe.Engine} {env1 f : nbe.EnvId}
    {subst : U32} {m : U64} {captured : Slice nbe.V} {σ : CEnv}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (hsub : (EngineRd en).SubstOptReads subst σ.substOpt)
    (hlen : captured.val.length = (maskIndices 64 m.val).length)
    (hcells : ∀ (k : Nat) (hk : k < captured.val.length),
      EnvHasCell (EngineRd en) env1 ((maskIndices 64 m.val)[k]'(hlen ▸ hk)) (captured.val[k]'hk))
    (h : nbe.Engine.intern_frame en subst m captured = ok (f, en')) :
    ∃ G' σ' fnd,
      EnginePost W G Δ en en' G' ∧
      EnvRep (EngineRd en') f σ' ∧
      en'.s.envs.val[f.val]? = some fnd ∧
      frameWord fnd.link ≠ nbe.NONE ∧ isDenseFrameWord (frameWord fnd.link) = false ∧
      fnd.len.val ≤ 64 ∧ fnd.presence = m ∧
      σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
      (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = σ.cell i) ∧
      UsableBy (G.handles.env env1) (G'.handles.env f) := by
  have hne : 0 < en.s.envs.val.length := by
    obtain ⟨_, read, _, _⟩ := hrep.node
    unfold Rd.envAt at read
    obtain ⟨_, entry, _⟩ := Option.map_eq_some_iff.mp read
    have := (List.getElem?_eq_some_iff.mp entry).1
    dsimp only [EngineRd] at this; omega
  obtain ⟨J, τ, node, post, rep, entry, sparse, kind, len, mask, sub, res, cells, usable, _⟩ :=
    intern_frame_spec_gen hinv hne hallow hsub hlen
      (fun k hk => let ⟨a, hσ, hva⟩ := (hcells k hk).reads hrep; ⟨a, hσ, hva, hinv.envOrigin env1 σ _ _ hrep (hcells k hk)⟩)
      h
  exact ⟨J, τ, node, post, rep, entry, sparse, kind, len, mask, sub, res, cells, usable⟩

/-! ### 4. `collect_values_slice_spec` -/

theorem slice_update_spec_k {α : Type} {s s' : Slice α} {i : Usize} {x : α}
    (h : Slice.update s i x = ok s') :
    i.val < s.val.length ∧ s'.val = s.val.set i.val x := by
  unfold Slice.update at h
  split at h
  · simp at h
  · rename_i hsome
    cases Result.ok_injective h
    exact ⟨(List.getElem?_eq_some_iff.mp hsome).1, Slice.from_val _ _⟩

private theorem usize_frame_index_fits {start offset : Nat}
    (hs : start < DENSE_FRAME_MASK.val) (ho : offset ≤ 64) :
    start + offset ≤ Usize.max := by
  change start < 2 ^ 31 at hs
  rcases System.Platform.numBits_eq with hbits | hbits <;>
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits, hbits] <;> omega

private theorem usize_count_fits {n : Nat} (h : n ≤ 64) : n ≤ Usize.max := by
  simpa only [Nat.zero_add] using usize_frame_index_fits (start := 0) (by decide) h

private theorem envHasCell_lift_to_base {R : Rd} (hch : EnvChainOK R) :
    ∀ (fuel : Nat) (e : nbe.EnvId) (nd bn : Rd.EnvCore),
      nd.len.val ≤ fuel →
      R.envAt e = some nd → nd.frame_start = nbe.NONE → nd.len ≠ 0#u32 →
      R.envAt nd.base = some bn →
      bn.len.val < nd.len.val ∧
      ∀ j v, EnvHasCell R nd.base j v → EnvHasCell R e (j + (nd.len.val - bn.len.val)) v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e nd bn hle _ _ hne _
    have : nd.len.val = 0 := by omega
    exact absurd (UScalar.eq_of_val_eq this) hne
  | succ k ih =>
    intro e nd bn hle he hfs hne hbn
    obtain ⟨bn0, hbn0, hltB, _, hpar⟩ := hch e nd he hfs hne
    rw [hbn] at hbn0; cases hbn0
    refine ⟨hltB, ?_⟩
    rcases hpar with ⟨hpeq, hdiff⟩ | ⟨pn, hpn, hpfs, hltP, hpl, hpbase⟩
    · intro j v hc
      have hdiff1 : nd.len.val - bn.len.val = 1 := by omega
      rw [hdiff1]
      exact .consSucc he hfs hne (hpeq ▸ hc)
    · have hpnNe : pn.len ≠ 0#u32 := fun h0 => by
        have := congrArg UScalar.val h0; change pn.len.val = 0 at this; omega
      obtain ⟨_, hstepP⟩ := ih nd.parent pn bn (by omega) hpn hpfs hpnNe (hpbase ▸ hbn)
      intro j v hc
      have hstep := EnvHasCell.consSucc he hfs hne (hstepP j v (hpbase ▸ hc))
      have heq : (j + (pn.len.val - bn.len.val)) + 1 = j + (nd.len.val - bn.len.val) := by omega
      rwa [heq] at hstep

private theorem collect_loop0_loop0_spec {en : nbe.Engine} {cur : nbe.EnvId} {node : nbe.EnvNode}
    (hcur : en.s.envs.val[cur.val]? = some node)
    (hfs : frameWord node.link ≠ nbe.NONE)
    (hdense : isDenseFrameWord (frameWord node.link) = true)
    (start : Usize) (hstartVal : start.val = (frameWord node.link).val - DENSE_FRAME_MASK.val) :
      ∀ (m : U64) (out out' : Slice nbe.V) (count count' : Usize),
        out.val.length ≤ 64 →
        count.val + (maskIndices 64 m.val).length ≤ out.val.length →
        nbe.Engine.collect_values_slice_loop0_loop0 en out m node count start = ok (.inr (out', count')) →
        out'.val.length = out.val.length ∧
        count'.val = count.val + (maskIndices 64 m.val).length ∧
        (∀ j, j < count.val → out'.val[j]? = out.val[j]?) ∧
        ∀ (k : Nat) (hk : k < (maskIndices 64 m.val).length),
          ∃ v, out'.val[count.val + k]? = some v ∧
            EnvHasCell (EngineRd en) cur ((maskIndices 64 m.val)[k]'hk) v := by
  partial_induct nbe.Engine.collect_values_slice_loop0_loop0
  intro rec ih m out out' count count' hout64 hbound h
  dsimp only at h
  by_cases hm0 : m = 0#u64
  · subst hm0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    refine ⟨rfl, by simp [hemp], fun _ _ => rfl, fun k hk => by simp [hemp] at hk⟩
  · have hmt : ((m != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hm0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    have hidxVal := u64_trailing_zeros_val hidx
    have hmPos : 0 < m.val := by
      by_contra hle; exact hm0 (UScalar.eq_of_val_eq (by change m.val = 0; omega))
    have hclear := maskIndices_clear (width := 64) (by simpa [UScalarTy.U64_numBits_eq] using m.hBounds) hmPos
    by_cases hge : idx >= node.len
    · simp only [hge, ↓reduceIte] at h
      cases Result.ok_injective h
    · simp only [hge, ↓reduceIte] at h
      have hidxLt : idx.val < node.len.val := by have : ¬ (node.len.val ≤ idx.val) := hge; omega
      simp only [lift, bind_ok] at h
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨s, hs, h⟩ := bind_eq_ok h
      let count1 := Usize.wrapping_add count 1#usize
      let i2 := U64.wrapping_sub m 1#u64
      have hbitsVal := u64_sub_one_and_val hm0 (rfl : lift (U64.wrapping_sub m 1#u64) = ok i2) rfl
      obtain ⟨hltOut, hsVal⟩ := slice_update_spec_k hs
      have hsLen : s.val.length = out.val.length := by rw [hsVal, List.length_set]
      have hcnt1Val : count1.val = count.val + 1 :=
        usize_wrapping_succ_val count (show count.val < 64 by omega)
          (usize_count_fits (Nat.le_refl 64))
      have hbound1 : count1.val + (maskIndices 64 (m &&& i2).val).length ≤ s.val.length := by
        rw [hcnt1Val, hbitsVal, hsLen]
        have hlenC : (maskIndices 64 m.val).length = 1 + (maskIndices 64 (m.val &&& (m.val - 1))).length := by
          rw [hclear, List.length_cons]; omega
        omega
      obtain ⟨hlen', hcnt', hpre', htail'⟩ := ih (m &&& i2) s out' count1 count' (hsLen ▸ hout64) hbound1 h
      have hfv : denseFrameValue en.s (frameWord node.link) idx.val = some v := by
        have hvGet := vec_index_usize_eq_k hv
        have hidx64 : idx.val < 64 := by
          rw [hidxVal]
          exact (maskIndices_mem.mp (by rw [hclear]; exact List.mem_cons_self)).1
        have hstartLt : start.val < DENSE_FRAME_MASK.val := by
          have hbits : (frameWord node.link).val < 2 ^ 32 := (frameWord node.link).hBounds
          have half : DENSE_FRAME_MASK.val = 2 ^ 31 := rfl
          rw [half] at hstartVal ⊢
          omega
        have hi1Val : (start.wrapping_add (UScalar.cast .Usize idx)).val = start.val + idx.val := by
          rw [usize_wrapping_add_val, cast_u32_usize_val]
          rw [cast_u32_usize_val]
          exact usize_frame_index_fits hstartLt (by omega)
        rw [hi1Val, hstartVal] at hvGet
        exact hvGet
      have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
      have hcell0 : EnvHasCell (EngineRd en) cur idx.val v :=
        .dense hcurAt hfs hdense hidxLt hfv
      refine ⟨hlen'.trans hsLen, ?_, ?_, ?_⟩
      · rw [hcnt', hcnt1Val, hbitsVal, hclear, List.length_cons]; omega
      · intro j hj
        rw [hpre' j (by omega), hsVal, List.getElem?_set_ne (by omega)]
      · intro k hk
        cases k with
        | zero =>
          have hidx0 : (maskIndices 64 m.val)[0]'hk = idx.val := by
            have h1 := List.getElem?_eq_getElem hk
            conv at h1 => lhs; rw [hclear]
            simpa [hidxVal] using h1.symm
          refine ⟨v, ?_, hidx0 ▸ hcell0⟩
          rw [Nat.add_zero, hpre' count.val (by omega), hsVal, List.getElem?_set_self hltOut]
        | succ k =>
          have hk' : k < (maskIndices 64 (m &&& i2).val).length := by
            rw [hbitsVal]; rw [hclear, List.length_cons] at hk; omega
          obtain ⟨v', hv', hcell'⟩ := htail' k hk'
          have hEqIdx : (maskIndices 64 m.val)[k + 1]'hk = (maskIndices 64 (m &&& i2).val)[k]'hk' := by
            have h1 := List.getElem?_eq_getElem hk
            have h2 := List.getElem?_eq_getElem hk'
            conv at h1 => lhs; rw [hclear]
            rw [List.getElem?_cons_succ, ← hbitsVal, h2] at h1
            exact Option.some.inj h1.symm
          rw [hEqIdx, show count.val + (k + 1) = count1.val + k by omega]
          exact ⟨v', hv', hcell'⟩

private theorem collect_loop0_loop1_spec {en : nbe.Engine} {cur : nbe.EnvId} {node : nbe.EnvNode}
    (hcur : en.s.envs.val[cur.val]? = some node)
    (hfs : frameWord node.link ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord (frameWord node.link) = false)
    (hnotPow : ¬ node.presence.val.isPowerOfTwo)
    (hboundIdx : ∀ i, i < 64 → node.presence.val.testBit i = true → i < node.len.val)
    (start : Usize) (hstartVal : start.val = (frameWord node.link).val) :
    ∀ (m : U64) (out out' : Slice nbe.V) (count count' : Usize),
      out.val.length ≤ 64 →
      count.val + (maskIndices 64 m.val).length ≤ out.val.length →
      (∀ i, i < 64 → m.val.testBit i = true → node.presence.val.testBit i = true) →
      nbe.Engine.collect_values_slice_loop0_loop1 en out m count start node.presence = ok (out', count') →
      out'.val.length = out.val.length ∧
      count'.val = count.val + (maskIndices 64 m.val).length ∧
      (∀ j, j < count.val → out'.val[j]? = out.val[j]?) ∧
      ∀ (k : Nat) (hk : k < (maskIndices 64 m.val).length),
        ∃ v, out'.val[count.val + k]? = some v ∧
          EnvHasCell (EngineRd en) cur ((maskIndices 64 m.val)[k]'hk) v := by
  partial_induct nbe.Engine.collect_values_slice_loop0_loop1
  intro rec ih m out out' count count' hout64 hbound hsub h
  dsimp only at h
  by_cases hm0 : m = 0#u64
  · subst hm0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    refine ⟨rfl, by simp [hemp], fun _ _ => rfl, fun k hk => by simp [hemp] at hk⟩
  · have hmt : ((m != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hm0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    let p := U64.wrapping_shl 1#u64 idx
    let p1 := U64.wrapping_sub p 1#u64
    obtain ⟨cnt, hcnt, h⟩ := bind_eq_ok h
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    let count1 := Usize.wrapping_add count 1#usize
    let i6 := U64.wrapping_sub m 1#u64
    have hmPos : 0 < m.val := by
      by_contra hle; exact hm0 (UScalar.eq_of_val_eq (by change m.val = 0; omega))
    have hidxVal := u64_trailing_zeros_val hidx
    have hclear := maskIndices_clear (width := 64) (by simpa [UScalarTy.U64_numBits_eq] using m.hBounds) hmPos
    have hidxMem : idx.val ∈ maskIndices 64 m.val := by
      rw [hidxVal, hclear]; exact List.mem_cons_self
    obtain ⟨hidx64, hidxBitM⟩ := maskIndices_mem.mp hidxMem
    have hidxBitP := hsub idx.val hidx64 hidxBitM
    have hcntVal := u64_bit_below_count_ones hidx64 (rfl : lift (U64.wrapping_shl 1#u64 idx) = ok p)
      (rfl : lift (U64.wrapping_sub p 1#u64) = ok p1) rfl hcnt
    have hfv : frameValue en.s (Rd.EnvCore.ofNode node).region idx.val = some v := by
      have hvGet := vec_index_usize_eq_k hv
      have hi5Val : (start.wrapping_add (UScalar.cast .Usize cnt)).val = start.val + cnt.val := by
        rw [usize_wrapping_add_val, cast_u32_usize_val]
        rw [cast_u32_usize_val]
        apply usize_frame_index_fits (hstartVal ▸ sparse_word_lt_mask hfs hnotDense)
        rw [hcntVal]
        have hle := List.length_filter_le (node.presence.val.testBit ·) (List.range idx.val)
        simp only [List.length_range] at hle
        exact hle.trans (Nat.le_of_lt hidx64)
      rw [hi5Val, hstartVal, hcntVal] at hvGet
      have hnePow : node.presence.val ≠ 2 ^ idx.val := fun heq => hnotPow ⟨idx.val, heq⟩
      unfold frameValue
      simp only [Rd.EnvCore.region, Rd.EnvCore.ofNode, hnePow, ↓reduceIte]
      exact hvGet
    have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
    have hcell0 : EnvHasCell (EngineRd en) cur idx.val v :=
      .frame hcurAt hfs hnotDense hidx64 (hboundIdx idx.val hidx64 hidxBitP) hidxBitP hfv
    have hbitsVal := u64_sub_one_and_val hm0 (rfl : lift (U64.wrapping_sub m 1#u64) = ok i6) rfl
    obtain ⟨hltOut, hsVal⟩ := slice_update_spec_k hs
    have hsLen : s.val.length = out.val.length := by rw [hsVal, List.length_set]
    have hcnt1Val : count1.val = count.val + 1 :=
      usize_wrapping_succ_val count (show count.val < 64 by omega)
        (usize_count_fits (Nat.le_refl 64))
    have hbound1 : count1.val + (maskIndices 64 (m &&& i6).val).length ≤ s.val.length := by
      rw [hcnt1Val, hbitsVal, hsLen]
      have hlenC : (maskIndices 64 m.val).length = 1 + (maskIndices 64 (m.val &&& (m.val - 1))).length := by
        rw [hclear, List.length_cons]; omega
      omega
    have hsub1 : ∀ i, i < 64 → (m &&& i6).val.testBit i = true → node.presence.val.testBit i = true := by
      intro i hi hbit
      rw [hbitsVal, Nat.testBit_and] at hbit
      exact hsub i hi (Bool.and_eq_true_iff.mp hbit).1
    obtain ⟨hlen', hcnt', hpre', htail'⟩ :=
      ih (m &&& i6) s out' count1 count' (hsLen ▸ hout64) hbound1 hsub1 h
    refine ⟨hlen'.trans hsLen, ?_, ?_, ?_⟩
    · rw [hcnt', hcnt1Val, hbitsVal, hclear, List.length_cons]; omega
    · intro j hj
      rw [hpre' j (by omega), hsVal, List.getElem?_set_ne (by omega)]
    · intro k hk
      cases k with
      | zero =>
        have hidx0 : (maskIndices 64 m.val)[0]'hk = idx.val := by
          have h1 := List.getElem?_eq_getElem hk
          conv at h1 => lhs; rw [hclear]
          simpa [hidxVal] using h1.symm
        refine ⟨v, ?_, hidx0 ▸ hcell0⟩
        rw [Nat.add_zero, hpre' count.val (by omega), hsVal, List.getElem?_set_self hltOut]
      | succ k =>
        have hk' : k < (maskIndices 64 (m &&& i6).val).length := by
          rw [hbitsVal]; rw [hclear, List.length_cons] at hk; omega
        obtain ⟨v', hv', hcell'⟩ := htail' k hk'
        have hEqIdx : (maskIndices 64 m.val)[k + 1]'hk = (maskIndices 64 (m &&& i6).val)[k]'hk' := by
          have h1 := List.getElem?_eq_getElem hk
          have h2 := List.getElem?_eq_getElem hk'
          conv at h1 => lhs; rw [hclear]
          rw [List.getElem?_cons_succ, ← hbitsVal, h2] at h1
          exact Option.some.inj h1.symm
        rw [hEqIdx, show count.val + (k + 1) = count1.val + k by omega]
        exact ⟨v', hv', hcell'⟩

private theorem slice_index_mut_copy_spec {out out1 : Slice nbe.V}
    {s e : Usize} {sl sl1 sl2 : Slice nbe.V}
    {back : Slice nbe.V → Slice nbe.V}
    (hmut : core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice nbe.V)
      out { start := s, «end» := e } = ok (sl, back))
    (hcopy : core.slice.Slice.copy_from_slice nbe.V.Insts.CoreMarkerCopy sl sl1 = ok sl2)
    (hout1 : back sl2 = out1) :
    s.val ≤ e.val ∧ e.val ≤ out.val.length ∧ sl1.val.length = e.val - s.val ∧
    out1.val.length = out.val.length ∧
    (∀ j, j < s.val → out1.val[j]? = out.val[j]?) ∧
    ∀ (k : Nat) (hk : k < sl1.val.length), out1.val[s.val + k]? = some (sl1.val[k]'hk) := by
  unfold core.slice.Slice.copy_from_slice at hcopy
  split at hcopy
  · rename_i hlenEq
    cases Result.ok_injective hcopy
    unfold core.slice.index.Slice.index_mut at hmut
    dsimp only [core.slice.index.SliceIndexRangeUsizeSlice] at hmut
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut at hmut
    split at hmut
    · rename_i hcond
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hmut)
      subst hout1
      have hle1 : s.val ≤ e.val := hcond.1
      have hle2 : e.val ≤ out.val.length := hcond.2
      have hlen1 : sl1.val.length = e.val - s.val := by
        have hlenEqV := congrArg UScalar.val hlenEq
        dsimp only at hlenEqV
        simp [Slice.len, Slice.from_val, List.slice, List.length_take, List.length_drop] at hlenEqV
        omega
      have hset : (out.val.setSlice! s.val sl1.val) =
          out.val.take s.val ++ sl1.val ++ out.val.drop e.val := by
        simp only [List.setSlice!, hlen1, Nat.min_eq_left (by omega : e.val - s.val ≤ out.val.length - s.val),
          List.take_of_length_le (by omega : sl1.val.length ≤ e.val - s.val),
          show s.val + (e.val - s.val) = e.val by omega, List.append_assoc]
      have hsetLen : (out.val.setSlice! s.val sl1.val).length = out.val.length := by
        rw [hset]; simp [hlen1]; omega
      refine ⟨hle1, hle2, hlen1, by simp [Slice.from_val, hsetLen], ?_, ?_⟩
      · intro j hj
        dsimp only
        simp only [Slice.from_val]
        rw [hset, List.append_assoc, List.getElem?_append_left (by simp; omega),
          List.getElem?_take_of_lt hj]
      · intro k hk
        dsimp only
        simp only [Slice.from_val]
        rw [hset, List.append_assoc,
          List.getElem?_append_right (by rw [List.length_take_of_le (by omega)]; omega),
          List.length_take_of_le (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    · simp at hmut
  · simp at hcopy

private theorem frame_bit_lt_len {R : Rd} {e : nbe.EnvId} {node : Rd.EnvCore} {σ : CEnv}
    (hrep : EnvRep R e σ) (he : R.envAt e = some node)
    (hfs : node.frame_start ≠ nbe.NONE) (hnotDense : isDenseFrameWord node.frame_start = false) :
    ∀ i, i < 64 → node.presence.val.testBit i = true → i < node.len.val := by
  cases hrep with
  | root he0 hf0 _ _ => rw [he] at he0; cases he0; exact absurd hf0 hfs
  | cons he0 hf0 _ _ _ _ => rw [he] at he0; cases he0; exact absurd hf0 hfs
  | dense he0 _ hd0 _ _ _ _ _ _ => rw [he] at he0; cases he0; rw [hnotDense] at hd0; cases hd0
  | frame he0 _ _ hreg hltPow _ _ _ _ _ _ =>
    rw [he] at he0; cases he0; subst hreg
    intro i _ hbit
    by_contra hge
    have hfalse := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hltPow (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    change node.presence.val.testBit i = false at hfalse
    rw [hbit] at hfalse; cases hfalse
  | chain he0 _ _ _ hwide _ _ _ _ _ _ _ _ =>
    rw [he] at he0; cases he0
    intro i hi _
    omega

/-- `collect_values_slice_loop0` populates `out[count .. count + popcount(m))` with the exact
value handles at `offset + idx` in `env1` for each `idx ∈ maskIndices 64 m.val`. -/
theorem collect_values_slice_loop0_spec {en : nbe.Engine}
    (hch : EnvChainOK (EngineRd en)) (her : EnvsReadOK (EngineRd en)) :
    ∀ (out out' : Slice nbe.V) (m : U64) (node : nbe.EnvNode) (count count' : Usize)
      (env1 cur : nbe.EnvId) (offset : Nat),
      en.s.envs.val[cur.val]? = some node →
      m.val < 2 ^ node.len.val →
      out.val.length ≤ 64 →
      count.val + (maskIndices 64 m.val).length ≤ out.val.length →
      (∀ j v, EnvHasCell (EngineRd en) cur j v → EnvHasCell (EngineRd en) env1 (offset + j) v) →
      nbe.Engine.collect_values_slice_loop0 en out m node count = ok (.Ok count', out') →
      out'.val.length = out.val.length ∧
      count'.val = count.val + (maskIndices 64 m.val).length ∧
      (∀ j, j < count.val → out'.val[j]? = out.val[j]?) ∧
      ∀ (k : Nat) (hk : k < (maskIndices 64 m.val).length),
        ∃ v, out'.val[count.val + k]? = some v ∧
          EnvHasCell (EngineRd en) env1 (offset + (maskIndices 64 m.val)[k]'hk) v := by
  partial_induct nbe.Engine.collect_values_slice_loop0
  intro rec ih out out' m node count count' env1 cur offset hcur hmlt hout64 hbound hlift h
  dsimp only at h
  by_cases hm0 : m = 0#u64
  · subst hm0
    have hmf : ((0#u64 != 0#u64) = true) = False := by decide
    rw [ite_eq_right_of_eq_false _ _ hmf] at h
    obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    cases hOk
    have hemp : maskIndices 64 0 = [] := by simp [maskIndices]
    refine ⟨rfl, by simp [hemp], fun _ _ => rfl, fun k hk => by simp [hemp] at hk⟩
  · have hmt : ((m != 0#u64) = true) = True := eq_true (bne_iff_ne.mpr hm0)
    rw [ite_eq_left_of_eq_true _ _ hmt] at h
    have hmPos : 0 < m.val := by
      by_contra hle; exact hm0 (UScalar.eq_of_val_eq (by change m.val = 0; omega))
    have hcurAt : (EngineRd en).envAt cur = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hcur]
    obtain ⟨σcur, hσcur⟩ := her.1 cur _ hcurAt
    obtain ⟨bFrame, hbFrame, h⟩ := bind_eq_ok h
    have hbFrameEq : bFrame = decide (frameWord node.link ≠ nbe.NONE) := env_node_is_frame_spec hbFrame
    cases bFrame with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
      have hfs : frameWord node.link = nbe.NONE := by
        have := hbFrameEq.symm; simp only [decide_eq_false_iff_not, not_not] at this; exact this
      have hlenPos : 0 < node.len.val := by
        by_contra h0
        have : node.len.val = 0 := by omega
        rw [this] at hmlt; simp at hmlt; omega
      have hlenNe0 : node.len ≠ 0#u32 := fun h0 => by
        have := congrArg UScalar.val h0; change node.len.val = 0 at this; omega
      have hparLen : ∀ pnode, en.s.envs.val[node.parent.val]? = some pnode →
          pnode.len.val + 1 = node.len.val := by
        intro pnode hpnode
        cases hσcur with
        | root he0 _ hl0 _ => rw [hcurAt] at he0; cases he0; exact absurd hl0 hlenNe0
        | cons he0 _ hclen _ _ hpar =>
          rw [hcurAt] at he0; cases he0
          obtain ⟨pn0, hpn0, _, hplen⟩ := EnvRep.node hpar
          change (EngineRd en).envAt node.parent = some pn0 at hpn0
          have hpAt : (EngineRd en).envAt node.parent = some (Rd.EnvCore.ofNode pnode) := by
            simp [Rd.envAt, hpnode]
          rw [hpAt] at hpn0; cases hpn0
          change node.len.val = _ + 1 at hclen
          change pnode.len.val = _ at hplen
          simp only [CEnv.cells] at hplen
          omega
        | dense he0 hf0 _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
        | frame he0 hf0 _ _ _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
        | chain he0 hf0 _ _ _ _ _ _ _ _ _ _ _ => rw [hcurAt] at he0; cases he0; exact absurd hfs hf0
      by_cases hlow : ((m &&& 1#u64) != 0#u64) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlow)] at h
        have hodd : m.val % 2 = 1 := (u64_and_one_val m).mp hlow
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        let count1 := Usize.wrapping_add count 1#usize
        let bits := UScalar.wrapping_shr_IScalar m 1#i32
        obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
        have hnode1Get := vec_index_usize_eq_k hnode1
        rw [cast_u32_usize_val] at hnode1Get
        have hbitsVal : bits.val = m.val / 2 := by
          rw [u64_shiftRight_i32_one_val (rfl : lift (UScalar.wrapping_shr_IScalar m 1#i32) = ok bits),
            Nat.shiftRight_eq_div_pow]
        have hmsplit : maskIndices 64 m.val = 0 :: (maskIndices 64 bits.val).map Nat.succ := by
          have h1 := maskIndices_succ 63 m.val
          have htrunc : maskIndices 64 (m.val / 2) = maskIndices 63 (m.val / 2) := by
            apply maskIndices_truncate (by omega)
            intro i hi
            apply Nat.testBit_lt_two_pow
            have hm64 : m.val < 2 ^ 64 := m.hBounds
            exact Nat.lt_of_lt_of_le (by omega : m.val / 2 < 2 ^ 63) (Nat.pow_le_pow_right (by omega) hi)
          rw [hbitsVal, htrunc, show (64 : Nat) = 63 + 1 by rfl, h1]
          simp [hodd]
        obtain ⟨hltOut, hsVal⟩ := slice_update_spec_k hs
        have hsLen : s.val.length = out.val.length := by rw [hsVal, List.length_set]
        have hcnt1Val : count1.val = count.val + 1 :=
          usize_wrapping_succ_val count (show count.val < 64 by omega)
            (usize_count_fits (Nat.le_refl 64))
        have hmlt1 : bits.val < 2 ^ node1.len.val := by
          have hp := hparLen node1 hnode1Get
          rw [← hp, Nat.pow_succ] at hmlt
          rw [hbitsVal]; omega
        have hbound1 : count1.val + (maskIndices 64 bits.val).length ≤ s.val.length := by
          have hlenEq : (maskIndices 64 m.val).length = 1 + (maskIndices 64 bits.val).length := by
            rw [hmsplit, List.length_cons, List.length_map]; omega
          rw [hcnt1Val, hsLen]; omega
        have hlift1 : ∀ j v, EnvHasCell (EngineRd en) node.parent j v →
            EnvHasCell (EngineRd en) env1 ((offset + 1) + j) v := by
          intro j v hc
          have hstep := hlift (j + 1) v (.consSucc hcurAt hfs hlenNe0 hc)
          rwa [show offset + (j + 1) = (offset + 1) + j by omega] at hstep
        obtain ⟨hlen', hcnt', hpre', htail'⟩ :=
          ih s out' bits node1 count1 count' env1 node.parent (offset + 1)
            hnode1Get hmlt1 (hsLen ▸ hout64) hbound1 hlift1 h
        refine ⟨hlen'.trans hsLen, ?_, ?_, ?_⟩
        · rw [hcnt', hcnt1Val, hmsplit, List.length_cons, List.length_map]; omega
        · intro j hj
          rw [hpre' j (by omega), hsVal, List.getElem?_set_ne (by omega)]
        · intro k hk
          cases k with
          | zero =>
            have hidx0 : (maskIndices 64 m.val)[0]'hk = 0 := by
              have h1 := List.getElem?_eq_getElem hk
              conv at h1 => lhs; rw [hmsplit]
              simpa using h1.symm
            refine ⟨node.value, ?_, ?_⟩
            · rw [Nat.add_zero, hpre' count.val (by omega), hsVal, List.getElem?_set_self hltOut]
            · rw [hidx0]; exact hlift 0 node.value (.consZero hcurAt hfs hlenNe0)
          | succ k =>
            have hk' : k < (maskIndices 64 bits.val).length := by
              rw [hmsplit, List.length_cons, List.length_map] at hk; omega
            obtain ⟨v', hv', hcell'⟩ := htail' k hk'
            have hEqIdx : (maskIndices 64 m.val)[k + 1]'hk = (maskIndices 64 bits.val)[k]'hk' + 1 := by
              have h1 := List.getElem?_eq_getElem hk
              have h2 := List.getElem?_eq_getElem hk'
              conv at h1 => lhs; rw [hmsplit]
              rw [List.getElem?_cons_succ, List.getElem?_map, h2] at h1
              simp at h1; exact h1.symm
            rw [hEqIdx, show count.val + (k + 1) = count1.val + k by omega,
              show offset + ((maskIndices 64 bits.val)[k]'hk' + 1) = (offset + 1) + (maskIndices 64 bits.val)[k]'hk' by omega]
            exact ⟨v', hv', hcell'⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlow)] at h
        have heven : m.val % 2 = 0 := by
          have : m.val % 2 ≠ 1 := fun h1 => hlow ((u64_and_one_val m).mpr h1)
          omega
        obtain ⟨base, hbase, h⟩ := bind_eq_ok h
        unfold nbe.EnvNode.base_env at hbase
        cases Result.ok_injective hbase
        obtain ⟨enB, henB, h⟩ := bind_eq_ok h
        have henBGet := vec_index_usize_eq_k henB
        rw [cast_u32_usize_val] at henBGet
        have henBAt : (EngineRd en).envAt node.link = some (Rd.EnvCore.ofNode enB) := by
          simp [Rd.envAt, henBGet]
        have hltB : enB.len.val < node.len.val :=
          (envHasCell_lift_to_base hch node.len.val cur (Rd.EnvCore.ofNode node)
            (Rd.EnvCore.ofNode enB) (Nat.le_refl _) hcurAt hfs hlenNe0 henBAt).1
        let run := U32.wrapping_sub node.len enB.len
        have hrunVal : run.val = node.len.val - enB.len.val :=
          uscalar_wrapping_sub_val _ _ (Nat.le_of_lt hltB)
        obtain ⟨tz, htz, h⟩ := bind_eq_ok h
        have htzVal := u64_trailing_zeros_val htz
        by_cases hgeRun : tz >= run
        · dsimp only [run] at hgeRun
          simp only [hgeRun, ↓reduceIte] at h
          let bits := U64.wrapping_shr m run
          obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
          have hnode1Get := vec_index_usize_eq_k hnode1
          rw [cast_u32_usize_val] at hnode1Get
          rw [henBGet] at hnode1Get; cases hnode1Get
          have htzLt : tz.val < 64 := by
            rw [htzVal]
            have hc := maskIndices_clear (width := 64) m.hBounds hmPos
            exact (maskIndices_mem.mp (by rw [hc]; exact List.mem_cons_self)).1
          have hrun64 : run.val < 64 := Nat.lt_of_le_of_lt hgeRun htzLt
          have hbitsVal := u64_shiftRight_u32_val hrun64 (rfl : lift (U64.wrapping_shr m run) = ok bits)
          have hlo : ∀ i ∈ maskIndices 64 m.val, run.val ≤ i := by
            intro i hi
            obtain ⟨hi64, hbit⟩ := maskIndices_mem.mp hi
            have hle := trailingZeros_le hi64 hbit
            have htzGe : run.val ≤ tz.val := hgeRun
            omega
          have hshift := maskIndices_shift (width := 64) (offset := run.val) (mask := m.val)
            (by omega) m.hBounds hlo
          rw [← hbitsVal] at hshift
          have hmlt1 : bits.val < 2 ^ enB.len.val := by
            rw [hbitsVal, Nat.shiftRight_eq_div_pow]
            have hle2 : 2 ^ node.len.val = 2 ^ enB.len.val * 2 ^ run.val := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hle2] at hmlt
            exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hmlt)
          have hbound1 : count.val + (maskIndices 64 bits.val).length ≤ out.val.length := by
            have hlenEq : (maskIndices 64 m.val).length = (maskIndices 64 bits.val).length := by
              rw [hshift, List.length_map]
            omega
          have hbaseLift := (envHasCell_lift_to_base hch node.len.val cur (Rd.EnvCore.ofNode node)
            (Rd.EnvCore.ofNode enB) (Nat.le_refl _) hcurAt hfs hlenNe0 henBAt).2
          have hlift1 : ∀ j v, EnvHasCell (EngineRd en) node.link j v →
              EnvHasCell (EngineRd en) env1 ((offset + run.val) + j) v := by
            intro j v hc
            have hstep := hlift (j + (node.len.val - enB.len.val)) v (hbaseLift j v hc)
            rwa [show offset + (j + (node.len.val - enB.len.val)) = (offset + run.val) + j by omega] at hstep
          obtain ⟨hlen', hcnt', hpre', htail'⟩ :=
            ih out out' bits enB count count' env1 node.link (offset + run.val)
              henBGet hmlt1 hout64 hbound1 hlift1 h
          refine ⟨hlen', by rw [hcnt', hshift, List.length_map], hpre', ?_⟩
          intro k hk
          have hk' : k < (maskIndices 64 bits.val).length := by rw [hshift, List.length_map] at hk; exact hk
          obtain ⟨v', hv', hcell'⟩ := htail' k hk'
          have hEqIdx : (maskIndices 64 m.val)[k]'hk = run.val + (maskIndices 64 bits.val)[k]'hk' := by
            have h1 := List.getElem?_eq_getElem hk
            have h2 := List.getElem?_eq_getElem hk'
            conv at h1 => lhs; rw [hshift]
            rw [List.getElem?_map, h2] at h1
            simp at h1; exact h1.symm
          rw [hEqIdx, ← Nat.add_assoc]
          exact ⟨v', hv', hcell'⟩
        · dsimp only [run] at hgeRun
          simp only [hgeRun, ↓reduceIte] at h
          let bits := UScalar.wrapping_shr_IScalar m 1#i32
          obtain ⟨node1, hnode1, h⟩ := bind_eq_ok h
          have hnode1Get := vec_index_usize_eq_k hnode1
          rw [cast_u32_usize_val] at hnode1Get
          have hbitsVal : bits.val = m.val / 2 := by
            rw [u64_shiftRight_i32_one_val (rfl : lift (UScalar.wrapping_shr_IScalar m 1#i32) = ok bits),
              Nat.shiftRight_eq_div_pow]
          have hmsplit : maskIndices 64 m.val = (maskIndices 64 bits.val).map Nat.succ := by
            have h1 := maskIndices_succ 63 m.val
            have htrunc : maskIndices 64 (m.val / 2) = maskIndices 63 (m.val / 2) := by
              apply maskIndices_truncate (by omega)
              intro i hi
              apply Nat.testBit_lt_two_pow
              have hm64 : m.val < 2 ^ 64 := m.hBounds
              exact Nat.lt_of_lt_of_le (by omega : m.val / 2 < 2 ^ 63) (Nat.pow_le_pow_right (by omega) hi)
            rw [hbitsVal, htrunc, show (64 : Nat) = 63 + 1 by rfl, h1]
            simp [show m.val % 2 ≠ 1 by omega]
          have hmlt1 : bits.val < 2 ^ node1.len.val := by
            have hp := hparLen node1 hnode1Get
            rw [← hp, Nat.pow_succ] at hmlt
            rw [hbitsVal]; omega
          have hbound1 : count.val + (maskIndices 64 bits.val).length ≤ out.val.length := by
            have hlenEq : (maskIndices 64 m.val).length = (maskIndices 64 bits.val).length := by
              rw [hmsplit, List.length_map]
            omega
          have hlift1 : ∀ j v, EnvHasCell (EngineRd en) node.parent j v →
              EnvHasCell (EngineRd en) env1 ((offset + 1) + j) v := by
            intro j v hc
            have hstep := hlift (j + 1) v (.consSucc hcurAt hfs hlenNe0 hc)
            rwa [show offset + (j + 1) = (offset + 1) + j by omega] at hstep
          obtain ⟨hlen', hcnt', hpre', htail'⟩ :=
            ih out out' bits node1 count count' env1 node.parent (offset + 1)
              hnode1Get hmlt1 hout64 hbound1 hlift1 h
          refine ⟨hlen', by rw [hcnt', hmsplit, List.length_map], hpre', ?_⟩
          intro k hk
          have hk' : k < (maskIndices 64 bits.val).length := by rw [hmsplit, List.length_map] at hk; exact hk
          obtain ⟨v', hv', hcell'⟩ := htail' k hk'
          have hEqIdx : (maskIndices 64 m.val)[k]'hk = (maskIndices 64 bits.val)[k]'hk' + 1 := by
            have h1 := List.getElem?_eq_getElem hk
            have h2 := List.getElem?_eq_getElem hk'
            conv at h1 => lhs; rw [hmsplit]
            rw [List.getElem?_map, h2] at h1
            simp at h1; exact h1.symm
          rw [hEqIdx, show offset + ((maskIndices 64 bits.val)[k]'hk' + 1) = (offset + 1) + (maskIndices 64 bits.val)[k]'hk' by omega]
          exact ⟨v', hv', hcell'⟩
    | true =>
      simp only [↓reduceIte] at h
      have hfs : frameWord node.link ≠ nbe.NONE := by
        have := hbFrameEq.symm; exact decide_eq_true_eq.mp this
      obtain ⟨b, hb, h⟩ := bind_eq_ok h
      have hbEq : b = isDenseFrameWord (frameWord node.link) := env_node_is_dense_spec hb
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        have hdense : isDenseFrameWord (frameWord node.link) = true := hbEq.symm
        obtain ⟨iStart, hiStart, h⟩ := bind_eq_ok h
        have hiStartEq : iStart = frameWord node.link &&& ~~~DENSE_FRAME_MASK :=
          env_node_frame_start_spec hiStart hdense
        subst hiStartEq
        simp only [lift, bind_ok] at h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        cases s with
        | inl p =>
          cases Result.ok_injective h
        | inr p =>
          obtain ⟨out1, cnt1⟩ := p
          obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          cases hOk
          have hstartVal : (UScalar.cast .Usize (frameWord node.link &&& ~~~DENSE_FRAME_MASK)).val =
              (frameWord node.link).val - DENSE_FRAME_MASK.val := by
            rw [cast_u32_usize_val, dense_word_clear_mask (dense_word_ge_mask hdense)]
          obtain ⟨hlen', hcnt', hpre', htail'⟩ :=
            collect_loop0_loop0_spec hcur hfs hdense _ hstartVal m out out1 count count' hout64 hbound hs
          refine ⟨hlen', hcnt', hpre', fun k hk => ?_⟩
          obtain ⟨v, hv, hcell⟩ := htail' k hk
          exact ⟨v, hv, hlift _ v hcell⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at h
        have hnotDense : isDenseFrameWord (frameWord node.link) = false := hbEq.symm
        by_cases hbad : ((m &&& ~~~node.presence) != 0#u64) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at h
          cases Result.ok_injective h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at h
          have hand0 : m &&& ~~~node.presence = 0#u64 := by
            by_contra hne
            exact hbad (bne_iff_ne.mpr hne)
          have hsub := u64_and_not_zero_subset hand0
          have hboundIdx := frame_bit_lt_len hσcur hcurAt hfs hnotDense
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          have hb2Iff := u64_is_power_of_two_eq hb2
          cases b2 with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨idx, hpresPow⟩ := hb2Iff.mp rfl
            have hidx64 : idx < 64 := by
              by_contra hge
              have hpow : 2 ^ 64 ≤ 2 ^ idx := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
              have hb : node.presence.val < 2 ^ 64 := node.presence.hBounds
              omega
            have hmEqPres : m = node.presence := by
              apply UScalar.eq_of_val_eq
              apply Nat.eq_of_testBit_eq
              intro k
              by_cases hk : k = idx
              · subst k
                have hpresBit : node.presence.val.testBit idx = true := by
                  rw [hpresPow, Nat.testBit_two_pow]; simp
                rw [hpresBit]
                by_contra hmf
                have hmf' : m.val.testBit idx = false := by cases htb : m.val.testBit idx with | false => rfl | true => exact absurd htb hmf
                have hmZero : m.val = 0 := by
                  apply Nat.eq_of_testBit_eq
                  intro j
                  rw [Nat.zero_testBit]
                  by_cases hj : j = idx
                  · subst hj; exact hmf'
                  · by_cases hj64 : j < 64
                    · by_contra hjne
                      have hjt : m.val.testBit j = true := by cases htb : m.val.testBit j with | true => rfl | false => exact absurd htb hjne
                      have hjp := hsub j hj64 hjt
                      rw [hpresPow, Nat.testBit_two_pow, decide_eq_false (Ne.symm hj)] at hjp
                      cases hjp
                    · exact Nat.testBit_lt_two_pow
                        (Nat.lt_of_lt_of_le m.hBounds (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj64)))
                omega
              · by_cases hk64 : k < 64
                · have hpk : node.presence.val.testBit k = false := by
                    rw [hpresPow, Nat.testBit_two_pow, decide_eq_false (Ne.symm hk)]
                  rw [hpk]
                  by_contra hmt'
                  have hmt'' : m.val.testBit k = true := by
                    cases htb : m.val.testBit k
                    · exact absurd htb hmt'
                    · rfl
                  rw [hsub k hk64 hmt''] at hpk; cases hpk
                · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.hBounds (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk64))),
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le node.presence.hBounds (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk64)))]
            have hmList : maskIndices 64 m.val = [idx] := by
              rw [hmEqPres, hpresPow]; exact maskIndices_pow2 hidx64
            obtain ⟨out1, hout1, h⟩ := bind_eq_ok h
            obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
            cases hOk
            obtain ⟨hltOut, hout1Val⟩ := slice_update_spec_k hout1
            have hcnt1Val : (Usize.wrapping_add count 1#usize).val = count.val + 1 :=
              usize_wrapping_succ_val count (show count.val < 64 by omega)
                (usize_count_fits (Nat.le_refl 64))
            have hbitP : node.presence.val.testBit idx = true := by
              rw [hpresPow, Nat.testBit_two_pow]; simp
            have hfv : frameValue en.s (Rd.EnvCore.ofNode node).region idx = some node.value := by
              unfold frameValue; simp only [Rd.EnvCore.region, Rd.EnvCore.ofNode, hpresPow, ↓reduceIte]
            have hcell : EnvHasCell (EngineRd en) cur idx node.value :=
              .frame hcurAt hfs hnotDense hidx64 (hboundIdx idx hidx64 hbitP) hbitP hfv
            refine ⟨by rw [hout1Val, List.length_set], by rw [hcnt1Val, hmList]; rfl, ?_, ?_⟩
            · intro j hj; rw [hout1Val, List.getElem?_set_ne (by omega)]
            · intro k hk
              have hk0 : k = 0 := by rw [hmList, List.length_singleton] at hk; omega
              subst hk0
              have hgetIdx : (maskIndices 64 m.val)[0]'hk = idx := by simp [hmList]
              rw [hgetIdx, Nat.add_zero]
              exact ⟨node.value, by rw [hout1Val, List.getElem?_set_self hltOut], hlift idx node.value hcell⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hnotPow : ¬ node.presence.val.isPowerOfTwo := fun hp => by
              have := hb2Iff.mpr hp; cases this
            by_cases hmeq : m = node.presence
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hmeq)] at h
              obtain ⟨i2, hi2Start, h⟩ := bind_eq_ok h
              have hi2StartEq : i2 = frameWord node.link :=
                env_node_sparse_frame_start_spec hi2Start hfs hnotDense
              subst hi2StartEq
              obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
              let n := UScalar.cast .Usize i3
              let i5 := Usize.wrapping_add (UScalar.cast .Usize (frameWord node.link)) n
              obtain ⟨⟨sl, back⟩, hmut, h⟩ := bind_eq_ok h
              obtain ⟨sl1, hsl1, h⟩ := bind_eq_ok h
              obtain ⟨sl2, hcopy, h⟩ := bind_eq_ok h
              obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              cases hOk
              have hi3Val := u64_count_ones_eq_maskIndices_len hi3
              have hi4Val : (Usize.wrapping_add count n).val = count.val + i3.val := by
                dsimp only [n]
                rw [usize_wrapping_add_val, cast_u32_usize_val]
                rw [cast_u32_usize_val]
                exact usize_count_fits (by rw [hi3Val, ← hmeq]; omega)
              have hi5Val : i5.val = (frameWord node.link).val + i3.val := by
                dsimp only [i5, n]
                rw [usize_wrapping_add_val, cast_u32_usize_val, cast_u32_usize_val]
                rw [cast_u32_usize_val, cast_u32_usize_val]
                refine usize_frame_index_fits (sparse_word_lt_mask hfs hnotDense) ?_
                rw [hi3Val, ← hmeq]
                omega
              obtain ⟨_, _, hsl1Len, hsl1At⟩ := vec_index_range_eq_k hsl1
              obtain ⟨_, _, _, hlen', hpre', hcopyAt⟩ := slice_index_mut_copy_spec hmut hcopy rfl
              rw [cast_u32_usize_val] at hsl1At hsl1Len
              change sl1.val.length = i5.val - (frameWord node.link).val at hsl1Len
              have hsl1LenEq : sl1.val.length = (maskIndices 64 m.val).length := by
                rw [hsl1Len, hi5Val, hi3Val, hmeq]; omega
              refine ⟨hlen', by rw [hi4Val, hi3Val, hmeq], hpre', fun k hk => ?_⟩
              have hkSl : k < sl1.val.length := hsl1LenEq.symm ▸ hk
              have hatOut := hcopyAt k hkSl
              have hatFv := hsl1At k hkSl
              have hmemI := List.getElem_mem hk
              obtain ⟨hi64, hbitM⟩ := maskIndices_mem.mp hmemI
              have hbitP : node.presence.val.testBit ((maskIndices 64 m.val)[k]'hk) = true := hmeq ▸ hbitM
              have hbi : bitsBelow node.presence.val ((maskIndices 64 m.val)[k]'hk) = k := by
                rw [← hmeq]
                exact bitsBelow_maskIndices (List.getElem?_eq_getElem hk)
              have hnePow : node.presence.val ≠ 2 ^ ((maskIndices 64 m.val)[k]'hk) :=
                fun heq => hnotPow ⟨_, heq⟩
              have hfv : frameValue en.s (Rd.EnvCore.ofNode node).region ((maskIndices 64 m.val)[k]'hk) =
                  some (sl1.val[k]'hkSl) := by
                unfold frameValue
                simp only [Rd.EnvCore.region, Rd.EnvCore.ofNode, hnePow, ↓reduceIte]
                rw [hbi]; exact hatFv
              have hcell : EnvHasCell (EngineRd en) cur ((maskIndices 64 m.val)[k]'hk) (sl1.val[k]'hkSl) :=
                .frame hcurAt hfs hnotDense hi64 (hboundIdx _ hi64 hbitP) hbitP hfv
              exact ⟨sl1.val[k]'hkSl, hatOut, hlift _ _ hcell⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hmeq)] at h
              obtain ⟨i2, hi2Start, h⟩ := bind_eq_ok h
              have hi2StartEq : i2 = frameWord node.link :=
                env_node_sparse_frame_start_spec hi2Start hfs hnotDense
              subst hi2StartEq
              obtain ⟨⟨out1, cnt1⟩, hloop1, h⟩ := bind_eq_ok h
              obtain ⟨hOk, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
              cases hOk
              obtain ⟨hlen', hcnt', hpre', htail'⟩ :=
                collect_loop0_loop1_spec hcur hfs hnotDense hnotPow hboundIdx
                  (UScalar.cast .Usize (frameWord node.link)) (cast_u32_usize_val _) m out out1 count count'
                  hout64 hbound hsub hloop1
              refine ⟨hlen', hcnt', hpre', fun k hk => ?_⟩
              obtain ⟨v, hv, hcell⟩ := htail' k hk
              exact ⟨v, hv, hlift _ v hcell⟩

/-- Specification for `nbe.Engine.collect_values_slice`: populates `out'[0 .. count)` with
the exact handles of `env1` at the set bits of `m`. -/
theorem collect_values_slice_spec {en : nbe.Engine} {env1 : nbe.EnvId} {m : U64}
    {out out' : Slice nbe.V} {count : Usize} {node : nbe.EnvNode}
    (hch : EnvChainOK (EngineRd en)) (her : EnvsReadOK (EngineRd en))
    (hget : en.s.envs.val[env1.val]? = some node)
    (hmlt : m.val < 2 ^ node.len.val)
    (hout64 : out.val.length ≤ 64)
    (hfit : (maskIndices 64 m.val).length ≤ out.val.length)
    (h : nbe.Engine.collect_values_slice en env1 m out = ok (.Ok count, out')) :
    out'.val.length = out.val.length ∧
    count.val = (maskIndices 64 m.val).length ∧
    ∀ (k : Nat) (hk : k < (maskIndices 64 m.val).length),
      ∃ v, out'.val[k]? = some v ∧
        EnvHasCell (EngineRd en) env1 ((maskIndices 64 m.val)[k]'hk) v := by
  unfold nbe.Engine.collect_values_slice at h
  simp only [lift, bind_ok] at h
  obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
  have hndGet := vec_index_usize_eq_k hnd
  rw [cast_u32_usize_val, hget] at hndGet
  cases hndGet
  have hbound : (0#usize).val + (maskIndices 64 m.val).length ≤ out.val.length := by
    change 0 + (maskIndices 64 m.val).length ≤ out.val.length; omega
  obtain ⟨hlen', hcnt, _, htail⟩ := collect_values_slice_loop0_spec hch her out out' m node 0#usize count
    env1 env1 0 hget hmlt hout64 hbound (fun j v hc => by simpa using hc) h
  refine ⟨hlen', by simpa using hcnt, fun k hk => ?_⟩
  simpa using htail k hk

/-! ### 5. `PrunedCache`, `Inv.setPruned`, `prune_spec`, and `masked_key_spec` -/

private theorem vec_index_mut_usize_eq_k {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {x y : α} {back : α → alloc.vec.Vec α}
    (hget : v.val[i.val]? = some x)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (y, back)) :
    y = x ∧ back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hlt : i.val < v.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have hsp := alloc.vec.Vec.index_usize_spec v i hlt
  rw [hz, WP.spec_ok] at hsp
  have hget' : v.val[i.val]? = some z := by rw [List.getElem?_eq_getElem hlt, ← hsp]
  exact ⟨Option.some.inj (hget'.symm.trans hget), rfl⟩

private theorem vec_index_mut_usize_set_k {α : Type} {v : alloc.vec.Vec α} {i : Usize}
    {y : α} {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (y, back)) :
    back = v.set i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).2.symm

private theorem pruned_cache_alloc_spec {pc pc' : nbe.PrunedCache}
    (h : nbe.PrunedCache.alloc pc = ok pc') :
    ∀ sl ∈ pc'.slots.val, sl.env = nbe.ROOT ∧ sl.pruned = nbe.ROOT := by
  unfold nbe.PrunedCache.alloc at h
  obtain ⟨ps, hps, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.PrunedSlot.Insts.CoreDefaultDefault.default
    nbe.EnvId.Insts.CoreDefaultDefault.default at hps
  simp only [bind_ok] at hps
  cases Result.ok_injective hps
  have hsp := alloc.vec.from_elem_spec nbe.PrunedSlot.Insts.CoreCloneClone
    { env := core.default.DefaultU32.default, pruned := core.default.DefaultU32.default }
    (Usize.wrapping_shl 1#usize nbe.PRUNED_CACHE_BITS) rfl
  rw [hv, WP.spec_ok] at hsp
  intro sl hmem
  have heq := (List.mem_replicate.mp (hsp.1 ▸ hmem)).2
  subst heq
  refine ⟨?_, ?_⟩ <;> (apply UScalar.eq_of_val_eq; unfold nbe.ROOT core.default.DefaultU32.default; rfl)

private theorem pruned_cache_insert_spec {pc pc' : nbe.PrunedCache}
    {env1 : nbe.EnvId} {mask : U64} {pruned : nbe.EnvId}
    (h : nbe.PrunedCache.insert pc env1 mask pruned = ok pc') :
    ∀ sl ∈ pc'.slots.val,
      (sl.env = nbe.ROOT ∧ sl.pruned = nbe.ROOT) ∨
      sl ∈ pc.slots.val ∨
      sl = { env := env1, pruned := pruned } := by
  unfold nbe.PrunedCache.insert at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨pc1, hpc1, h⟩ := bind_eq_ok h
    obtain ⟨idx, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hback := vec_index_mut_usize_set_k hmut
    subst hback
    intro sl hmem
    rw [alloc.vec.Vec.set_val_eq] at hmem
    rcases List.mem_or_eq_of_mem_set hmem with hold | rfl
    · exact .inl (pruned_cache_alloc_spec hpc1 sl hold)
    · exact .inr (.inr rfl)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨idx, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, back⟩, hmut, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    have hback := vec_index_mut_usize_set_k hmut
    subst hback
    intro sl hmem
    rw [alloc.vec.Vec.set_val_eq] at hmem
    rcases List.mem_or_eq_of_mem_set hmem with hold | rfl
    · exact .inr (.inl hold)
    · exact .inr (.inr rfl)

private theorem pruned_cache_get_spec {pc : nbe.PrunedCache}
    {env1 f : nbe.EnvId} {mask : U64} {envs : alloc.vec.Vec nbe.EnvNode}
    (h : nbe.PrunedCache.get pc env1 mask (alloc.vec.Vec.deref envs) = ok (some f)) :
    ∃ sl ∈ pc.slots.val, sl.env = env1 ∧ sl.pruned = f ∧
      ∃ enP, envs.val[f.val]? = some enP ∧ enP.presence = mask := by
  unfold nbe.PrunedCache.get at h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true => simp only [↓reduceIte] at h; cases Result.ok_injective h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨idx, _, h⟩ := bind_eq_ok h
    obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
    have hslGet := vec_index_usize_eq_k hsl
    have hslMem : sl ∈ pc.slots.val := List.mem_of_getElem? hslGet
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    cases b1 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
    | true =>
      simp only [↓reduceIte, lift, bind_ok] at h
      have hEnvEq : sl.env = env1 := by
        unfold nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at hb1
        simpa [beq_iff_eq] using Result.ok_injective hb1
      obtain ⟨enP, henP, h⟩ := bind_eq_ok h
      by_cases hpeq : enP.presence = mask
      · simp only [hpeq, ↓reduceIte] at h
        have hfEq : sl.pruned = f := Option.some.inj (Result.ok_injective h)
        have henPGet : envs.val[f.val]? = some enP := by
          have hlt : (UScalar.cast .Usize sl.pruned).val < (alloc.vec.Vec.deref envs).val.length := by
            unfold Slice.index_usize at henP
            split at henP
            · simp at henP
            · rename_i hsome; exact (List.getElem?_eq_some_iff.mp hsome).1
          have hsp := Slice.index_usize_spec (alloc.vec.Vec.deref envs) (UScalar.cast .Usize sl.pruned) hlt
          rw [henP, WP.spec_ok] at hsp
          have hlt' : f.val < envs.val.length := by
            rw [← hfEq]; simpa [alloc.vec.Vec.deref, cast_u32_usize_val] using hlt
          rw [List.getElem?_eq_getElem hlt']
          congr 1
          simpa [alloc.vec.Vec.deref, cast_u32_usize_val, hfEq] using hsp.symm
        exact ⟨sl, hslMem, hEnvEq, hfEq, enP, henPGet, hpeq⟩
      · simp only [hpeq, ↓reduceIte] at h; cases Result.ok_injective h

/-- Updating only `pruned` on `en.s.envs[env1]` (and optionally inserting the displaced
`(env1, node1.pruned)` into `s.pruned_cache`) leaves `EngineRd` unchanged (`StoreExtends.refl`)
and preserves `Inv` and `PrunedCacheOK`. -/
theorem Inv.setPruned {W G Δ} {en : nbe.Engine} {env1 f : nbe.EnvId}
    {node1 : nbe.EnvNode} {σ σ' : CEnv} {fnd : nbe.EnvNode} {pc' : nbe.PrunedCache}
    (hinv : Inv W G Δ en)
    (guard : ∀ g, en.region = some g → pc' = en.s.pruned_cache ∧
      UScalar.cast .U32 g.envs_mark ≤ env1)
    (hget : en.s.envs.val[env1.val]? = some node1)
    (hrep1 : EnvRep (EngineRd en) env1 σ)
    (hrepF : EnvRep (EngineRd en) f σ')
    (hfGet : en.s.envs.val[f.val]? = some fnd)
    (hfsNe : frameWord fnd.link ≠ nbe.NONE)
    (hnotDense : isDenseFrameWord (frameWord fnd.link) = false)
    (hlen64 : fnd.len.val ≤ 64)
    (hsubEq : σ'.substOpt = σ.substOpt)
    (hres : σ'.Restricts σ)
    (hagree : ∀ i, i < 64 → fnd.presence.val.testBit i = true → σ'.cell i = σ.cell i)
    (hu : UsableBy (G.handles.env env1) (G.handles.env f))
    (hpc : ∀ sl ∈ pc'.slots.val,
      (sl.env = nbe.ROOT ∧ sl.pruned = nbe.ROOT) ∨
      sl ∈ en.s.pruned_cache.slots.val ∨
      (sl = { env := env1, pruned := node1.pruned } ∧ node1.pruned ≠ nbe.ROOT)) :
    let envs' := en.s.envs.set (UScalar.cast .Usize env1) { node1 with pruned := f }
    EnginePost W G Δ en { en with s := { en.s with envs := envs', pruned_cache := pc' } } G := by
  intro envs'
  have hlt : env1.val < en.s.envs.val.length := (List.getElem?_eq_some_iff.mp hget).1
  have henvs'Val : envs'.val = en.s.envs.val.set env1.val { node1 with pruned := f } := by
    simp [envs', alloc.vec.Vec.set_val_eq]
  let en' : nbe.Engine := { en with s := { en.s with envs := envs', pruned_cache := pc' } }
  have henvAtEq : ∀ e0, (EngineRd en').envAt e0 = (EngineRd en).envAt e0 := by
    intro e0
    simp only [Rd.envAt, en', henvs'Val]
    by_cases heq : e0.val = env1.val
    · rw [heq, List.getElem?_set_self hlt, hget]; rfl
    · rw [List.getElem?_set_ne (Ne.symm heq)]
  have hx : StoreExtends (EngineRd en) (EngineRd en') :=
    { levels := fun _ _ h => h
      vals := fun _ _ h => h
      envs := fun e0 x h => by rw [henvAtEq e0]; exact h
      spines := fun _ _ h => h
      spine_args := fun _ _ h => h
      frame_values := fun _ _ h => h
      lists := fun _ _ h => h
      nats := fun _ _ h => h
      substs := fun _ _ h => h
      locals := fun _ _ h => h }
  have hpruned' : PrunedCacheOK G (EngineRd en') := by
    refine ⟨fun e0 nd hndGet hne => ?_, fun sl hsl => ?_⟩
    · change envs'.val[e0.val]? = some nd at hndGet
      rw [henvs'Val] at hndGet
      by_cases heq : e0.val = env1.val
      · have he0Eq : e0 = env1 := UScalar.eq_of_val_eq heq
        subst e0
        rw [List.getElem?_set_self hlt] at hndGet
        cases hndGet
        exact ⟨σ, σ', Rd.EnvCore.ofNode fnd, hrep1.mono hx, hrepF.mono hx,
          by rw [henvAtEq]; simp [Rd.envAt, hfGet], hfsNe, hnotDense, hlen64, hsubEq, hres, hagree, hu⟩
      · rw [List.getElem?_set_ne (Ne.symm heq)] at hndGet
        obtain ⟨σ0, σ0', pnd0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          hinv.cache.keyEnv.pruned.1 e0 nd hndGet hne
        exact ⟨σ0, σ0', pnd0, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩
    · rcases hpc sl hsl with ⟨he0, hp0⟩ | hold | ⟨rfl, hne⟩
      · exact ⟨fun _ => he0, fun hne => absurd hp0 hne⟩
      · refine ⟨(hinv.cache.keyEnv.pruned.2 sl hold).1, fun hpne => ?_⟩
        obtain ⟨σ0, σ0', pnd0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          (hinv.cache.keyEnv.pruned.2 sl hold).2 hpne
        exact ⟨σ0, σ0', pnd0, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩
      · refine ⟨fun h0 => absurd h0 hne, fun _ => ?_⟩
        obtain ⟨σ0, σ0', pnd0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          hinv.cache.keyEnv.pruned.1 env1 node1 hget hne
        exact ⟨σ0, σ0', pnd0, h1.mono hx, h2.mono hx, hx.envs _ _ h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hkey' : KeyEnvCacheOK W G (EngineRd en') :=
    { exactVars := hinv.cache.keyEnv.exactVars
      frameIds := fun f0 hf0 => by
        obtain ⟨nd0, σ0, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hinv.cache.keyEnv.frameIds f0 hf0
        exact ⟨nd0, σ0, vs, hx.envs _ _ h1, h2.mono hx, h3, h4, h5, h6, h7, h8, h9⟩
      pruned := hpruned'
      sparseEnvs := fun s0 vs0 c0 hm0 => by
        obtain ⟨fo, σ0, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseEnvs s0 vs0 c0 hm0
        exact ⟨fo, σ0, hx.substOpt h1, h2.mono hx, h3,
          fun p hp => let ⟨a, ha, hc⟩ := h4 p hp; ⟨a, ha.mono hx, hc⟩,
          fun i a hc => let ⟨p, hp, hi, ha⟩ := h5 i a hc; ⟨p, hp, hi, ha.mono hx⟩, h6⟩
      sparseKeys := fun k0 e0 htab0 => by
        obtain ⟨e1, ex, σ1, σ2, h1, h2, h3, h4, h5, h6⟩ := hinv.cache.keyEnv.sparseKeys k0 e0 htab0
        exact ⟨e1, ex, σ1, σ2, h1, h2.mono hx, h3.mono hx, h4, h5, h6⟩
      sparseFrameParent := fun e0 nd hnd hfs hnotDense hle64 => by
        rw [henvAtEq] at hnd
        obtain ⟨pn, hpn, hlen0⟩ := hinv.cache.keyEnv.sparseFrameParent e0 nd hnd hfs hnotDense hle64
        exact ⟨pn, (henvAtEq _).symm ▸ hpn, hlen0⟩ }
  have hch' : EnvChainOK (EngineRd en') := by
    intro e0 nd he0 hfs hlen0
    rw [henvAtEq] at he0
    obtain ⟨bn, hbn, h1, h2, hpar⟩ := hinv.cache.envChain e0 nd he0 hfs hlen0
    refine ⟨bn, (henvAtEq _).symm ▸ hbn, h1, h2, ?_⟩
    rcases hpar with ⟨h3, h4⟩ | ⟨pn, hpn, h3, h4, h5, h6⟩
    · exact .inl ⟨h3, h4⟩
    · exact .inr ⟨pn, (henvAtEq _).symm ▸ hpn, h3, h4, h5, h6⟩
  have hc' : CacheOK W G (EngineRd en') :=
    hinv.cache.of_growth hx (.refl _ _) rfl
      (same_vals_whnf hinv.cache hx (.refl _ _) rfl)
      (same_vals_dom hinv.cache hx (.refl _ _) rfl)
      (same_vals_red hinv.cache hx (.refl _ _) rfl)
      rfl (fun _ _ h => h) (fun _ _ h => h) rfl (fun _ _ h => h) (fun _ _ h => h)
      rfl rfl rfl (fun _ _ h => h)
      ⟨hinv.cache.sorts.mono hx (fun _ _ h => h), hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ h => h), hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.heads.mono hx rfl (fun _ _ h => h), hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ h => h), hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ h => h), hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ h => h)⟩
      (hinv.cache.listTables.mono hx (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (hinv.cache.imported.mono hx rfl) (hinv.cache.constLists.mono hx rfl)
      (hinv.cache.constSubstLists.mono hx (fun _ _ h => h))
      (hinv.cache.substLevels.mono hx rfl) (hinv.cache.substLists.mono hx rfl)
      ⟨hinv.cache.extended.mono hx (fun _ h => h), hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ h => h)⟩
      hch' (hinv.cache.substRoots_mono hx (.refl _ _) rfl) rfl hkey' rfl (hinv.cache.substIds.mono hx (fun _ _ h => h))
  have henvsRead' : EnvsReadOK (EngineRd en') := by
    refine ⟨fun e0 nd he0 => ?_, ?_⟩
    · rw [henvAtEq] at he0
      obtain ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd he0
      exact ⟨σ0, hσ0.mono hx⟩
    · change envs'.val[nbe.NONE.val]? = none
      rw [henvs'Val]
      have hne : env1.val ≠ nbe.NONE.val := by
        intro heq; have := hinv.envsRead.2; rw [← heq, hget] at this; cases this
      rw [List.getElem?_set_ne hne]; exact hinv.envsRead.2
  have henvOrigin' : EnvOriginOK G (EngineRd en') := by
    intro e0 σ0 j v hrep0 hcell0
    obtain ⟨nd0, hnd0, _, _⟩ := hrep0.node
    rw [henvAtEq] at hnd0
    obtain ⟨σOld, hσOld⟩ := hinv.envsRead.1 e0 nd0 hnd0
    exact hinv.envOrigin e0 σOld j v hσOld (hcell0.back_of_envRep hx hσOld)
  have hcl' : StoreClearable en'.s := by
    exact { hinv.clearable with
      envsBound := by simpa [en', henvs'Val] using hinv.clearable.envsBound
      initialized := fun hs => ⟨(hinv.clearable.initialized hs).1, by
        intro empty
        have nonempty : 0 < envs'.val.length := by simpa [henvs'Val] using (show 0 < en.s.envs.val.length by omega)
        simp [en', empty] at nonempty⟩ }
  have hinv' : Inv W G Δ en' :=
    { intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl rfl
      levels := hinv.levels
      clearable := hcl'
      localEvalClearable := hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := henvsRead'
      envOrigin := henvOrigin'
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }
  exact ⟨hinv', hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx
      (envs := by
        intro base g live marks pre
        apply Region.write_suffix pre.envs
        rw [cast_u32_usize_val]
        have le : (UScalar.cast .U32 g.envs_mark).val ≤ env1.val := (guard g live).2
        rw [marks.envs] at le
        have lt : base.envs.val.length < 2 ^ 32 := by
          have bound : en.s.envs.val.length ≤ 2 ^ 32 - 1 := by
            simpa [U32.max, U32.numBits] using hinv.clearable.envsBound
          have := pre.envs.length_le
          omega
        change ((alloc.vec.Vec.len base.envs).bv.setWidth 32).toNat ≤ env1.val at le
        have len : (alloc.vec.Vec.len base.envs).bv.toNat = base.envs.val.length := by
          change (alloc.vec.Vec.len base.envs).val = _
          simp [alloc.vec.Vec.len]
        rw [BitVec.toNat_setWidth, len, Nat.mod_eq_of_lt lt] at le
        exact le)
      (tables := by intro g hg _; rw [(guard g hg).1]; rfl)⟩

private theorem array_index_range_to_val_k {α : Type} {n : Usize} {a : Array α n} {e : Usize} {sl : Slice α}
    (h : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := e } = ok sl) :
    e.val ≤ n.val ∧ sl.val = a.val.take e.val := by
  rw [Array.index_SliceIndexRangeToUsizeSlice] at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at h
  split at h
  · rename_i hle
    cases Result.ok_injective h
    have hle' : e.val ≤ a.val.length := by simpa [Array.to_slice, Slice.len] using hle
    exact ⟨a.property ▸ hle', by simp [Array.to_slice, List.slice]⟩
  · simp at h

private theorem envId_ne_true {a b : nbe.EnvId}
    (h : core.cmp.PartialEq.ne.trait_default nbe.EnvId.Insts.CoreCmpPartialEqEnvId a b = ok true) :
    a ≠ b := by
  intro heq; subst heq
  unfold core.cmp.PartialEq.ne.trait_default nbe.EnvId.Insts.CoreCmpPartialEqEnvId
    nbe.EnvId.Insts.CoreCmpPartialEqEnvId.eq at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  have hb0Eq : b0 = true := by simpa using Result.ok_injective hb0
  subst hb0Eq
  cases Result.ok_injective h

/-- Postcondition for `prune` and `masked_key` (non-inline to avoid dependent `match` capture). -/
def PrunedKeyOk (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) (env1 : nbe.EnvId)
    (m : U64) (σ : CEnv) (r : core.result.Result nbe.EnvId nbe.Fail) (en' : nbe.Engine) : Prop :=
  ∃ G', EnginePost W G Δ en en' G' ∧
    match r with
    | .Err f => FailureIn W G' Δ en' f
    | .Ok f =>
      ∃ σ', EnvRep (EngineRd en') f σ' ∧
        σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
        (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = σ.cell i) ∧
        UsableBy (G.handles.env env1) (G'.handles.env f)

/-- Specification for `nbe.Engine.prune`: produces a pruned frame `f` representing `σ`
masked by `m`, preserving `EnginePost` on both `Ok` and `Err`. -/
theorem prune_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {m : U64}
    {σ : CEnv} {r : core.result.Result nbe.EnvId nbe.Fail}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (h : nbe.Engine.prune en env1 m = ok (r, en')) :
    PrunedKeyOk W G Δ en env1 m σ r en' := by
  unfold nbe.Engine.prune at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hnodeGet := vec_index_usize_eq_k hnode
  rw [cast_u32_usize_val] at hnodeGet
  have hnodeAt : (EngineRd en).envAt env1 = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hnodeGet]
  have hsubR : (EngineRd en).SubstOptReads node.subst σ.substOpt := by
    obtain ⟨nd, hnd, hsr, _⟩ := hrep.nodeOpt
    rw [hnodeAt] at hnd; cases hnd; exact hsr
  let i2 := U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros m)
  obtain ⟨hi2Le64, hmLtPow⟩ := u64_leading_zeros_bound m
  by_cases hgt : i2 > node.len
  · dsimp only [i2] at hgt
    simp only [hgt, ↓reduceIte] at h
    obtain ⟨⟨f, self1⟩, hf, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨G, EnginePost.of_fail_str hinv hf, (by receipt)⟩
  · dsimp only [i2] at hgt
    simp only [hgt, ↓reduceIte] at h
    have hi2LeNode : i2.val ≤ node.len.val := by have : ¬ (node.len.val < i2.val) := hgt; omega
    have hmLtNode : m.val < 2 ^ node.len.val :=
      Nat.lt_of_lt_of_le hmLtPow (Nat.pow_le_pow_right (by omega) hi2LeNode)
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsSpec :
        (∃ self1 f G' σ' fnd, s = .inl (self1, f) ∧
          EnginePost W G Δ en self1 G' ∧
          EnvRep (EngineRd self1) f σ' ∧
          self1.s.envs.val[f.val]? = some fnd ∧
          frameWord fnd.link ≠ nbe.NONE ∧ isDenseFrameWord (frameWord fnd.link) = false ∧
          fnd.len.val ≤ 64 ∧ fnd.presence = m ∧
          σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
          (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = σ.cell i) ∧
          UsableBy (G.handles.env env1) (G'.handles.env f)) ∨
        (∃ f self1, s = .inr (.Err f, self1) ∧ EnginePost W G Δ en self1 G ∧ FailureIn W G Δ self1 f) := by
      have hcollectBranch : ∀ (cap : Usize) (hcap64 : cap.val ≤ 64)
          (hfit : (maskIndices 64 m.val).length ≤ cap.val)
          (s0 : _root_.Sum (nbe.Engine × nbe.EnvId) (core.result.Result nbe.EnvId nbe.Fail × nbe.Engine)),
          (let stack := Array.repeat cap nbe.UNUSED
           let (s2, to_slice_mut_back) := Array.to_slice_mut stack
           do
             let (r0, s3) ← nbe.Engine.collect_values_slice en env1 m s2
             match r0 with
             | .Ok cnt =>
               let stack1 := to_slice_mut_back s3
               let s4 ← core.array.Array.index
                 (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice nbe.V))
                 stack1 { «end» := cnt }
               let (f, self1) ← nbe.Engine.intern_frame en node.subst m s4
               ok (.inl (self1, f))
             | .Err err =>
               let (f, self1) ← nbe.Engine.fail_lookup en err
               ok (.inr (.Err f, self1))) = ok s0 →
          (∃ self1 f G' σ' fnd, s0 = .inl (self1, f) ∧
            EnginePost W G Δ en self1 G' ∧
            EnvRep (EngineRd self1) f σ' ∧
            self1.s.envs.val[f.val]? = some fnd ∧
            frameWord fnd.link ≠ nbe.NONE ∧ isDenseFrameWord (frameWord fnd.link) = false ∧
            fnd.len.val ≤ 64 ∧ fnd.presence = m ∧
            σ'.substOpt = σ.substOpt ∧ σ'.Restricts σ ∧
            (∀ i, i < 64 → m.val.testBit i = true → σ'.cell i = σ.cell i) ∧
            UsableBy (G.handles.env env1) (G'.handles.env f)) ∨
          (∃ f self1, s0 = .inr (.Err f, self1) ∧ EnginePost W G Δ en self1 G ∧ FailureIn W G Δ self1 f) := by
        intro cap hcap64 hfit s0 hb
        obtain ⟨⟨r0, s3⟩, hcoll, hb⟩ := bind_eq_ok hb
        cases r0 with
        | Err err =>
          obtain ⟨⟨f, self1⟩, hf, hb⟩ := bind_eq_ok hb
          cases Result.ok_injective hb
          exact .inr ⟨f, self1, rfl, EnginePost.of_fail_lookup hinv hf, (by receipt)⟩
        | Ok cnt =>
          obtain ⟨s4, hs4, hb⟩ := bind_eq_ok hb
          obtain ⟨⟨f, self1⟩, hintern, hb⟩ := bind_eq_ok hb
          cases Result.ok_injective hb
          have hstackLen : (Array.repeat cap nbe.UNUSED).to_slice.val.length = cap.val := by
            simp [Array.to_slice, Array.repeat]
          obtain ⟨hs3Len, hcntEq, hs3At⟩ :=
            collect_values_slice_spec hinv.cache.envChain hinv.envsRead hnodeGet hmLtNode
              (hstackLen ▸ hcap64) (hstackLen ▸ hfit) hcoll
          have hbackVal : ((Array.repeat cap nbe.UNUSED).from_slice s3).val = s3.val := by
            have hlenEq : s3.val.length = cap.val := hs3Len.trans hstackLen
            simp [Array.from_slice, hlenEq]
          obtain ⟨_, hs4Val⟩ := array_index_range_to_val_k hs4
          rw [hbackVal] at hs4Val
          have hs4Len : s4.val.length = (maskIndices 64 m.val).length := by
            rw [hs4Val, List.length_take, hs3Len, hstackLen, hcntEq]; omega
          have hcells : ∀ (k : Nat) (hk : k < s4.val.length),
              EnvHasCell (EngineRd en) env1 ((maskIndices 64 m.val)[k]'(hs4Len ▸ hk)) (s4.val[k]'hk) := by
            intro k hk
            have hkMask : k < (maskIndices 64 m.val).length := hs4Len ▸ hk
            have hkCnt : k < cnt.val := by omega
            obtain ⟨v, hv, hcell⟩ := hs3At k hkMask
            have hvS4 : s4.val[k]'hk = v := by
              have h1 : s4.val[k]? = some v := by rw [hs4Val, List.getElem?_take_of_lt hkCnt]; exact hv
              rw [List.getElem?_eq_getElem hk] at h1; exact Option.some.inj h1
            rw [hvS4]; exact hcell
          obtain ⟨G', σ', fnd, hpost1, hrepF, hfGet, hfsNe, hnotDense, hlen64, hmF, hsubEq, hres, hag, hu⟩ :=
            intern_frame_spec hinv hrep hallow hsubR hs4Len hcells hintern
          exact .inl ⟨self1, f, G', σ', fnd, rfl, hpost1, hrepF, hfGet, hfsNe, hnotDense,
            hlen64, hmF, hsubEq, hres, hag, hu⟩
      by_cases hm0 : m = 0#u64
      · subst hm0
        simp only [↓reduceIte] at hs
        obtain ⟨⟨f, self1⟩, hintern, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        have hlen0 : (Array.to_slice (Std.Array.empty nbe.V)).val.length = (maskIndices 64 (0#u64).val).length := by
          simp [Array.to_slice, Std.Array.empty, maskIndices]
        obtain ⟨G', σ', fnd, hpost1, hrepF, hfGet, hfsNe, hnotDense, hlen64, hmF, hsubEq, hres, hag, hu⟩ :=
          intern_frame_spec hinv hrep hallow hsubR hlen0 (fun k hk => by simp [Array.to_slice, Std.Array.empty] at hk) hintern
        exact .inl ⟨self1, f, G', σ', fnd, rfl, hpost1, hrepF, hfGet, hfsNe, hnotDense,
          hlen64, hmF, hsubEq, hres, hag, hu⟩
      · simp only [hm0, ↓reduceIte] at hs
        obtain ⟨bPow, hbPow, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        have hs1Eq : s1 = s := by cases s1 <;> exact Result.ok_injective hs
        subst hs1Eq
        have hbPowIff := u64_is_power_of_two_eq hbPow
        cases bPow with
        | true =>
          simp only [↓reduceIte] at hs1
          obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨r0, self1⟩, hlk, hs1⟩ := bind_eq_ok hs1
          cases r0 with
          | Err e =>
            cases Result.ok_injective hs1
            unfold nbe.Engine.lookup at hlk
            obtain ⟨_, _, hlk⟩ := bind_eq_ok hlk
            obtain ⟨r1, _, hlk⟩ := bind_eq_ok hlk
            cases r1 with
            | Ok _ => cases (Prod.mk.inj (Result.ok_injective hlk)).1
            | Err err =>
              obtain ⟨⟨f0, self2⟩, hf, hlk⟩ := bind_eq_ok hlk
              obtain ⟨hErr, rfl⟩ := Prod.mk.inj (Result.ok_injective hlk)
              cases hErr
              exact .inr ⟨f0, self2, rfl, EnginePost.of_fail_lookup hinv hf, (by receipt)⟩
          | Ok val =>
            obtain ⟨⟨f, self2⟩, hintern1, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            have hself1 : self1 = en ∧ EnvHasCell (EngineRd en) env1 i3.val val := by
              unfold nbe.Engine.lookup at hlk
              obtain ⟨vw, hvw, hlk⟩ := bind_eq_ok hlk
              obtain ⟨r1, hr1, hlk⟩ := bind_eq_ok hlk
              cases r1 with
              | Err err =>
                obtain ⟨⟨_, _⟩, _, hlk⟩ := bind_eq_ok hlk
                cases (Prod.mk.inj (Result.ok_injective hlk)).1
              | Ok val1 =>
                obtain ⟨hOk, hEq⟩ := Prod.mk.inj (Result.ok_injective hlk)
                cases hOk; subst hEq
                exact ⟨rfl, (view_lookup_spec hvw hinv.cache.envChain hrep hr1).1⟩
            obtain ⟨rfl, hcell⟩ := hself1
            obtain ⟨idx, hmPow⟩ := hbPowIff.mp rfl
            have hidx64 : idx < 64 := by
              by_contra hge
              have hpow : 2 ^ 64 ≤ 2 ^ idx := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
              have hb : m.val < 2 ^ 64 := m.hBounds
              omega
            have hi3Val : i3.val = idx := by
              have htz := u64_trailing_zeros_val hi3
              have hmPos : 0 < m.val := by rw [hmPow]; exact Nat.two_pow_pos idx
              have hclear := maskIndices_clear (width := 64) m.hBounds hmPos
              rw [hmPow] at htz
              rw [hmPow, maskIndices_pow2 hidx64] at hclear
              have hhd := (List.cons.inj hclear).1
              omega
            rw [hi3Val] at hcell
            obtain ⟨G', σ', fnd, hpost1, hrepF, hfGet, hfsNe, hnotDense, hlen64, hmF, hsubEq, hres, hag, hu⟩ :=
              intern_frame_one_spec hinv hrep hallow hsubR hidx64 hmPow hcell hintern1
            exact .inl ⟨self2, f, G', σ', fnd, rfl, hpost1, hrepF, hfGet, hfsNe, hnotDense,
              hlen64, hmF, hsubEq, hres, hag, hu⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hs1
          obtain ⟨i3, hi3, hs1⟩ := bind_eq_ok hs1
          have hi3Val := u64_count_ones_eq_maskIndices_len hi3
          by_cases hle8 : i3 <= 8#u32
          · simp only [hle8, ↓reduceIte] at hs1
            have hfit8 : (maskIndices 64 m.val).length ≤ (8#usize).val := by
              have : i3.val ≤ 8 := hle8; rw [← hi3Val]; exact this
            exact hcollectBranch 8#usize (by decide) hfit8 s1 hs1
          · simp only [hle8, ↓reduceIte] at hs1
            have hfit64 : (maskIndices 64 m.val).length ≤ (64#usize).val := by
              simpa [maskIndices] using List.length_filter_le (m.val.testBit ·) (List.range 64)
            exact hcollectBranch 64#usize (by decide) hfit64 s1 hs1
    rcases hsSpec with ⟨self1, f, G', σ', fnd, rfl, hpost1, hrepF, hfGet, hfsNe, hnotDense,
        hlen64, hmF, hsubEq, hres, hag, hu⟩ | ⟨f, self1, rfl, hpostF, hfailF⟩
    · obtain ⟨enNode, henNode, h⟩ := bind_eq_ok h
      have henNodeGet := vec_index_usize_eq_k henNode
      rw [cast_u32_usize_val] at henNodeGet
      simp only [nbe.region.Engine.in_region, bind_ok] at h
      split at h
      · obtain ⟨i, mark, h⟩ := bind_eq_ok h
        split at h
        · rename_i ge
          obtain ⟨⟨en1, back⟩, hmut, h⟩ := bind_eq_ok h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨rfl, hback⟩ := vec_index_mut_usize_eq_k (by rwa [cast_u32_usize_val]) hmut
          subst hback
          have hpost2 := Inv.setPruned hpost1.inv (pc' := self1.s.pruned_cache)
            (by
              intro g live
              simp only [nbe.region.Engine.active_envs_mark, live, core.option.Option.as_ref, bind_ok,
                core.option.Option.map_or,
                nbe.region.Engine.active_envs_mark.closure.Insts.CoreOpsFunctionFnOnceTupleShared2BoxRegionFrameU32.call_once] at mark
              have eq : UScalar.cast .U32 g.envs_mark = i := Result.ok_injective mark
              exact ⟨rfl, eq.symm ▸ ge⟩) henNodeGet (hrep.mono hpost1.ext) hrepF hfGet
            hfsNe hnotDense hlen64 hsubEq hres (hmF ▸ hag) (by rw [hpost1.ghost.envOrigin hrep]; exact hu)
            (fun _ hsl => .inr (.inl hsl))
          exact ⟨G', hpost1.trans hpost2, σ', hrepF.mono hpost2.ext, hsubEq, hres, hag, hu⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact ⟨G', hpost1, σ', hrepF, hsubEq, hres, hag, hu⟩
      rename_i idle
      have off : self1.region = none := by
        cases eq : self1.region with
        | none => rfl
        | some g => exact False.elim (idle (by rw [eq]; rfl))
      obtain ⟨bPr, hbPr, h⟩ := bind_eq_ok h
      cases bPr with
      | true =>
        simp only [↓reduceIte] at h
        have hprNe : enNode.pruned ≠ nbe.ROOT := envId_ne_true hbPr
        obtain ⟨en1, _, h⟩ := bind_eq_ok h
        obtain ⟨pc1, hpc1, h⟩ := bind_eq_ok h
        obtain ⟨⟨en2, back⟩, hmut, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨rfl, hback⟩ := vec_index_mut_usize_eq_k (by rwa [cast_u32_usize_val]) hmut
        subst hback
        have hpcSpec : ∀ sl ∈ pc1.slots.val,
            (sl.env = nbe.ROOT ∧ sl.pruned = nbe.ROOT) ∨
            sl ∈ self1.s.pruned_cache.slots.val ∨
            (sl = { env := env1, pruned := en2.pruned } ∧ en2.pruned ≠ nbe.ROOT) := by
          intro sl hsl
          rcases pruned_cache_insert_spec hpc1 sl hsl with h0 | hold | rfl
          · exact .inl h0
          · exact .inr (.inl hold)
          · exact .inr (.inr ⟨rfl, hprNe⟩)
        have hpost2 := Inv.setPruned hpost1.inv (by intro g hg; rw [off] at hg; cases hg) henNodeGet (hrep.mono hpost1.ext) hrepF hfGet
          hfsNe hnotDense hlen64 hsubEq hres (hmF ▸ hag) (by rw [hpost1.ghost.envOrigin hrep]; exact hu) hpcSpec
        exact ⟨G', hpost1.trans hpost2, σ', hrepF.mono hpost2.ext, hsubEq, hres, hag, hu⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨en1, back⟩, hmut, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨rfl, hback⟩ := vec_index_mut_usize_eq_k (by rwa [cast_u32_usize_val]) hmut
        subst hback
        have hpost2 := Inv.setPruned hpost1.inv (by intro g hg; rw [off] at hg; cases hg) henNodeGet (hrep.mono hpost1.ext) hrepF hfGet
          hfsNe hnotDense hlen64 hsubEq hres (hmF ▸ hag) (by rw [hpost1.ghost.envOrigin hrep]; exact hu)
          (fun _ hsl => .inr (.inl hsl))
        exact ⟨G', hpost1.trans hpost2, σ', hrepF.mono hpost2.ext, hsubEq, hres, hag, hu⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨G, hpostF, hfailF⟩

/-- Specification for `nbe.Engine.masked_key`: returns a pruned key environment representing `σ`
masked by `m`, hitting `env1` itself, `node.pruned`, `s.pruned_cache`, or calling `prune`. -/
theorem masked_key_spec {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {m : U64}
    {σ : CEnv} {r : core.result.Result nbe.EnvId nbe.Fail}
    (hinv : Inv W G Δ en)
    (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ)
    (h : nbe.Engine.masked_key en env1 m = ok (r, en')) :
    PrunedKeyOk W G Δ en env1 m σ r en' := by
  unfold nbe.Engine.masked_key at h
  simp only [lift, bind_ok] at h
  obtain ⟨node, hnode, h⟩ := bind_eq_ok h
  have hnodeGet := vec_index_usize_eq_k hnode
  rw [cast_u32_usize_val] at hnodeGet
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    obtain ⟨r0, en0⟩ := p
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    by_cases hmp : m = node.presence
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hmp)] at hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      have hsEq : s1 = .inr (r0, en0) := by
        cases s1
        · cases Result.ok_injective hs
        · exact Result.ok_injective hs
      subst hsEq
      by_cases hle64 : node.len <= 64#u32
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hle64)] at hs1
        obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
        cases b with
        | true => cases Result.ok_injective hs1
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs1))
          exact ⟨G, EnginePost.refl hinv, σ, hrep, rfl, ⟨rfl, fun _ _ hc => hc⟩, fun _ _ _ => rfl, .refl _⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hle64)] at hs1; cases Result.ok_injective hs1
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hmp)] at hs; cases Result.ok_injective hs
  | inl _ =>
    have hnotFast : ¬ (m = node.presence ∧ node.len ≤ 64#u32 ∧ isDenseFrameWord (frameWord node.link) = false) := by
      rintro ⟨hmp, hle64, hnotDense⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hmp)] at hs
      obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      rw [ite_eq_left_of_eq_true _ _ (eq_true hle64)] at hs1
      obtain ⟨b, hb, hs1⟩ := bind_eq_ok hs1
      have hbFalse : b = false := (env_node_is_dense_spec hb).trans hnotDense
      subst hbFalse
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      cases Result.ok_injective hs
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact prune_spec hinv hrep hallow h
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨enP, henP, h⟩ := bind_eq_ok h
      have henPGet := vec_index_usize_eq_k henP
      rw [cast_u32_usize_val] at henPGet
      by_cases hpeq : enP.presence = m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpeq)] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨σ0, σ', pnd, hrep0, hrepP, hpndAt, _, _, _, hsubEq, hres, hag, hu⟩ :=
          hinv.cache.keyEnv.pruned.1 env1 node hnodeGet (envId_ne_true hb)
        have hσEq : σ0 = σ := Reads.functional hrep0 hrep
        subst hσEq
        have hpndEq : pnd = Rd.EnvCore.ofNode enP := by
          have : (EngineRd en).envAt node.pruned = some (Rd.EnvCore.ofNode enP) := by simp [Rd.envAt, henPGet]
          rw [this] at hpndAt; exact Option.some.inj hpndAt.symm
        subst hpndEq
        exact ⟨G, EnginePost.refl hinv, σ', hrepP, hsubEq, hres, hpeq ▸ hag, hu⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpeq)] at h
        obtain ⟨o, ho, h⟩ := bind_eq_ok h
        cases o with
        | none => exact prune_spec hinv hrep hallow h
        | some f =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          obtain ⟨sl, hslMem, hEnvEq, hfEq, enC, henCGet, henCPres⟩ := pruned_cache_get_spec ho
          by_cases hfRoot : f = nbe.ROOT
          · have hSlPr : sl.pruned = nbe.ROOT := hfEq.trans hfRoot
            have hEnvRoot : env1 = nbe.ROOT := hEnvEq.symm.trans ((hinv.cache.keyEnv.pruned.2 sl hslMem).1 hSlPr)
            subst hEnvRoot; subst hfRoot
            rw [hnodeGet] at henCGet; cases henCGet
            obtain ⟨rn, hrnAt, hrnFs, hrnLen, _⟩ := hinv.cache.substRoots.1
            have hrnEq : rn = Rd.EnvCore.ofNode node := by
              have : (EngineRd en).envAt nbe.ROOT = some (Rd.EnvCore.ofNode node) := by simp [Rd.envAt, hnodeGet]
              rw [this] at hrnAt; exact Option.some.inj hrnAt.symm
            subst hrnEq
            have hlen0 : node.len = 0#u32 := hrnLen
            have hfsNone : frameWord node.link = nbe.NONE := hrnFs
            exact absurd ⟨henCPres.symm, by rw [hlen0]; decide, by rw [hfsNone]; simp [isDenseFrameWord]⟩ hnotFast
          · have hSlPrNe : sl.pruned ≠ nbe.ROOT := hfEq.symm ▸ hfRoot
            obtain ⟨σ0, σ', pnd, hrep0, hrepP, hpndAt, _, _, _, hsubEq, hres, hag, hu⟩ :=
              (hinv.cache.keyEnv.pruned.2 sl hslMem).2 hSlPrNe
            rw [hEnvEq] at hrep0 hu; rw [hfEq] at hrepP hpndAt hu
            have hσEq : σ0 = σ := Reads.functional hrep0 hrep
            subst hσEq
            have hpndEq : pnd = Rd.EnvCore.ofNode enC := by
              have : (EngineRd en).envAt f = some (Rd.EnvCore.ofNode enC) := by simp [Rd.envAt, henCGet]
              rw [this] at hpndAt; exact Option.some.inj hpndAt.symm
            subst hpndEq
            exact ⟨G, EnginePost.refl hinv, σ', hrepP, hsubEq, hres, henCPres ▸ hag, hu⟩

end Layered.Nbe.Physical
