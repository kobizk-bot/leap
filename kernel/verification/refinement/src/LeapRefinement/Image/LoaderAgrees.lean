module

public import Kernel
public import LeapRefinement.Image.Directory
public import LeapRefinement.Image.DirectoryLaid
public import LeapRefinement.Image.Records
public import LeapRefinement.Image.PageCache
public import LeapRefinement.Fixpoint
import all Aeneas.Std.Alloc.Vec.IntoIter

/-!
# The extracted loader agrees with the directory reading

`Kernel.flat.read_directory`, the envelope and directory checks of `flat.rs::Image::load` as
extracted, returns on every byte slice, and on a 64-bit target what it returns is what
`loadDirectory` gives on the same bytes (`read_directory_spec`): the same layout on acceptance, the
corresponding error on rejection. The directory loop is `loop_spec`, by induction on the sections
left; the checks after it are its base case.

The accepting continuation of `Image::from_mapped` after the alignment check succeeds
(`from_mapped_tail_spec`) returns the image of that directory: its count and each section the
backing's range (`ImageOf`). The accessors of such an image read the file through `Mapped::read` as
the reading does: a section's bytes are the file's range of it (`section_bytes_spec`), its `u32`
and `u64` words are `u32At` and `u64At` (`u32s_spec`, `u64s_spec`), and its record count is the
directory's (`records_spec`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result

/-- The bytes of a slice. -/
def bytesOf (all : Slice U8) : ByteArray := ⟨(all.val.map fun x => UInt8.ofNat x.val).toArray⟩

theorem bytesOf_size (all : Slice U8) : (bytesOf all).size = all.val.length := by
  simp [bytesOf, ByteArray.size]

theorem bytesOf_get (all : Slice U8) {i : Nat} (h : i < all.val.length) :
    ((bytesOf all).get! i).toNat = all.val[i].val := by
  have hi : i < all.val.length := h
  simp [bytesOf, ByteArray.get!, hi]

/-- The bytes of a slice's range, read through its byte view. -/
theorem bytesAt_bytesOf (all : Slice U8) (pos len : Nat) :
    bytesAt (bytesOf all) pos len =
      if pos + len ≤ all.val.length then
        some ((all.val.slice pos (pos + len)).map fun x => UInt8.ofNat x.val)
      else none := by
  unfold bytesAt
  rw [bytesOf_size]
  split
  · rename_i h
    congr 1
    apply List.ext_getElem
    · simp [List.slice]; omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hi : pos + i < all.val.length := by simp at h1; omega
      rw [← UInt8.toNat_inj, bytesOf_get all hi]
      simp [List.slice]
  · rfl

/-- A little-endian word of a slice, read through its byte view. -/
theorem leNat_bytesOf (all : Slice U8) (pos : Nat) :
    leNat (bytesOf all) pos 8 =
      if h : pos + 8 ≤ all.val.length then
        some (all.val[pos].val + 256 * (all.val[pos + 1].val + 256 * (all.val[pos + 2].val +
          256 * (all.val[pos + 3].val + 256 * (all.val[pos + 4].val + 256 * (all.val[pos + 5].val +
          256 * (all.val[pos + 6].val + 256 * all.val[pos + 7].val)))))))
      else none := by
  unfold leNat
  rw [bytesOf_size]
  split
  · rename_i h
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
      List.foldr_nil]
    rw [bytesOf_get all (by omega), bytesOf_get all (by omega), bytesOf_get all (by omega),
      bytesOf_get all (by omega), bytesOf_get all (by omega), bytesOf_get all (by omega),
      bytesOf_get all (by omega), bytesOf_get all (by omega)]
    simp only [Nat.add_zero, Nat.mul_zero]
  · rename_i h
    simp

/-- `flat::take`: the `len` bytes at the cursor and the advanced cursor, or a short read. -/
theorem take_eq (all : Slice U8) (pos len : Usize) :
    ∃ r pos', Kernel.flat.take all pos len = ok (r, pos') ∧
      if pos.val + len.val ≤ all.val.length then
        ∃ s, r = .Ok s ∧ s.val = all.val.slice pos.val (pos.val + len.val) ∧
          pos'.val = pos.val + len.val
      else r = .Err .Eof := by
  have hadd := Usize.checked_add_bv_spec pos len
  have hlen := Slice.len_val all
  have hmax := Slice.length_ineq all
  unfold Kernel.flat.take
  split at hadd
  · rename_i z hz
    obtain ⟨-, hzv, -⟩ := hadd
    simp only [hz, lift, Std.bind_ok, core.option.Option.ok_or_some]
    by_cases hb : z > Slice.len all
    · have : ¬ pos.val + len.val ≤ all.val.length := by scalar_tac
      simp only [hb, ↓reduceIte, this]
      exact ⟨_, _, rfl, rfl⟩
    · have hle : pos.val + len.val ≤ all.val.length := by scalar_tac
      simp only [hb, ↓reduceIte, hle, core.slice.index.Slice.index,
        core.slice.index.SliceIndexRangeUsizeSlice.index]
      have hc : pos ≤ z ∧ z ≤ all.val.length := by scalar_tac
      simp only [hc, and_self, ↓reduceIte, Std.bind_ok]
      exact ⟨_, _, rfl, _, rfl, by simp [hzv], hzv⟩
  · rename_i hz
    simp only [hz, lift, Std.bind_ok, core.option.Option.ok_or_none]
    have : ¬ pos.val + len.val ≤ all.val.length := by scalar_tac
    simp only [this, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩

/-- Or-ing a number in at a shift past an accumulator adds it at that weight. -/
theorem or_shl_add (acc a k : Nat) (h : acc < 2 ^ k) : acc ||| (a <<< k) = acc + a * 2 ^ k := by
  rw [Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]; omega

/-- A byte widened to a word and shifted left by at most `w - 8` bits keeps its bits. -/
theorem shl_byte_val {ty : UScalarTy} (x : U8) (s : I32) (k : Nat)
    (hs : s.bv.toNat % ty.numBits = k) (hk : k + 8 ≤ ty.numBits) :
    (Std.UScalar.wrapping_shl_IScalar (UScalar.cast ty x) s).val = x.val <<< k := by
  have hx : x.val < 2 ^ 8 := by have := x.hBounds; simpa [UScalarTy.numBits] using this
  have hc : (UScalar.cast ty x).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [UScalar.val, UScalar.wrapping_shl_IScalar_bv_eq, hs] at hc ⊢
  change ((UScalar.cast ty x).bv <<< k).toNat = _
  rw [BitVec.toNat_shiftLeft, hc]
  apply Nat.mod_eq_of_lt
  rw [Nat.shiftLeft_eq]
  calc x.bv.toNat * 2 ^ k < 2 ^ 8 * 2 ^ k := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
    _ = 2 ^ (8 + k) := by rw [Nat.pow_add]
    _ ≤ 2 ^ ty.numBits := Nat.pow_le_pow_right (by decide) (by omega)

/-- The value `flat::word` assembles from eight bytes. -/
theorem le8_val (x0 x1 x2 x3 x4 x5 x6 x7 : U8) :
    ((((((((UScalar.cast .U64 x0 |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x1) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x2) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x3) 24#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x4) 32#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x5) 40#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x6) 48#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 x7) 56#i32)).val =
    x0.val + 256 * (x1.val + 256 * (x2.val + 256 * (x3.val + 256 * (x4.val + 256 * (x5.val +
      256 * (x6.val + 256 * x7.val)))))) := by
  have b0 : x0.val < 2 ^ 8 := by have := x0.hBounds; simpa [UScalarTy.numBits] using this
  have b1 : x1.val < 2 ^ 8 := by have := x1.hBounds; simpa [UScalarTy.numBits] using this
  have b2 : x2.val < 2 ^ 8 := by have := x2.hBounds; simpa [UScalarTy.numBits] using this
  have b3 : x3.val < 2 ^ 8 := by have := x3.hBounds; simpa [UScalarTy.numBits] using this
  have b4 : x4.val < 2 ^ 8 := by have := x4.hBounds; simpa [UScalarTy.numBits] using this
  have b5 : x5.val < 2 ^ 8 := by have := x5.hBounds; simpa [UScalarTy.numBits] using this
  have b6 : x6.val < 2 ^ 8 := by have := x6.hBounds; simpa [UScalarTy.numBits] using this
  have b7 : x7.val < 2 ^ 8 := by have := x7.hBounds; simpa [UScalarTy.numBits] using this
  have c0 : (UScalar.cast .U64 x0).val = x0.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [UScalar.val_or, c0,
    shl_byte_val (ty := .U64) x1 8#i32 8 (by decide) (by decide), shl_byte_val (ty := .U64) x2 16#i32 16 (by decide) (by decide),
    shl_byte_val (ty := .U64) x3 24#i32 24 (by decide) (by decide), shl_byte_val (ty := .U64) x4 32#i32 32 (by decide) (by decide),
    shl_byte_val (ty := .U64) x5 40#i32 40 (by decide) (by decide), shl_byte_val (ty := .U64) x6 48#i32 48 (by decide) (by decide),
    shl_byte_val (ty := .U64) x7 56#i32 56 (by decide) (by decide)]
  simp (disch := omega) only [or_shl_add]
  omega

/-- The value the hint directory's last offset is assembled to from four bytes. -/
theorem le4_val (x0 x1 x2 x3 : U8) :
    (((UScalar.cast .U32 x0 |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 x1) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 x2) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 x3) 24#i32).val =
    x0.val + 256 * (x1.val + 256 * (x2.val + 256 * x3.val)) := by
  have b0 : x0.val < 2 ^ 8 := by have := x0.hBounds; simpa [UScalarTy.numBits] using this
  have b1 : x1.val < 2 ^ 8 := by have := x1.hBounds; simpa [UScalarTy.numBits] using this
  have b2 : x2.val < 2 ^ 8 := by have := x2.hBounds; simpa [UScalarTy.numBits] using this
  have b3 : x3.val < 2 ^ 8 := by have := x3.hBounds; simpa [UScalarTy.numBits] using this
  have c0 : (UScalar.cast .U32 x0).val = x0.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  simp only [UScalar.val_or, c0,
    shl_byte_val (ty := .U32) x1 8#i32 8 (by decide) (by decide), shl_byte_val (ty := .U32) x2 16#i32 16 (by decide) (by decide),
    shl_byte_val (ty := .U32) x3 24#i32 24 (by decide) (by decide)]
  simp (disch := omega) only [or_shl_add]
  omega

/-- A little-endian four-byte number of a slice, read through its byte view. -/
theorem leNat4_bytesOf (all : Slice U8) (pos : Nat) :
    leNat (bytesOf all) pos 4 =
      if h : pos + 4 ≤ all.val.length then
        some (all.val[pos].val + 256 * (all.val[pos + 1].val + 256 * (all.val[pos + 2].val +
          256 * all.val[pos + 3].val)))
      else none := by
  unfold leNat
  rw [bytesOf_size]
  split
  · rename_i h
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
      List.foldr_nil]
    rw [bytesOf_get all (by omega), bytesOf_get all (by omega), bytesOf_get all (by omega),
      bytesOf_get all (by omega)]
    simp only [Nat.add_zero, Nat.mul_zero]
  · rename_i h
    simp

/-- `flat::word`: the little-endian word at the cursor and the advanced cursor, or a short read. -/
theorem word_eq (all : Slice U8) (pos : Usize) :
    ∃ r pos', Kernel.flat.word all pos = ok (r, pos') ∧
      match leNat (bytesOf all) pos.val 8 with
      | some w => ∃ v : U64, r = .Ok v ∧ v.val = w ∧ pos'.val = pos.val + 8
      | none => r = .Err .Eof := by
  obtain ⟨r, pos', ht, hr⟩ := take_eq all pos 8#usize
  unfold Kernel.flat.word
  rw [ht, leNat_bytesOf]
  have h8 : (8#usize : Usize).val = 8 := rfl
  rw [h8] at hr
  split at hr
  · rename_i hle
    obtain ⟨s, rfl, hs, hp⟩ := hr
    rw [dite_eq_left hle]
    have hlen : s.val.length = 8 := by rw [hs]; simp [List.slice]; omega
    have get : ∀ k (hk : k < 8), s.val[k]? = some (all.val[pos.val + k]'(by omega)) := by
      intro k hk
      rw [hs]
      simp [List.slice, List.getElem?_drop, hk]
    have g0 := get 0 (by omega); have g1 := get 1 (by omega); have g2 := get 2 (by omega)
    have g3 := get 3 (by omega); have g4 := get 4 (by omega); have g5 := get 5 (by omega)
    have g6 := get 6 (by omega); have g7 := get 7 (by omega)
    have u0 : (0#usize : Usize).val = 0 := rfl
    have u1 : (1#usize : Usize).val = 1 := rfl
    have u2 : (2#usize : Usize).val = 2 := rfl
    have u3 : (3#usize : Usize).val = 3 := rfl
    have u4 : (4#usize : Usize).val = 4 := rfl
    have u5 : (5#usize : Usize).val = 5 := rfl
    have u6 : (6#usize : Usize).val = 6 := rfl
    have u7 : (7#usize : Usize).val = 7 := rfl
    refine ⟨.Ok (((((((UScalar.cast .U64 (all.val[pos.val + 0]'(by omega)) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 1]'(by omega))) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 2]'(by omega))) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 3]'(by omega))) 24#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 4]'(by omega))) 32#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 5]'(by omega))) 40#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 6]'(by omega))) 48#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U64 (all.val[pos.val + 7]'(by omega))) 56#i32), pos', ?_, _, rfl, ?_, hp⟩
    · simp [Slice.index_usize, Slice.getElem?_Usize_eq, u0, u1, u2, u3, u4, u5, u6, u7, g0, g1, g2, g3,
        g4, g5, g6, g7, lift]
    · rw [le8_val]
      simp only [Nat.add_zero]
  · rename_i hle
    rw [dite_eq_right hle]
    subst hr
    exact ⟨_, _, by simp only [Std.bind_ok]; rfl, rfl⟩

/-- `flat::word` as a step specification. -/
@[step] theorem word_spec (all : Slice U8) (pos : Usize) :
    Kernel.flat.word all pos ⦃ r pos' =>
      match leNat (bytesOf all) pos.val 8 with
      | some w => ∃ v : U64, r = .Ok v ∧ v.val = w ∧ pos'.val = pos.val + 8
      | none => r = .Err .Eof ⦄ := by
  obtain ⟨r, pos', h, hr⟩ := word_eq all pos
  rw [h]
  simp only [WP.spec_ok]
  exact hr

/-- `flat::take` as a step specification. -/
@[step] theorem take_spec (all : Slice U8) (pos len : Usize) :
    Kernel.flat.take all pos len ⦃ r pos' =>
      if pos.val + len.val ≤ all.val.length then
        ∃ s, r = .Ok s ∧ s.val = all.val.slice pos.val (pos.val + len.val) ∧
          pos'.val = pos.val + len.val
      else r = .Err .Eof ⦄ := by
  obtain ⟨r, pos', h, hr⟩ := take_eq all pos len
  rw [h]
  simp only [WP.spec_ok]
  exact hr

/-- Slice equality by a decidable element equality. -/
theorem sliceEq_eq {T : Type} [DecidableEq T] (cmp : core.cmp.PartialEq T T)
    (hp : ∀ x y, cmp.eq x y = ok (decide (x = y))) (a b : Slice T) :
    StdModel.sliceEq cmp a b = ok (decide (a.val = b.val)) := by
  unfold StdModel.sliceEq
  split
  · rename_i hlen
    suffices ∀ l1 l2 : List T, l1.length = l2.length →
        List.allM (fun (xy : T × T) => cmp.eq xy.1 xy.2) (l1.zip l2) = ok (decide (l1 = l2)) from
      this _ _ hlen
    intro l1
    induction l1 with
    | nil => intro l2 h; cases l2 <;> simp_all [List.allM_nil, pure]
    | cons x xs ih =>
      intro l2 h
      cases l2 with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        simp only [List.zip_cons_cons, List.allM_cons, hp]
        by_cases hxy : x = y
        · simp only [hp] at ih
          simpa [hxy] using ih ys h
        · simp [hxy, pure]
  · rename_i hlen
    congr 1
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    intro e; exact hlen (by rw [e])

theorem partialEqU8_eq (x y : U8) : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := rfl

/-- A slice's comparison with a byte array. -/
@[step] theorem ne_array_spec (val : Slice U8) {N : Usize} (a : Array U8 N) :
    core.cmp.impls.PartialEqShared.ne (Kernel.Slice.Insts.CoreCmpPartialEqArray N core.cmp.PartialEqU8)
      val a ⦃ b => b = decide (val.val ≠ a.val) ⦄ := by
  simp only [core.cmp.impls.PartialEqShared.ne,
    Slice.Insts.CoreCmpPartialEqArray.ne, Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
    sliceEq_eq _ partialEqU8_eq, Std.bind_ok, WP.spec_ok]
  simp

/-- The byte view of a list of bytes. -/
def u8s (l : List U8) : List UInt8 := l.map fun x => UInt8.ofNat x.val

theorem u8s_inj {l1 l2 : List U8} : u8s l1 = u8s l2 ↔ l1 = l2 := by
  constructor
  · intro h
    apply List.map_injective_iff.mpr _ h
    intro x y hxy
    have hx := x.hBounds; have hy := y.hBounds
    have : x.val = y.val := by
      have := congrArg UInt8.toNat hxy
      simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    exact UScalar.eq_of_val_eq this
  · rintro rfl; rfl

theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem magic_eq : u8s Kernel.flat.MAGIC.val = magic := by
  unfold Kernel.flat.MAGIC; rfl

theorem hash_eq : u8s Kernel.flat.HASH.val = hashId := by
  unfold Kernel.flat.HASH; rfl

theorem bytesAt_ok (all : Slice U8) {pos len : Nat} (h : pos + len ≤ all.val.length) {s : Slice U8}
    (hs : s.val = all.val.slice pos (pos + len)) :
    bytesAt (bytesOf all) pos len = some (u8s s.val) := by
  rw [bytesAt_bytesOf, ite_eq_left h, hs]; rfl

theorem bne_val {ty : UScalarTy} (x y : UScalar ty) : (x != y) = true ↔ x.val ≠ y.val := by
  rw [bne_iff_ne, Ne, Ne, UScalar.eq_equiv]

theorem version_val : Kernel.flat.VERSION.val = version := by
  unfold Kernel.flat.VERSION; rfl

@[step] theorem try_from_usize_spec (x : U64) :
    Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from x ⦃ r =>
      if x.val ≤ Usize.max then ∃ y : Usize, r = .Ok y ∧ y.val = x.val else r = .Err () ⦄ := by
  simp only [Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from, core.num.tryFromUScalar]
  have hm : UScalar.max .Usize = Usize.max := by simp [UScalar.max, Usize.max, Usize.numBits]
  split
  · rename_i h
    rw [hm] at h
    simp only [WP.spec_ok, h, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    simp only [Usize.max, Usize.numBits] at h
    have e : 2 ^ UScalarTy.Usize.numBits = 2 ^ System.Platform.numBits := rfl
    have := Nat.one_le_two_pow (n := System.Platform.numBits)
    omega
  · rename_i h
    rw [hm] at h
    simp only [WP.spec_ok, h, ↓reduceIte]

theorem header_spec : Kernel.flat.HEADER ⦃ h => h.val = headerLen ⦄ := by
  unfold Kernel.flat.HEADER Kernel.flat.SECTIONS
  step*
  simp_all [headerLen, sectionCount]

/-! ### The agreement -/

/-- The format a load checks against: the build's ABI fingerprint, the expected source identity
and the target's pointer-sized bounds. -/
def formatOf (source : U64 × U64) (fp : U64) : ImageFormat :=
  ⟨fp.val, (source.1.val, source.2.val), Usize.max, Isize.max.toNat, false⟩

/-- The error branch of `loadDirectory` each rejection of `read_directory` is. -/
def rejectionError : Kernel.flat.Rejection → LoadError
  | .Eof => .eof
  | .Format => .format
  | .HashOrAbi => .hashAbi
  | .Identity => .identity
  | .DeclarationCount => .countRange
  | .Size => .sizeMismatch
  | .SectionSize => .overflow
  | .Directory => .directory
  | .SectionOffset => .overflow
  | .SectionBounds => .bounds
  | .SectionCount => .countRange
  | .Counts => .counts
  | .HintIndex => .hints
  | .TableCapacity => .capacity

/-- A layout is a directory's: its declaration count, and each section's byte range. -/
def LayoutOf (l : Kernel.flat.Layout) (d : Directory) : Prop :=
  l.count.val = d.count ∧ d.counts.length = sectionCount ∧ d.offsets.length = sectionCount ∧
    ∀ i < sectionCount, l.starts.val[i]!.val = d.offsets[i]! ∧
      l.ends.val[i]!.val = d.offsets[i]! + d.counts[i]! * widths[i]!

/-- What `read_directory` returns is what `loadDirectory` gives. -/
def Agrees : core.result.Result Kernel.flat.Layout Kernel.flat.Rejection →
    Except LoadError Directory → Prop
  | .Ok l, .ok d => LayoutOf l d
  | .Err e, .error e' => rejectionError e = e'
  | _, _ => False

/-- The checks `loadDirectory` makes after the directory. -/
def tailOf (b : ByteArray) (count : Nat) (counts offsets : List Nat) (last : Nat) :
    Except LoadError Directory := do
  let d : Directory := ⟨count, counts, offsets⟩
  if last ≠ b.size ∨ ¬ countsOK d.countOf (2 ^ 32 - 1) then .error .counts
  if d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 then .error .hints
  if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
  if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
      ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
      ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
  .ok d

/-! ### Section indices -/

theorem usize_size_ge : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]

theorem sub1_mod (k S : Nat) (hk : 1 ≤ k) (hS : k < S) : (k + (S - 1)) % S = k - 1 := by
  have : k + (S - 1) = S + (k - 1) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem idx_PACKED_NODES : Kernel.flat.PACKED_NODES.wrapping_sub 1#usize = 0#usize := by
  unfold Kernel.flat.PACKED_NODES
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (1#usize : Usize).val = 1 := by scalar_tac
  have hr : (0#usize : Usize).val = 0 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_EXTRA : Kernel.flat.EXTRA.wrapping_sub 1#usize = 1#usize := by
  unfold Kernel.flat.EXTRA
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (2#usize : Usize).val = 2 := by scalar_tac
  have hr : (1#usize : Usize).val = 1 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_LEVEL_ARGS : Kernel.flat.LEVEL_ARGS.wrapping_sub 1#usize = 2#usize := by
  unfold Kernel.flat.LEVEL_ARGS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (3#usize : Usize).val = 3 := by scalar_tac
  have hr : (2#usize : Usize).val = 2 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_WIDE_MASKS : Kernel.flat.WIDE_MASKS.wrapping_sub 1#usize = 3#usize := by
  unfold Kernel.flat.WIDE_MASKS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (4#usize : Usize).val = 4 := by scalar_tac
  have hr : (3#usize : Usize).val = 3 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_NATS : Kernel.flat.NATS.wrapping_sub 1#usize = 4#usize := by
  unfold Kernel.flat.NATS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (5#usize : Usize).val = 5 := by scalar_tac
  have hr : (4#usize : Usize).val = 4 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_STRS : Kernel.flat.STRS.wrapping_sub 1#usize = 5#usize := by
  unfold Kernel.flat.STRS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (6#usize : Usize).val = 6 := by scalar_tac
  have hr : (5#usize : Usize).val = 5 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_LEVELS : Kernel.flat.LEVELS.wrapping_sub 1#usize = 6#usize := by
  unfold Kernel.flat.LEVELS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (7#usize : Usize).val = 7 := by scalar_tac
  have hr : (6#usize : Usize).val = 6 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_NAMES : Kernel.flat.NAMES.wrapping_sub 1#usize = 7#usize := by
  unfold Kernel.flat.NAMES
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (8#usize : Usize).val = 8 := by scalar_tac
  have hr : (7#usize : Usize).val = 7 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_DECLS : Kernel.flat.DECLS.wrapping_sub 1#usize = 8#usize := by
  unfold Kernel.flat.DECLS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (9#usize : Usize).val = 9 := by scalar_tac
  have hr : (8#usize : Usize).val = 8 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_WORDS : Kernel.flat.WORDS.wrapping_sub 1#usize = 9#usize := by
  unfold Kernel.flat.WORDS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (10#usize : Usize).val = 10 := by scalar_tac
  have hr : (9#usize : Usize).val = 9 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_BYTES : Kernel.flat.BYTES.wrapping_sub 1#usize = 10#usize := by
  unfold Kernel.flat.BYTES
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (11#usize : Usize).val = 11 := by scalar_tac
  have hr : (10#usize : Usize).val = 10 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_HINTS : Kernel.flat.HINTS.wrapping_sub 1#usize = 11#usize := by
  unfold Kernel.flat.HINTS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (12#usize : Usize).val = 12 := by scalar_tac
  have hr : (11#usize : Usize).val = 11 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_HINT_TABLE : Kernel.flat.HINT_TABLE.wrapping_sub 1#usize = 12#usize := by
  unfold Kernel.flat.HINT_TABLE
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (13#usize : Usize).val = 13 := by scalar_tac
  have hr : (12#usize : Usize).val = 12 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_LEVEL_TABLE : Kernel.flat.LEVEL_TABLE.wrapping_sub 1#usize = 13#usize := by
  unfold Kernel.flat.LEVEL_TABLE
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (14#usize : Usize).val = 14 := by scalar_tac
  have hr : (13#usize : Usize).val = 13 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_NAME_TABLE : Kernel.flat.NAME_TABLE.wrapping_sub 1#usize = 14#usize := by
  unfold Kernel.flat.NAME_TABLE
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (15#usize : Usize).val = 15 := by scalar_tac
  have hr : (14#usize : Usize).val = 14 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_DISPLAY_TABLE : Kernel.flat.DISPLAY_TABLE.wrapping_sub 1#usize = 15#usize := by
  unfold Kernel.flat.DISPLAY_TABLE
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (16#usize : Usize).val = 16 := by scalar_tac
  have hr : (15#usize : Usize).val = 15 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_DECL_INDEX : Kernel.flat.DECL_INDEX.wrapping_sub 1#usize = 16#usize := by
  unfold Kernel.flat.DECL_INDEX
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (17#usize : Usize).val = 17 := by scalar_tac
  have hr : (16#usize : Usize).val = 16 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_FREE_NAMES : Kernel.flat.FREE_NAMES.wrapping_sub 1#usize = 17#usize := by
  unfold Kernel.flat.FREE_NAMES
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (18#usize : Usize).val = 18 := by scalar_tac
  have hr : (17#usize : Usize).val = 17 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_FREE_BOUNDS : Kernel.flat.FREE_BOUNDS.wrapping_sub 1#usize = 18#usize := by
  unfold Kernel.flat.FREE_BOUNDS
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (19#usize : Usize).val = 19 := by scalar_tac
  have hr : (18#usize : Usize).val = 18 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem idx_BOOTSTRAP : Kernel.flat.BOOTSTRAP.wrapping_sub 1#usize = 19#usize := by
  unfold Kernel.flat.BOOTSTRAP
  apply UScalar.eq_of_val_eq
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hk : (20#usize : Usize).val = 20 := by scalar_tac
  have hr : (19#usize : Usize).val = 19 := by scalar_tac
  simp only [Usize.wrapping_sub_val_eq, h1, hk, hr]
  rw [sub1_mod _ _ (by omega) (by omega)]

theorem arr_index {α : Type} [Inhabited α] (a : Array α 20#usize) (k : Usize) (h : k.val < 20) :
    a.index_usize k = ok a.val[k.val]! := by
  have hl : a.val.length = 20 := a.property
  simp only [Array.index_usize, Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem (by omega)]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k.val < a.val.length)]

theorem arr_0 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 0#usize = ok a.val[0]! := by
  have h : (0#usize : Usize).val = 0 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_1 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 1#usize = ok a.val[1]! := by
  have h : (1#usize : Usize).val = 1 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_2 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 2#usize = ok a.val[2]! := by
  have h : (2#usize : Usize).val = 2 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_3 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 3#usize = ok a.val[3]! := by
  have h : (3#usize : Usize).val = 3 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_4 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 4#usize = ok a.val[4]! := by
  have h : (4#usize : Usize).val = 4 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_5 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 5#usize = ok a.val[5]! := by
  have h : (5#usize : Usize).val = 5 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_6 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 6#usize = ok a.val[6]! := by
  have h : (6#usize : Usize).val = 6 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_7 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 7#usize = ok a.val[7]! := by
  have h : (7#usize : Usize).val = 7 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_8 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 8#usize = ok a.val[8]! := by
  have h : (8#usize : Usize).val = 8 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_9 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 9#usize = ok a.val[9]! := by
  have h : (9#usize : Usize).val = 9 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_10 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 10#usize = ok a.val[10]! := by
  have h : (10#usize : Usize).val = 10 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_11 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 11#usize = ok a.val[11]! := by
  have h : (11#usize : Usize).val = 11 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_12 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 12#usize = ok a.val[12]! := by
  have h : (12#usize : Usize).val = 12 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_13 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 13#usize = ok a.val[13]! := by
  have h : (13#usize : Usize).val = 13 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_14 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 14#usize = ok a.val[14]! := by
  have h : (14#usize : Usize).val = 14 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_15 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 15#usize = ok a.val[15]! := by
  have h : (15#usize : Usize).val = 15 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_16 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 16#usize = ok a.val[16]! := by
  have h : (16#usize : Usize).val = 16 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_17 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 17#usize = ok a.val[17]! := by
  have h : (17#usize : Usize).val = 17 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_18 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 18#usize = ok a.val[18]! := by
  have h : (18#usize : Usize).val = 18 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_19 {α : Type} [Inhabited α] (a : Array α 20#usize) :
    a.index_usize 19#usize = ok a.val[19]! := by
  have h : (19#usize : Usize).val = 19 := by scalar_tac
  rw [arr_index a _ (by omega), h]

theorem arr_update {α : Type} (a : Array α 20#usize) (k : Usize) (h : k.val < 20) (x : α) :
    a.update k x = ok (a.set k x) := by
  have hl : a.val.length = 20 := a.property
  simp only [Array.update, Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem set_getElem! {α : Type} [Inhabited α] (a : Array α 20#usize) (k : Usize) (x : α) (j : Nat)
    (hk : k.val < 20) : (a.set k x).val[j]! = if j = k.val then x else a.val[j]! := by
  have hl : a.val.length = 20 := a.property
  simp only [List.getElem!_eq_getElem?_getD]
  by_cases h : j = k.val
  · subst h; simp [hl, hk]
  · simp [h, Ne.symm h]

theorem append_get_lt {l : List Nat} {a j : Nat} (h : j < l.length) : (l ++ [a])[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem append_get_eq {l : List Nat} {a : Nat} : (l ++ [a])[l.length]! = a := by
  simp

theorem shl_one_31_val : ((1#usize).wrapping_shl_IScalar 31#i32).val = 2 ^ 31 := by
  have := usize_size_ge
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  change (1#usize : Usize).bv.toNat = 1 at h1
  have hs : (31#i32 : I32).bv.toNat % UScalarTy.Usize.numBits = 31 := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  rw [UScalar.size_def] at this
  simp only [UScalar.val, UScalar.wrapping_shl_IScalar_bv_eq, hs]
  change ((1#usize : Usize).bv <<< 31).toNat = 2 ^ 31
  rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]

theorem u32max_val : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]

theorem u32max_usize_val : (UScalar.cast .Usize core.num.U32.MAX).val = 2 ^ 32 - 1 := by
  have := usize_size_ge
  rw [UScalar.cast_val_eq]
  have : core.num.U32.MAX.val = 2 ^ 32 - 1 := by simp [core.num.U32.MAX, U32.rMax]
  rw [this]
  rw [UScalar.size_def] at *
  exact Nat.mod_eq_of_lt (by omega)

theorem tailOf_counts {b : ByteArray} {count : Nat} {cs offs : List Nat} {last : Nat}
    (h : last ≠ b.size ∨ ¬ countsOK (Directory.countOf ⟨count, cs, offs⟩) (2 ^ 32 - 1) = true) :
    tailOf b count cs offs last = .error .counts := by
  unfold tailOf
  simp only
  rw [ite_eq_left h]
  rfl

/-- The checks after the counts, once they pass. -/
def hintsTail (b : ByteArray) (d : Directory) : Except LoadError Directory :=
  if d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 then .error .hints
  else if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
  else if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
      ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
      ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
  else .ok d

theorem tailOf_pass {b : ByteArray} {count : Nat} {cs offs : List Nat} {last : Nat}
    (h : ¬ (last ≠ b.size ∨ ¬ countsOK (Directory.countOf ⟨count, cs, offs⟩) (2 ^ 32 - 1) = true)) :
    tailOf b count cs offs last = hintsTail b ⟨count, cs, offs⟩ := by
  unfold tailOf hintsTail
  simp only
  rw [ite_eq_right h]
  split_ifs <;> rfl

theorem hintsTail_keys {b : ByteArray} {d : Directory}
    (h : d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1) :
    hintsTail b d = .error .hints := by
  unfold hintsTail; rw [ite_eq_left h]

theorem hintsTail_keys_pass {b : ByteArray} {d : Directory}
    (h : ¬ d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1) :
    hintsTail b d =
      if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
      else if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
          ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
          ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
      else .ok d := by
  unfold hintsTail; rw [ite_eq_right h]

private theorem countsOK_iff (count : Nat) (cs offs : List Nat) :
    countsOK (Directory.countOf ⟨count, cs, offs⟩) (2 ^ 32 - 1) = true ↔
      cs[1]?.getD 0 ≤ 2 ^ 32 - 1 ∧
      cs[2]?.getD 0 < 2 ^ 31 ∧
      cs[3]?.getD 0 < 2 ^ 31 ∧
      cs[4]?.getD 0 ≤ 2 ^ 32 - 1 ∧
      cs[5]?.getD 0 ≤ 2 ^ 32 - 1 ∧
      cs[18]?.getD 0 ≤ cs[0]?.getD 0 ∧
      cs[16]?.getD 0 = cs[7]?.getD 0 ∧
      cs[6]?.getD 0 ≠ 0 ∧
      cs[7]?.getD 0 ≠ 0 ∧
      cs[8]?.getD 0 ≤ cs[7]?.getD 0 ∧
      cs[0]?.getD 0 < 2 ^ 32 - 1 ∧
      cs[7]?.getD 0 ≤ 2 ^ 32 - 1 ∧
      cs[6]?.getD 0 ≤ 2 ^ 32 - 1 := by
  simp only [countsOK, Directory.countOf, EXTRA, LEVEL_ARGS, WIDE_MASKS, NATS, STRS, FREE_BOUNDS,
    PACKED_NODES, DECL_INDEX, LEVELS, NAMES, DECLS, List.getD_eq_getElem?_getD, Nat.reduceSub,
    Nat.reducePow, decide_eq_true_eq]

theorem usize_size_64 (w64 : System.Platform.numBits = 64) : UScalar.size .Usize = 2 ^ 64 := by
  rw [UScalar.size_def]; simp [UScalarTy.numBits, w64]

/-- `hint_index::keys`: the node and name counts and one, without wrapping on a 64-bit target. -/
theorem keys_eq (w64 : System.Platform.numBits = 64) (a b : U32) :
    Kernel.hint_index.keys a b = ok (Usize.wrapping_add (Usize.wrapping_add (UScalar.cast .Usize a)
      (UScalar.cast .Usize b)) 1#usize) ∧
    (Usize.wrapping_add (Usize.wrapping_add (UScalar.cast .Usize a) (UScalar.cast .Usize b)) 1#usize).val =
      a.val + b.val + 1 := by
  refine ⟨by simp [Kernel.hint_index.keys, lift], ?_⟩
  have hs := usize_size_64 w64
  have ha := a.hBounds; have hb := b.hBounds
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  simp only [Usize.wrapping_add_val_eq, UScalar.cast_val_eq, h1, hs, ← UScalar.size_def]
  have : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
  simp only [UScalar.size_def, UScalarTy.numBits, w64] at *
  omega

private theorem hint_keys_val (w64 : System.Platform.numBits = 64) (a b : Usize)
    (ha : a.val < 2 ^ 32 - 1) (hb : b.val ≤ 2 ^ 32 - 1) :
    ((Usize.wrapping_add (Usize.wrapping_add
      (UScalar.cast .Usize (UScalar.cast .U32 a))
      (UScalar.cast .Usize (UScalar.cast .U32 b))) 1#usize).wrapping_add 1#usize).val =
      a.val + b.val + 1 + 1 := by
  obtain ⟨_, hk2⟩ := keys_eq w64 (UScalar.cast .U32 a) (UScalar.cast .U32 b)
  have hsz := usize_size_64 w64
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have ha' : a.val < 2 ^ 32 := by omega
  have hb' : b.val < 2 ^ 32 := by omega
  have hsum : a.val + b.val + 1 + 1 < 2 ^ 64 := by omega
  rw [Usize.wrapping_add_val_eq, hk2, h1, hsz,
    UScalar.cast_val_eq, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq,
    Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hsum]

private theorem usize_sub4_val (w64 : System.Platform.numBits = 64) (x : Usize) (hx : 4 ≤ x.val) :
    (x.wrapping_sub 4#usize).val = x.val - 4 := by
  have hsz := usize_size_64 w64
  have h4 : (4#usize : Usize).val = 4 := by scalar_tac
  have hlt : x.val < 2 ^ 64 := by have := x.hBounds; simpa [UScalarTy.numBits, w64] using this
  rw [Usize.wrapping_sub_val_eq, h4, hsz,
    show x.val + (2 ^ 64 - 4) = 2 ^ 64 + (x.val - 4) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem slice_getElem? {α : Type} (l : List α) (a b k : Nat) (hk : k < b - a) :
    (List.slice a b l)[k]? = l[a + k]? := by
  simp [List.slice, List.getElem?_drop, hk]

theorem widths_val (j : Nat) (hj : j < 20) : (Kernel.flat.WIDTHS.val[j]!).val = widths.getD j 0 := by
  unfold Kernel.flat.WIDTHS
  simp only [Array.make_val]
  revert j
  decide

theorem and_not7_bv (x : BitVec 64) : x &&& ~~~7#64 = (x >>> 3) <<< 3 := by
  ext i hi
  have h7 : (7#64)[i] = decide (i < 3) := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    exact Nat.testBit_two_pow_sub_one 3 i
  simp only [BitVec.getElem_and, BitVec.getElem_not, h7, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  by_cases h : i < 3
  · simp [h]
  · simp only [h, decide_false, Bool.not_false, Bool.and_true]
    congr 1
    omega

/-- `v & !7` rounds a word down to a multiple of eight. -/
theorem and_not7_val (x : U64) : (x &&& ~~~7#u64).val = alignDown8 x.val := by
  have h7 : (~~~7#u64 : U64).bv = ~~~7#64 := rfl
  simp only [UScalar.val, UScalar.bv_and, h7, alignDown8]
  rw [and_not7_bv, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

theorem checkedU64_lt {x : Nat} (h : x < 2 ^ 64) : checkedU64 x = some x := by
  simp only [checkedU64]; rw [ite_eq_left h]

theorem checkedU64_ge {x : Nat} (h : ¬ x < 2 ^ 64) : checkedU64 x = none := by
  simp only [checkedU64]; rw [ite_eq_right h]

/-- What the directory loop returns, a rejection or the layout, is what the reading gives. -/
def SumAgrees : (core.result.Result Kernel.flat.Layout Kernel.flat.Rejection ⊕ Kernel.flat.Layout) →
    Except LoadError Directory → Prop
  | .inl r, e => Agrees r e
  | .inr l, e => Agrees (.Ok l) e

private theorem hint_last_u32_eq (all : Slice U8) (end12 : Usize)
    (w64 : System.Platform.numBits = 64) (he4 : 4 ≤ end12.val) (hR2 : end12.val ≤ all.val.length) :
    ∃ (last : Slice U8) (i53 i55 i59 i63 : U8),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) all
        { start := end12.wrapping_sub 4#usize, «end» := end12 } = ok last ∧
      Slice.index_usize last 0#usize = ok i53 ∧
      Slice.index_usize last 1#usize = ok i55 ∧
      Slice.index_usize last 2#usize = ok i59 ∧
      Slice.index_usize last 3#usize = ok i63 ∧
      leNat (bytesOf all) (end12.val - 4) 4 =
        some (UScalar.cast .Usize (((UScalar.cast .U32 i53 |||
          Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i55) 8#i32) |||
          Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i59) 16#i32) |||
          Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i63) 24#i32)).val := by
  have hsub := usize_sub4_val w64 end12 he4
  have hrange : end12.wrapping_sub 4#usize ≤ end12 ∧ end12 ≤ all.val.length := by
    simp only [UScalar.le_equiv, hsub]
    exact ⟨Nat.sub_le _ _, hR2⟩
  have hlen_le : (all.val.slice (end12.val - 4) end12.val).length ≤ Usize.max := by
    have := Slice.length_ineq all
    have h1 : (all.val.slice (end12.val - 4) end12.val).length ≤ all.val.length := by
      simp only [List.slice, List.length_drop, List.length_take]; omega
    exact h1.trans this
  let last : Slice U8 := Slice.from (all.val.slice (end12.val - 4) end12.val) hlen_le
  have hslice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) all
      { start := end12.wrapping_sub 4#usize, «end» := end12 } = ok last := by
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
      hrange, and_self, ↓reduceIte, hsub, last]
  have hlast_val : last.val = all.val.slice (end12.val - 4) end12.val := by simp [last]
  have get : ∀ k (hk : k < 4), last.val[k]? = some (all.val[end12.val - 4 + k]'(by omega)) := by
    intro k hk
    rw [hlast_val, slice_getElem? _ _ _ _ (by omega), List.getElem?_eq_getElem (by omega)]
  have u0 : (0#usize : Usize).val = 0 := rfl
  have u1 : (1#usize : Usize).val = 1 := rfl
  have u2 : (2#usize : Usize).val = 2 := rfl
  have u3 : (3#usize : Usize).val = 3 := rfl
  have g0 := get 0 (by decide)
  have g1 := get 1 (by decide)
  have g2 := get 2 (by decide)
  have g3 := get 3 (by decide)
  refine ⟨last, all.val[end12.val - 4 + 0]'(by omega), all.val[end12.val - 4 + 1]'(by omega),
    all.val[end12.val - 4 + 2]'(by omega), all.val[end12.val - 4 + 3]'(by omega), hslice,
    by simp [Slice.index_usize, Slice.getElem?_Usize_eq, u0, g0],
    by simp [Slice.index_usize, Slice.getElem?_Usize_eq, u1, g1],
    by simp [Slice.index_usize, Slice.getElem?_Usize_eq, u2, g2],
    by simp [Slice.index_usize, Slice.getElem?_Usize_eq, u3, g3], ?_⟩
  have hleN := leNat4_bytesOf all (end12.val - 4)
  rw [dite_eq_left (by omega)] at hleN
  rw [hleN, UScalar.cast_val_eq, le4_val]
  have b0 := (all.val[end12.val - 4 + 0]'(by omega)).hBounds
  have b1 := (all.val[end12.val - 4 + 1]'(by omega)).hBounds
  have b2 := (all.val[end12.val - 4 + 2]'(by omega)).hBounds
  have b3 := (all.val[end12.val - 4 + 3]'(by omega)).hBounds
  simp only [UScalarTy.numBits, Nat.reducePow, Nat.add_zero] at b0 b1 b2 b3 ⊢
  rw [w64, Nat.mod_eq_of_lt (by omega)]

private theorem table_cap_loop_eq
    {i i1 fingerprint file_len : U64} {pos : Usize} {magic' hash' : Slice U8}
    {length stamp : U64} (count : Usize) (counts starts ends : Array Usize 20#usize)
    {endv : U64} {i2 directory_end : Usize} {last : Slice U8} {records : U32}
    {a : Array U8 24#usize} {a1 : Array U8 8#usize} {i3 i4 i5 i6 : U8}
    {i7 directory_end1 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 : Usize}
    {i27 : U64} {i28 : Usize} {end1 : U64}
    {i29 i30 : Usize} {i31 : U32} {i32 i33 i34 : Usize} {i35 : U32} {i36 : Usize} {i37 : U32}
    {i38 i39 i40 i41 i42 i43 i44 i45 i46 : Usize} {i47 : U32} {i48 : Usize} {i49 : U32}
    {i50 : Usize} {i51 : U32} {i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62 : Usize}
    (c13 c6 c14 c7 c15 : Nat)
    (v13 : (counts.val[13]!).val = c13) (v6 : (counts.val[6]!).val = c6)
    (v14 : (counts.val[14]!).val = c14) (v7 : (counts.val[7]!).val = c7)
    (v15 : (counts.val[15]!).val = c15) :
    ∃ r,
      (do
        let iter ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
          (Array.make 3#usize
            [(Kernel.flat.LEVEL_TABLE, Kernel.flat.LEVELS),
             (Kernel.flat.NAME_TABLE, Kernel.flat.NAMES),
             (Kernel.flat.DISPLAY_TABLE, Kernel.flat.NAMES)])
        Kernel.flat.read_directory_loop0_loop0 iter i i1 fingerprint file_len pos magic' hash'
          length stamp count counts starts ends endv i2 directory_end last records a a1 i3 i4 i5 i6
          i7 directory_end1 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25
          i26 i27 i28 end1 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44 i45 i46
          i47 i48 i49 i50 i51 i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62) = ok r ∧
      match r with
      | .inl l => l = { count, starts, ends } ∧
          capacityOK c13 c6 = true ∧ capacityOK c14 c7 = true ∧ capacityOK c15 c7 = true
      | .inr _ =>
          ¬ (capacityOK c13 c6 = true ∧ capacityOK c14 c7 = true ∧ capacityOK c15 c7 = true) := by
  have h2 : (2#usize : Usize).val = 2 := by scalar_tac
  have h16 : (16#usize : Usize).val = 16 := by scalar_tac
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter, Array.make_val, Std.bind_ok]
  rw [Kernel.flat.read_directory_loop0_loop0]
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
    StdModel.arrayNext, Std.bind_ok, uncurry_apply_pair, idx_LEVEL_TABLE, idx_LEVELS, arr_13, arr_6, lift]
  obtain ⟨q1, hq1, hqv1⟩ := UScalar.div_spec (counts.val[13]!) (y := 2#usize) (by scalar_tac)
  rw [h2] at hqv1
  simp only [hq1, core.num.Usize.is_power_of_two, UScalar.is_power_of_two, Std.bind_ok]
  by_cases a1' : counts.val[13]! < 16#usize
  · refine ⟨_, by simp only [a1', ↓reduceIte]; rfl, ?_⟩
    rw [UScalar.lt_equiv, h16, v13] at a1'
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨⟨h, -, -⟩, -⟩; omega
  simp only [a1', ↓reduceIte]
  rw [UScalar.lt_equiv, h16, v13, Nat.not_lt] at a1'
  by_cases b1 : (counts.val[13]!).val.isPowerOfTwo
  swap
  · refine ⟨_, by simp only [b1, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl, ?_⟩
    rw [v13] at b1
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨⟨-, h, -⟩, -⟩; exact b1 h
  simp only [b1, decide_true, ↓reduceIte]
  rw [v13] at b1
  by_cases c1' : counts.val[6]! > q1
  · refine ⟨_, by simp only [c1', ↓reduceIte]; rfl, ?_⟩
    rw [gt_iff_lt, UScalar.lt_equiv, hqv1, v13, v6] at c1'
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨⟨-, -, h⟩, -⟩; omega
  simp only [c1', ↓reduceIte]
  rw [gt_iff_lt, UScalar.lt_equiv, hqv1, v13, v6, Nat.not_lt] at c1'
  rw [Kernel.flat.read_directory_loop0_loop0]
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
    StdModel.arrayNext, Std.bind_ok, uncurry_apply_pair, idx_NAME_TABLE, idx_NAMES, arr_14, arr_7, lift]
  obtain ⟨q2, hq2, hqv2⟩ := UScalar.div_spec (counts.val[14]!) (y := 2#usize) (by scalar_tac)
  rw [h2] at hqv2
  simp only [hq2, core.num.Usize.is_power_of_two, UScalar.is_power_of_two, Std.bind_ok]
  by_cases a2 : counts.val[14]! < 16#usize
  · refine ⟨_, by simp only [a2, ↓reduceIte]; rfl, ?_⟩
    rw [UScalar.lt_equiv, h16, v14] at a2
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨-, ⟨h, -, -⟩, -⟩; omega
  simp only [a2, ↓reduceIte]
  rw [UScalar.lt_equiv, h16, v14, Nat.not_lt] at a2
  by_cases b2 : (counts.val[14]!).val.isPowerOfTwo
  swap
  · refine ⟨_, by simp only [b2, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl, ?_⟩
    rw [v14] at b2
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨-, ⟨-, h, -⟩, -⟩; exact b2 h
  simp only [b2, decide_true, ↓reduceIte]
  rw [v14] at b2
  by_cases c2' : counts.val[7]! > q2
  · refine ⟨_, by simp only [c2', ↓reduceIte]; rfl, ?_⟩
    rw [gt_iff_lt, UScalar.lt_equiv, hqv2, v14, v7] at c2'
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨-, ⟨-, -, h⟩, -⟩; omega
  simp only [c2', ↓reduceIte]
  rw [gt_iff_lt, UScalar.lt_equiv, hqv2, v14, v7, Nat.not_lt] at c2'
  rw [Kernel.flat.read_directory_loop0_loop0]
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
    StdModel.arrayNext, Std.bind_ok, uncurry_apply_pair, idx_NAMES, idx_DISPLAY_TABLE, arr_15, arr_7, lift]
  obtain ⟨q3, hq3, hqv3⟩ := UScalar.div_spec (counts.val[15]!) (y := 2#usize) (by scalar_tac)
  rw [h2] at hqv3
  simp only [hq3, core.num.Usize.is_power_of_two, UScalar.is_power_of_two, Std.bind_ok]
  by_cases a3 : counts.val[15]! < 16#usize
  · refine ⟨_, by simp only [a3, ↓reduceIte]; rfl, ?_⟩
    rw [UScalar.lt_equiv, h16, v15] at a3
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨-, -, h, -, -⟩; omega
  simp only [a3, ↓reduceIte]
  rw [UScalar.lt_equiv, h16, v15, Nat.not_lt] at a3
  by_cases b3 : (counts.val[15]!).val.isPowerOfTwo
  swap
  · refine ⟨_, by simp only [b3, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl, ?_⟩
    rw [v15] at b3
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨-, -, -, h, -⟩; exact b3 h
  simp only [b3, decide_true, ↓reduceIte]
  rw [v15] at b3
  by_cases c3' : counts.val[7]! > q3
  · refine ⟨_, by simp only [c3', ↓reduceIte]; rfl, ?_⟩
    rw [gt_iff_lt, UScalar.lt_equiv, hqv3, v15, v7] at c3'
    simp only [capacityOK, decide_eq_true_eq]
    rintro ⟨-, -, -, -, h⟩; omega
  simp only [c3', ↓reduceIte]
  rw [gt_iff_lt, UScalar.lt_equiv, hqv3, v15, v7, Nat.not_lt] at c3'
  rw [Kernel.flat.read_directory_loop0_loop0]
  simp only [core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
    StdModel.arrayNext, Std.bind_ok, uncurry_apply_pair, lift]
  refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩ <;> simp only [capacityOK, decide_eq_true_eq]
  · exact ⟨a1', b1, c1'⟩
  · exact ⟨a2, b2, c2'⟩
  · exact ⟨a3, b3, c3'⟩

private theorem table_cap_loop_bind
    {α : Type} {k : _root_.Sum Kernel.flat.Layout
      ((core.array.iter.IntoIter (Std.Usize × Std.Usize) 3#usize) ×
       (core.array.iter.IntoIter (Std.Usize × Std.Usize) 3#usize →
        core.array.iter.IntoIter (Std.Usize × Std.Usize) 3#usize)) → Result α}
    {P : α → Prop}
    {i i1 fingerprint file_len : U64} {pos : Usize} {magic' hash' : Slice U8}
    {length stamp : U64} {count : Usize} {counts starts ends : Array Usize 20#usize}
    {endv : U64} {i2 directory_end : Usize} {last : Slice U8} {records : U32}
    {a : Array U8 24#usize} {a1 : Array U8 8#usize} {i3 i4 i5 i6 : U8}
    {i7 directory_end1 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25 i26 : Usize}
    {i27 : U64} {i28 : Usize} {end1 : U64}
    {i29 i30 : Usize} {i31 : U32} {i32 i33 i34 : Usize} {i35 : U32} {i36 : Usize} {i37 : U32}
    {i38 i39 i40 i41 i42 i43 i44 i45 i46 : Usize} {i47 : U32} {i48 : Usize} {i49 : U32}
    {i50 : Usize} {i51 : U32} {i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62 : Usize}
    (c13 c6 c14 c7 c15 : Nat)
    (v13 : (counts.val[13]!).val = c13) (v6 : (counts.val[6]!).val = c6)
    (v14 : (counts.val[14]!).val = c14) (v7 : (counts.val[7]!).val = c7)
    (v15 : (counts.val[15]!).val = c15)
    (hok : capacityOK c13 c6 = true ∧ capacityOK c14 c7 = true ∧ capacityOK c15 c7 = true →
      k (.inl { count, starts, ends }) ⦃ P ⦄)
    (hbad : ¬ (capacityOK c13 c6 = true ∧ capacityOK c14 c7 = true ∧ capacityOK c15 c7 = true) →
      ∀ r, k (.inr r) ⦃ P ⦄) :
    (do
      let iter ← Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
        (Array.make 3#usize
          [(Kernel.flat.LEVEL_TABLE, Kernel.flat.LEVELS),
           (Kernel.flat.NAME_TABLE, Kernel.flat.NAMES),
           (Kernel.flat.DISPLAY_TABLE, Kernel.flat.NAMES)])
      let s2 ← Kernel.flat.read_directory_loop0_loop0 iter i i1 fingerprint file_len pos magic' hash'
        length stamp count counts starts ends endv i2 directory_end last records a a1 i3 i4 i5 i6
        i7 directory_end1 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25
        i26 i27 i28 end1 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43 i44 i45 i46
        i47 i48 i49 i50 i51 i52 i53 i54 i55 i56 i57 i58 i59 i60 i61 i62
      k s2) ⦃ P ⦄ := by
  obtain ⟨r, hr, hcap⟩ := table_cap_loop_eq
    (i := i) (i1 := i1) (fingerprint := fingerprint) (file_len := file_len) (pos := pos)
    (magic' := magic') (hash' := hash') (length := length) (stamp := stamp)
    count counts starts ends (endv := endv) (i2 := i2) (directory_end := directory_end)
    (last := last) (records := records) (a := a) (a1 := a1) (i3 := i3) (i4 := i4) (i5 := i5)
    (i6 := i6) (i7 := i7) (directory_end1 := directory_end1) (i8 := i8) (i9 := i9) (i10 := i10)
    (i11 := i11) (i12 := i12) (i13 := i13) (i14 := i14) (i15 := i15) (i16 := i16) (i17 := i17)
    (i18 := i18) (i19 := i19) (i20 := i20) (i21 := i21) (i22 := i22) (i23 := i23) (i24 := i24)
    (i25 := i25) (i26 := i26) (i27 := i27) (i28 := i28) (end1 := end1) (i29 := i29) (i30 := i30)
    (i31 := i31) (i32 := i32) (i33 := i33) (i34 := i34) (i35 := i35) (i36 := i36) (i37 := i37)
    (i38 := i38) (i39 := i39) (i40 := i40) (i41 := i41) (i42 := i42) (i43 := i43) (i44 := i44)
    (i45 := i45) (i46 := i46) (i47 := i47) (i48 := i48) (i49 := i49) (i50 := i50) (i51 := i51)
    (i52 := i52) (i53 := i53) (i54 := i54) (i55 := i55) (i56 := i56) (i57 := i57) (i58 := i58)
    (i59 := i59) (i60 := i60) (i61 := i61) (i62 := i62)
    c13 c6 c14 c7 c15 v13 v6 v14 v7 v15
  rw [← Std.bind_assoc, hr, Std.bind_ok]
  rcases r with l | r'
  · obtain ⟨rfl, h1, h2, h3⟩ := hcap
    exact hok ⟨h1, h2, h3⟩
  · exact hbad hcap r'

private theorem loop_spec_zero_fail (all : Slice U8)
    (a1 a2 fp file_len : U64) (hfl : file_len.val = (bytesOf all).size) (magic' hash' : Slice U8)
    (length stamp : U64) (count : Usize) (h24 : Array U8 24#usize) (h8 : Array U8 8#usize)
    (ver : U64) (secs : Usize) (end1 : U64)
    (i pos : Usize) (endv : U64) (counts starts ends : Array Usize 20#usize)
    (cs offs : List Nat)
    (hn : i.val + 0 = sectionCount)
    (hinv : ∀ j < i.val, counts.val[j]!.val = cs[j]! ∧ starts.val[j]!.val = offs[j]! ∧
      ends.val[j]!.val = offs[j]! + cs[j]! * widths[j]! ∧
      offs[j]! + cs[j]! * widths[j]! ≤ (bytesOf all).size)
    (hfail : endv.val ≠ (bytesOf all).size ∨
      ¬ countsOK (Directory.countOf ⟨count.val, cs, offs⟩) (2 ^ 32 - 1) = true) :
    Kernel.flat.read_directory_loop0 all a1 a2 fp file_len pos magic' hash' length stamp count counts
      starts ends endv i h24 h8 ver secs end1 ⦃ s => SumAgrees s (.error .counts) ⦄ := by
  have hi : ¬ i < Kernel.flat.SECTIONS := by
    have : Kernel.flat.SECTIONS.val = sectionCount := by unfold Kernel.flat.SECTIONS; rfl
    scalar_tac
  unfold Kernel.flat.read_directory_loop0
  simp only [hi, ↓reduceIte, idx_PACKED_NODES, idx_EXTRA, idx_LEVEL_ARGS, idx_WIDE_MASKS, idx_NATS,
    idx_STRS, idx_LEVELS, idx_NAMES, idx_DECLS, idx_HINTS, idx_HINT_TABLE, idx_DECL_INDEX, idx_FREE_BOUNDS,
    lift, Std.bind_ok, arr_0, arr_1, arr_2, arr_3, arr_4, arr_5, arr_6, arr_7, arr_8, arr_11, arr_12, arr_16,
    arr_18]
  have hi20 : i.val = 20 := by simp only [sectionCount] at hn; omega
  have v : ∀ j < 20, (counts.val[j]!).val = cs[j]?.getD 0 := fun j hj => by
    rw [(hinv j (by omega)).1]; simp [List.getElem!_eq_getElem?_getD]
  have v0 := v 0 (by decide); have v1 := v 1 (by decide); have v2 := v 2 (by decide)
  have v3 := v 3 (by decide); have v4 := v 4 (by decide); have v5 := v 5 (by decide)
  have v6 := v 6 (by decide); have v7 := v 7 (by decide); have v8 := v 8 (by decide)
  have v16 := v 16 (by decide); have v18 := v 18 (by decide)
  have hz : (0#usize : Usize).val = 0 := by scalar_tac
  by_cases c1 : (endv != file_len) = true
  · simp only [c1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c1, ↓reduceIte, Bool.false_eq_true]; rw [bne_val, hfl, not_not] at c1
  by_cases c2 : counts.val[1]! > UScalar.cast .Usize core.num.U32.MAX
  · simp only [c2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c2, ↓reduceIte]; rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v1, Nat.not_lt] at c2
  by_cases c3 : counts.val[2]! ≥ (1#usize).wrapping_shl_IScalar 31#i32
  · simp only [c3, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c3, ↓reduceIte]; rw [ge_iff_le, UScalar.le_equiv, shl_one_31_val, v2, Nat.not_le] at c3
  by_cases c4 : counts.val[3]! ≥ (1#usize).wrapping_shl_IScalar 31#i32
  · simp only [c4, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c4, ↓reduceIte]; rw [ge_iff_le, UScalar.le_equiv, shl_one_31_val, v3, Nat.not_le] at c4
  by_cases c5 : counts.val[4]! > UScalar.cast .Usize core.num.U32.MAX
  · simp only [c5, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c5, ↓reduceIte]; rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v4, Nat.not_lt] at c5
  by_cases c6 : counts.val[5]! > UScalar.cast .Usize core.num.U32.MAX
  · simp only [c6, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c6, ↓reduceIte]; rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v5, Nat.not_lt] at c6
  by_cases c7 : counts.val[18]! > counts.val[0]!
  · simp only [c7, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c7, ↓reduceIte]; rw [gt_iff_lt, UScalar.lt_equiv, v18, v0, Nat.not_lt] at c7
  by_cases c8 : (counts.val[16]! != counts.val[7]!) = true
  · simp only [c8, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c8, ↓reduceIte, Bool.false_eq_true]; rw [bne_val, v16, v7, not_not] at c8
  by_cases c9 : counts.val[6]! = 0#usize
  · simp only [c9, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c9, ↓reduceIte]; rw [UScalar.eq_equiv, v6, hz] at c9
  by_cases c10 : counts.val[7]! = 0#usize
  · simp only [c10, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c10, ↓reduceIte]; rw [UScalar.eq_equiv, v7, hz] at c10
  by_cases c11 : counts.val[8]! > counts.val[7]!
  · simp only [c11, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c11, ↓reduceIte]; rw [gt_iff_lt, UScalar.lt_equiv, v8, v7, Nat.not_lt] at c11
  by_cases c12 : counts.val[0]! ≥ UScalar.cast .Usize core.num.U32.MAX
  · simp only [c12, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c12, ↓reduceIte]; rw [ge_iff_le, UScalar.le_equiv, u32max_usize_val, v0, Nat.not_le] at c12
  by_cases c13 : counts.val[7]! > UScalar.cast .Usize core.num.U32.MAX
  · simp only [c13, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  simp only [c13, ↓reduceIte]; rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v7, Nat.not_lt] at c13
  by_cases c14 : counts.val[6]! > UScalar.cast .Usize core.num.U32.MAX
  · simp only [c14, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]; rfl
  rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v6, Nat.not_lt] at c14
  exfalso
  rcases hfail with h1 | h2
  · exact h1 c1
  · exact h2 ((countsOK_iff count.val cs offs).mpr ⟨c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩)

private theorem loop_spec_zero_ok (all : Slice U8)
    (w64 : System.Platform.numBits = 64)
    (a1 a2 fp file_len : U64) (hfl : file_len.val = (bytesOf all).size) (magic' hash' : Slice U8)
    (length stamp : U64) (count : Usize) (h24 : Array U8 24#usize) (h8 : Array U8 8#usize)
    (ver : U64) (secs : Usize) (end1 : U64)
    (i pos : Usize) (endv : U64) (counts starts ends : Array Usize 20#usize)
    (cs offs : List Nat)
    (hn : i.val + 0 = sectionCount) (hcs : cs.length = i.val) (hoffs : offs.length = i.val)
    (hinv : ∀ j < i.val, counts.val[j]!.val = cs[j]! ∧ starts.val[j]!.val = offs[j]! ∧
      ends.val[j]!.val = offs[j]! + cs[j]! * widths[j]! ∧
      offs[j]! + cs[j]! * widths[j]! ≤ (bytesOf all).size)
    (heq : endv.val = (bytesOf all).size)
    (hcok : countsOK (Directory.countOf ⟨count.val, cs, offs⟩) (2 ^ 32 - 1) = true) :
    Kernel.flat.read_directory_loop0 all a1 a2 fp file_len pos magic' hash' length stamp count counts
      starts ends endv i h24 h8 ver secs end1 ⦃ s =>
      SumAgrees s (hintsTail (bytesOf all) ⟨count.val, cs, offs⟩) ⦄ := by
  have hi : ¬ i < Kernel.flat.SECTIONS := by
    have : Kernel.flat.SECTIONS.val = sectionCount := by unfold Kernel.flat.SECTIONS; rfl
    scalar_tac
  unfold Kernel.flat.read_directory_loop0
  simp only [hi, ↓reduceIte, idx_PACKED_NODES, idx_EXTRA, idx_LEVEL_ARGS, idx_WIDE_MASKS, idx_NATS,
    idx_STRS, idx_LEVELS, idx_NAMES, idx_DECLS, idx_HINTS, idx_HINT_TABLE, idx_DECL_INDEX, idx_FREE_BOUNDS,
    lift, Std.bind_ok, arr_0, arr_1, arr_2, arr_3, arr_4, arr_5, arr_6, arr_7, arr_8, arr_11, arr_12, arr_16,
    arr_18]
  have hi20 : i.val = 20 := by simp only [sectionCount] at hn; omega
  have v : ∀ j < 20, (counts.val[j]!).val = cs[j]?.getD 0 := fun j hj => by
    rw [(hinv j (by omega)).1]; simp [List.getElem!_eq_getElem?_getD]
  have v0 := v 0 (by decide); have v1 := v 1 (by decide); have v2 := v 2 (by decide)
  have v3 := v 3 (by decide); have v4 := v 4 (by decide); have v5 := v 5 (by decide)
  have v6 := v 6 (by decide); have v7 := v 7 (by decide); have v8 := v 8 (by decide)
  have v11 := v 11 (by decide); have v12 := v 12 (by decide); have v13 := v 13 (by decide)
  have v14 := v 14 (by decide); have v15 := v 15 (by decide); have v16 := v 16 (by decide)
  have v18 := v 18 (by decide)
  have hz : (0#usize : Usize).val = 0 := by scalar_tac
  obtain ⟨h1c, h2c, h3c, h4c, h5c, h6c, h7c, h8c, h9c, h10c, h11c, h12c, h13c⟩ :=
    (countsOK_iff count.val cs offs).mp hcok
  have c1 : ¬ (endv != file_len) = true := by rw [bne_val, hfl, not_not]; exact heq
  have c2 : ¬ counts.val[1]! > UScalar.cast .Usize core.num.U32.MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v1, Nat.not_lt]; exact h1c
  have c3 : ¬ counts.val[2]! ≥ (1#usize).wrapping_shl_IScalar 31#i32 := by
    rw [ge_iff_le, UScalar.le_equiv, shl_one_31_val, v2, Nat.not_le]; exact h2c
  have c4 : ¬ counts.val[3]! ≥ (1#usize).wrapping_shl_IScalar 31#i32 := by
    rw [ge_iff_le, UScalar.le_equiv, shl_one_31_val, v3, Nat.not_le]; exact h3c
  have c5 : ¬ counts.val[4]! > UScalar.cast .Usize core.num.U32.MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v4, Nat.not_lt]; exact h4c
  have c6 : ¬ counts.val[5]! > UScalar.cast .Usize core.num.U32.MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v5, Nat.not_lt]; exact h5c
  have c7 : ¬ counts.val[18]! > counts.val[0]! := by
    rw [gt_iff_lt, UScalar.lt_equiv, v18, v0, Nat.not_lt]; exact h6c
  have c8 : ¬ (counts.val[16]! != counts.val[7]!) = true := by
    rw [bne_val, v16, v7, not_not]; exact h7c
  have c9 : ¬ counts.val[6]! = 0#usize := by rw [UScalar.eq_equiv, v6, hz]; exact h8c
  have c10 : ¬ counts.val[7]! = 0#usize := by rw [UScalar.eq_equiv, v7, hz]; exact h9c
  have c11 : ¬ counts.val[8]! > counts.val[7]! := by
    rw [gt_iff_lt, UScalar.lt_equiv, v8, v7, Nat.not_lt]; exact h10c
  have c12 : ¬ counts.val[0]! ≥ UScalar.cast .Usize core.num.U32.MAX := by
    rw [ge_iff_le, UScalar.le_equiv, u32max_usize_val, v0, Nat.not_le]; exact h11c
  have c13 : ¬ counts.val[7]! > UScalar.cast .Usize core.num.U32.MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v7, Nat.not_lt]; exact h12c
  have c14 : ¬ counts.val[6]! > UScalar.cast .Usize core.num.U32.MAX := by
    rw [gt_iff_lt, UScalar.lt_equiv, u32max_usize_val, v6, Nat.not_lt]; exact h13c
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, ↓reduceIte,
    Bool.false_eq_true]
  -- the hint index's key count
  obtain ⟨hk1, _⟩ := keys_eq w64 (UScalar.cast .U32 counts.val[0]!) (UScalar.cast .U32 counts.val[7]!)
  rw [hk1]
  simp only [Std.bind_ok]
  have hkeys : ((Usize.wrapping_add (Usize.wrapping_add
      (UScalar.cast .Usize (UScalar.cast .U32 counts.val[0]!))
      (UScalar.cast .Usize (UScalar.cast .U32 counts.val[7]!))) 1#usize).wrapping_add 1#usize).val =
      cs[0]?.getD 0 + cs[7]?.getD 0 + 1 + 1 := by
    simpa only [v0, v7] using hint_keys_val w64 counts.val[0]! counts.val[7]! (v0 ▸ h11c) (v7 ▸ h12c)
  by_cases d1 : (counts.val[12]! != (Usize.wrapping_add (Usize.wrapping_add
      (UScalar.cast .Usize (UScalar.cast .U32 counts.val[0]!))
      (UScalar.cast .Usize (UScalar.cast .U32 counts.val[7]!))) 1#usize).wrapping_add 1#usize) = true
  · simp only [d1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [hintsTail_keys]
    · rfl
    · rw [bne_val, v12, hkeys] at d1
      simpa only [Directory.countOf, hintKeys, HINT_TABLE, PACKED_NODES, NAMES,
        List.getD_eq_getElem?_getD, Nat.reduceSub] using d1
  simp only [d1, ↓reduceIte, Bool.false_eq_true]
  rw [bne_val, v12, hkeys, not_not] at d1
  have hkok : ¬ (⟨count.val, cs, offs⟩ : Directory).countOf HINT_TABLE ≠
      hintKeys ((⟨count.val, cs, offs⟩ : Directory).countOf PACKED_NODES)
        ((⟨count.val, cs, offs⟩ : Directory).countOf NAMES) + 1 := by
    simpa only [ne_eq, not_not, Directory.countOf, hintKeys, HINT_TABLE, PACKED_NODES, NAMES,
      List.getD_eq_getElem?_getD, Nat.reduceSub] using d1
  rw [hintsTail_keys_pass hkok]
  -- the hint directory's last offset
  obtain ⟨-, -, he10, hb10⟩ := hinv 12 (by omega)
  have hw10 : widths[12]! = 4 := rfl
  rw [hw10] at he10 hb10
  have hk10 : 2 ≤ cs[12]! := by
    rw [List.getElem!_eq_getElem?_getD]
    change 2 ≤ cs[12]?.getD 0
    omega
  have hsize := bytesOf_size all
  have he4 : 4 ≤ (ends.val[12]!).val := by omega
  obtain ⟨last, i53, i55, i59, i63, hlast, h53, h55, h59, h63, hleN⟩ :=
    hint_last_u32_eq all (ends.val[12]!) w64 he4 (by omega)
  simp only [hlast, h53, h55, h59, h63, Std.bind_ok]
  have hrng : ((⟨count.val, cs, offs⟩ : Directory).rangeOf HINT_TABLE).2 = (ends.val[12]!).val := by
    rw [he10]
    simp [Directory.rangeOf, Directory.countOf, HINT_TABLE, List.getD_eq_getElem?_getD,
      List.getElem!_eq_getElem?_getD, widths]
  by_cases d2 : ((UScalar.cast .Usize (((UScalar.cast .U32 i53 |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i55) 8#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i59) 16#i32) |||
      Std.UScalar.wrapping_shl_IScalar (UScalar.cast .U32 i63) 24#i32)) != counts.val[11]!) = true
  · simp only [d2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [ite_eq_left]
    · rfl
    · rw [hrng, hleN]
      rw [bne_val] at d2
      simp only [ne_eq, Option.some.injEq, Directory.countOf, HINTS, List.getD_eq_getElem?_getD,
        Nat.reduceSub]
      rw [← v11]; exact d2
  simp only [d2, ↓reduceIte, Bool.false_eq_true]
  have hnot : ¬ (leNat (bytesOf all) (((⟨count.val, cs, offs⟩ : Directory).rangeOf HINT_TABLE).2 - 4) 4 ≠
      some ((⟨count.val, cs, offs⟩ : Directory).countOf HINTS)) := by
    rw [hrng, hleN]
    rw [bne_val, not_not] at d2
    simp only [ne_eq, Option.some.injEq, Directory.countOf, HINTS, List.getD_eq_getElem?_getD,
      Nat.reduceSub, not_not]
    rw [← v11]; exact d2
  rw [ite_eq_right hnot]
  -- the table capacities
  simp only [Std.bind_assoc]
  refine table_cap_loop_bind
    (cs[13]?.getD 0) (cs[6]?.getD 0) (cs[14]?.getD 0) (cs[7]?.getD 0) (cs[15]?.getD 0)
    v13 v6 v14 v7 v15 ?_ ?_
  · rintro ⟨hc1, hc2, hc3⟩
    simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [ite_eq_right (by
      simp only [Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
        List.getD_eq_getElem?_getD, Nat.reduceSub, hc1, hc2, hc3, not_true_eq_false, or_self,
        not_false_eq_true])]
    refine ⟨rfl, by rw [hcs, hi20]; rfl, by rw [hoffs, hi20]; rfl, fun j hj => ?_⟩
    obtain ⟨-, hs, he, -⟩ := hinv j (by simp only [sectionCount] at hj; omega)
    exact ⟨hs, he⟩
  · intro hcap _
    simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [ite_eq_left (by
      simp only [Directory.countOf, LEVEL_TABLE, LEVELS, NAME_TABLE, NAMES, DISPLAY_TABLE,
        List.getD_eq_getElem?_getD, Nat.reduceSub]
      by_cases h1 : capacityOK (cs[13]?.getD 0) (cs[6]?.getD 0) = true
      · by_cases h2 : capacityOK (cs[14]?.getD 0) (cs[7]?.getD 0) = true
        · exact Or.inr (Or.inr fun h3 => hcap ⟨h1, h2, h3⟩)
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1)]
    rfl

private theorem loop_spec_zero (all : Slice U8) (f : ImageFormat)
    (w64 : System.Platform.numBits = 64)
    (a1 a2 fp file_len : U64) (hfl : file_len.val = (bytesOf all).size) (magic' hash' : Slice U8)
    (length stamp : U64) (count : Usize) (h24 : Array U8 24#usize) (h8 : Array U8 8#usize)
    (ver : U64) (secs : Usize) (end1 : U64)
    (i pos : Usize) (endv : U64) (counts starts ends : Array Usize 20#usize)
    (cs offs : List Nat)
    (hn : i.val + 0 = sectionCount) (hcs : cs.length = i.val) (hoffs : offs.length = i.val)
    (hinv : ∀ j < i.val, counts.val[j]!.val = cs[j]! ∧ starts.val[j]!.val = offs[j]! ∧
      ends.val[j]!.val = offs[j]! + cs[j]! * widths[j]! ∧
      offs[j]! + cs[j]! * widths[j]! ≤ (bytesOf all).size) :
    Kernel.flat.read_directory_loop0 all a1 a2 fp file_len pos magic' hash' length stamp count counts
      starts ends endv i h24 h8 ver secs end1 ⦃ s =>
      SumAgrees s (readEntries f (bytesOf all) 0 i.val endv.val pos.val >>= fun x =>
        tailOf (bytesOf all) count.val (cs ++ x.1) (offs ++ x.2.1) x.2.2) ⦄ := by
  simp only [readEntries, except_ok_bind, List.append_nil]
  by_cases hfail : endv.val ≠ (bytesOf all).size ∨
      ¬ countsOK (Directory.countOf ⟨count.val, cs, offs⟩) (2 ^ 32 - 1) = true
  · rw [tailOf_counts hfail]
    exact loop_spec_zero_fail all a1 a2 fp file_len hfl magic' hash' length stamp count h24 h8
      ver secs end1 i pos endv counts starts ends cs offs hn hinv hfail
  · rw [tailOf_pass hfail]
    obtain ⟨heq, hcok⟩ := not_or.mp hfail
    exact loop_spec_zero_ok all w64 a1 a2 fp file_len hfl magic' hash' length stamp count h24 h8
      ver secs end1 i pos endv counts starts ends cs offs hn hcs hoffs hinv
      (not_not.mp heq) (not_not.mp hcok)

private theorem readEntries_succ_eq (f : ImageFormat) (b : ByteArray) (n i endPos pos count : Nat)
    (cs offs : List Nat) :
    (readEntries f b (n + 1) i endPos pos >>= fun x =>
      tailOf b count (cs ++ x.1) (offs ++ x.2.1) x.2.2) =
    (readWord b pos >>= fun (id, pos1) =>
      readWord b pos1 >>= fun (width, pos2) =>
      readWord b pos2 >>= fun (nc, pos3) =>
      readWord b pos3 >>= fun (offset, pos4) =>
      match checkedU64 (nc * width) with
      | none => .error .overflow
      | some bytes =>
        if id ≠ i + 1 ∨ width ≠ widths.getD i 0 ∨ offset ≠ endPos ∨ offset % 8 ≠ 0 then
          .error .directory
        else match checkedU64 (offset + bytes) with
        | none => .error .overflow
        | some sum => match checkedU64 (sum + 7) with
          | none => .error .overflow
          | some padded =>
            let next := alignDown8 padded
            if next > b.size ∨ bytes > f.isizeMax then .error .bounds
            else if nc > f.usizeMax then .error .countRange
            else readEntries f b n (i + 1) next pos4 >>= fun x =>
              tailOf b count (cs ++ nc :: x.1) (offs ++ offset :: x.2.1) x.2.2) := by
  rw [readEntries]
  unfold readEntry
  rcases readWord b pos with e | ⟨id, pos1⟩; · rfl
  simp only [except_ok_bind]
  rcases readWord b pos1 with e | ⟨width, pos2⟩; · rfl
  simp only [except_ok_bind]
  rcases readWord b pos2 with e | ⟨nc, pos3⟩; · rfl
  simp only [except_ok_bind]
  rcases readWord b pos3 with e | ⟨offset, pos4⟩; · rfl
  simp only [except_ok_bind]
  rcases checkedU64 (nc * width) with _ | bytes; · rfl
  dsimp only
  by_cases h1 : id ≠ i + 1 ∨ width ≠ widths.getD i 0 ∨ offset ≠ endPos ∨ offset % 8 ≠ 0
  · simp only [h1, ↓reduceIte, except_error_bind]
  simp only [h1, ↓reduceIte]
  rcases checkedU64 (offset + bytes) with _ | sum; · rfl
  dsimp only
  rcases checkedU64 (sum + 7) with _ | padded; · rfl
  dsimp only
  by_cases h2 : alignDown8 padded > b.size ∨ bytes > f.isizeMax
  · simp only [h2, ↓reduceIte, except_error_bind]
  simp only [h2, ↓reduceIte]
  by_cases h3 : nc > f.usizeMax
  · simp only [h3, ↓reduceIte, except_error_bind]
  simp only [h3, ↓reduceIte, except_ok_bind]
  rcases readEntries f b n (i + 1) (alignDown8 padded) pos4 with e | ⟨ns, offs', last⟩ <;> rfl

private theorem loop_spec_succ_tail (all : Slice U8) (f : ImageFormat)
    (hfu : f.usizeMax = Usize.max) (hfi : f.isizeMax = Isize.max.toNat)
    (w64 : System.Platform.numBits = 64)
    (a1 a2 fp file_len : U64) (hfl : file_len.val = (bytesOf all).size) (magic' hash' : Slice U8)
    (length stamp : U64) (count : Usize) (h24 : Array U8 24#usize) (h8' : Array U8 8#usize)
    (ver : U64) (secs : Usize) (end1 : U64)
    (n : Nat) (i p3 : Usize) (counts starts ends : Array Usize 20#usize)
    (cs offs : List Nat) (hn : i.val + (n + 1) = sectionCount)
    (hcs : cs.length = i.val) (hoffs : offs.length = i.val)
    (hinv : ∀ j < i.val, counts.val[j]!.val = cs[j]! ∧ starts.val[j]!.val = offs[j]! ∧
      ends.val[j]!.val = offs[j]! + cs[j]! * widths[j]! ∧
      offs[j]! + cs[j]! * widths[j]! ≤ (bytesOf all).size)
    (val2 val3 prod : U64) (w1 w2 w3 pos4 : Nat)
    (hval2 : val2.val = w2) (hval3 : val3.val = w3) (hprod : prod.val = w2 * w1)
    (d2 : w1 = widths.getD i.val 0) (hp3 : p3.val = pos4)
    (ih : ∀ (i' pos' : Usize) (endv' : U64) (counts' starts' ends' : Array Usize 20#usize)
      (cs' offs' : List Nat),
      i'.val + n = sectionCount → cs'.length = i'.val → offs'.length = i'.val →
      (∀ j < i'.val, counts'.val[j]!.val = cs'[j]! ∧ starts'.val[j]!.val = offs'[j]! ∧
        ends'.val[j]!.val = offs'[j]! + cs'[j]! * widths[j]! ∧
        offs'[j]! + cs'[j]! * widths[j]! ≤ (bytesOf all).size) →
      Kernel.flat.read_directory_loop0 all a1 a2 fp file_len pos' magic' hash' length stamp count
        counts' starts' ends' endv' i' h24 h8' ver secs end1 ⦃ s =>
        SumAgrees s (readEntries f (bytesOf all) n i'.val endv'.val pos'.val >>= fun x =>
          tailOf (bytesOf all) count.val (cs' ++ x.1) (offs' ++ x.2.1) x.2.2) ⦄) :
    (do
      let s : _root_.Sum (core.result.Result Kernel.flat.Layout Kernel.flat.Rejection)
        (_root_.Sum _ Kernel.flat.Layout) ←
        (do
          let s1 : _root_.Sum (core.result.Result Kernel.flat.Layout Kernel.flat.Rejection) _ ←
            (do
              let r5 ← core.option.Option.ok_or (val3.checked_add prod) Kernel.flat.Rejection.SectionOffset
              match r5 with
              | core.result.Result.Ok val5 =>
                let r6 ← core.option.Option.ok_or (val5.checked_add 7#u64) Kernel.flat.Rejection.SectionOffset
                match r6 with
                | core.result.Result.Ok val6 =>
                  if val6 &&& ~~~7#u64 > file_len then
                    ok (Sum.inl (core.result.Result.Err Kernel.flat.Rejection.SectionBounds))
                  else if prod > IScalar.hcast UScalarTy.U64 core.num.Isize.MAX then
                    ok (Sum.inl (core.result.Result.Err Kernel.flat.Rejection.SectionBounds))
                  else
                    let r7 ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from val2
                    let r8 ← core.result.Result.map_err
                      Kernel.flat.read_directory.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection
                      r7 ()
                    match r8 with
                    | core.result.Result.Ok val7 =>
                      let a2_1 ← counts.update i val7
                      let a3 ← starts.update i (UScalar.cast UScalarTy.Usize val3)
                      let a4 ← ends.update i (UScalar.cast UScalarTy.Usize (val3.wrapping_add prod))
                      ok (Sum.inr (a1, a2, fp, file_len, p3, magic', hash', length, stamp, count,
                        a2_1, a3, a4, val6 &&& ~~~7#u64, i.wrapping_add 1#usize, h24, h8', ver, secs, end1))
                    | core.result.Result.Err e => ok (Sum.inl (core.result.Result.Err e))
                | core.result.Result.Err e => ok (Sum.inl (core.result.Result.Err e))
              | core.result.Result.Err e => ok (Sum.inl (core.result.Result.Err e)))
          match s1 with
          | Sum.inl r5 => ok (Sum.inl r5)
          | Sum.inr t => ok (Sum.inr (Sum.inl t)))
      match s with
      | Sum.inl r => ok (Sum.inl r)
      | Sum.inr s2 =>
        match s2 with
        | Sum.inl t =>
          let (i5, i6, i7, i8, i9, s2_1, s3, i10, i11, i12, a2_1, a3, a4, i13, i14, a5, a6, i15, i16, i17) := t
          Kernel.flat.read_directory_loop0 all i5 i6 i7 i8 i9 s2_1 s3 i10 i11 i12 a2_1 a3 a4 i13 i14 a5 a6 i15 i16 i17
        | Sum.inr l => ok (Sum.inr l)) ⦃ s =>
      SumAgrees s (match checkedU64 (w3 + w2 * w1) with
        | none => .error .overflow
        | some sum => match checkedU64 (sum + 7) with
          | none => .error .overflow
          | some padded =>
            let next := alignDown8 padded
            if next > (bytesOf all).size ∨ w2 * w1 > f.isizeMax then .error .bounds
            else if w2 > f.usizeMax then .error .countRange
            else readEntries f (bytesOf all) n (i.val + 1) next pos4 >>= fun x =>
              tailOf (bytesOf all) count.val (cs ++ w2 :: x.1) (offs ++ w3 :: x.2.1) x.2.2) ⦄ := by
  have hU : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have hadd := U64.checked_add_bv_spec val3 prod
  rcases ha : val3.checked_add prod with _ | sm
  · rw [ha] at hadd
    simp only [core.option.Option.ok_or_none, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    have hc : checkedU64 (w3 + w2 * w1) = none := checkedU64_ge (by rw [← hval3, ← hprod]; omega)
    rw [hc]
    rfl
  rw [ha] at hadd
  obtain ⟨-, hsmv, -⟩ := hadd
  rw [hval3, hprod] at hsmv
  simp only [core.option.Option.ok_or_some, Std.bind_ok]
  have hcs1 : checkedU64 (w3 + w2 * w1) = some (w3 + w2 * w1) := checkedU64_lt (by
    rw [← hsmv]; have := sm.hBounds; simpa [UScalarTy.U64_numBits_eq] using this)
  rw [hcs1]
  dsimp only
  have h7 : (7#u64 : U64).val = 7 := by scalar_tac
  have hadd7 := U64.checked_add_bv_spec sm 7#u64
  rcases hb : sm.checked_add 7#u64 with _ | pad
  · rw [hb] at hadd7
    simp only [core.option.Option.ok_or_none, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    have hc : checkedU64 (w3 + w2 * w1 + 7) = none := checkedU64_ge (by rw [← hsmv, ← h7]; omega)
    rw [hc]
    rfl
  rw [hb] at hadd7
  obtain ⟨-, hpadv, -⟩ := hadd7
  rw [hsmv, h7] at hpadv
  simp only [core.option.Option.ok_or_some, Std.bind_ok]
  have hcs2 : checkedU64 (w3 + w2 * w1 + 7) = some (w3 + w2 * w1 + 7) := checkedU64_lt (by
    rw [← hpadv]; have := pad.hBounds; simpa [UScalarTy.U64_numBits_eq] using this)
  rw [hcs2]
  dsimp only
  have hend : (pad &&& ~~~7#u64).val = alignDown8 (w3 + w2 * w1 + 7) := by rw [and_not7_val, hpadv]
  have hmax : (IScalar.hcast .U64 core.num.Isize.MAX).val = Isize.max.toNat := by
    rw [IScalar.hcast_val_eq]
    simp [core.num.Isize.MAX, Isize.max, Isize.numBits, w64, UScalarTy.U64_numBits_eq]
  by_cases e1 : pad &&& ~~~7#u64 > file_len
  · simp only [e1, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [gt_iff_lt, UScalar.lt_equiv, hend, hfl] at e1
    rw [ite_eq_left (Or.inl e1)]
    rfl
  simp only [e1, ↓reduceIte]
  rw [gt_iff_lt, UScalar.lt_equiv, hend, hfl] at e1
  by_cases e2 : prod > IScalar.hcast .U64 core.num.Isize.MAX
  · simp only [e2, ↓reduceIte, Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [gt_iff_lt, UScalar.lt_equiv, hmax, hprod] at e2
    rw [ite_eq_left (Or.inr (by rw [hfi]; exact e2))]
    rfl
  simp only [e2, ↓reduceIte]
  rw [gt_iff_lt, UScalar.lt_equiv, hmax, hprod] at e2
  rw [ite_eq_right (by rw [hfi]; exact not_or.mpr ⟨e1, e2⟩)]
  rw [Std.bind_assoc, Std.bind_assoc]
  refine WP.spec_bind (try_from_usize_spec val2) fun r7 hr7 => ?_
  split at hr7
  swap
  · rename_i hcnt
    subst hr7
    simp only [core.result.Result.map_err_err,
      Kernel.flat.read_directory.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection,
      Kernel.flat.read_directory.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection.call_once,
      Std.bind_ok, bind_tc_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [hval2] at hcnt
    have hgt : w2 > f.usizeMax := by rw [hfu]; omega
    rw [ite_eq_left hgt]
    rfl
  rename_i hcnt
  obtain ⟨val7, rfl, hval7⟩ := hr7
  have hcnt' : ¬ w2 > f.usizeMax := by rw [hfu, ← hval2]; omega
  rw [ite_eq_right hcnt']
  simp only [core.result.Result.map_err_ok, Std.bind_ok]
  have hi20 : i.val < 20 := by simp only [sectionCount] at hn; omega
  simp only [arr_update _ i hi20, Std.bind_ok, uncurry_apply_pair]
  have hsz := usize_size_64 w64
  have h1 : (1#usize : Usize).val = 1 := by scalar_tac
  have hiv : (i.wrapping_add 1#usize).val = i.val + 1 := by
    rw [Usize.wrapping_add_val_eq, h1, hsz]; omega
  have hcl : cs.length = i.val := hcs
  have key := ih (i.wrapping_add 1#usize) p3 (pad &&& ~~~7#u64) (counts.set i val7)
    (starts.set i (UScalar.cast .Usize val3)) (ends.set i (UScalar.cast .Usize (val3.wrapping_add prod)))
    (cs ++ [w2]) (offs ++ [w3]) (by rw [hiv]; omega) (by simp [hcs, hiv]) (by simp [hoffs, hiv]) ?inv
  · rw [hiv, hend, hp3] at key
    simpa only [List.append_assoc, List.singleton_append] using key
  case inv =>
    intro j hj
    rw [hiv] at hj
    rw [set_getElem! _ _ _ _ hi20, set_getElem! _ _ _ _ hi20, set_getElem! _ _ _ _ hi20]
    by_cases hji : j = i.val
    · subst hji
      simp only [↓reduceIte]
      have ec : (cs ++ [w2])[i.val]! = w2 := by rw [← hcl]; exact append_get_eq
      have eo : (offs ++ [w3])[i.val]! = w3 := by rw [← hoffs]; exact append_get_eq
      have hwj : widths[i.val]! = w1 := by rw [d2, List.getElem!_eq_getElem?_getD]; rfl
      rw [ec, eo, hwj]
      have hw : 2 ^ UScalarTy.Usize.numBits = 2 ^ 64 := by simp [UScalarTy.numBits, w64]
      have b3 : w3 < 2 ^ 64 := by rw [← hval3]; have := val3.hBounds; simpa using this
      have bs : w3 + w2 * w1 < 2 ^ 64 := by rw [← hsmv]; have := sm.hBounds; simpa using this
      refine ⟨by rw [hval7, hval2], ?_, ?_, ?_⟩
      · rw [UScalar.cast_val_eq, hval3, hw, Nat.mod_eq_of_lt b3]
      · rw [UScalar.cast_val_eq, U64.wrapping_add_val_eq, hval3, hprod, hw]
        have : UScalar.size .U64 = 2 ^ 64 := by rw [UScalar.size_def]; rfl
        rw [this, Nat.mod_eq_of_lt bs, Nat.mod_eq_of_lt bs]
      · simp only [alignDown8, Nat.not_lt] at e1
        omega
    · have hjl : j < i.val := by omega
      simp only [hji, ↓reduceIte]
      rw [append_get_lt (by omega), append_get_lt (by omega)]
      exact hinv j hjl

private theorem loop_spec_succ_checks (all : Slice U8) (f : ImageFormat)
    (hfu : f.usizeMax = Usize.max) (hfi : f.isizeMax = Isize.max.toNat)
    (w64 : System.Platform.numBits = 64)
    (a1 a2 fp file_len : U64) (hfl : file_len.val = (bytesOf all).size) (magic' hash' : Slice U8)
    (length stamp : U64) (count : Usize) (h24 : Array U8 24#usize) (h8' : Array U8 8#usize)
    (ver : U64) (secs : Usize) (end1 : U64)
    (n : Nat) (i p3 : Usize) (endv : U64) (counts starts ends : Array Usize 20#usize)
    (cs offs : List Nat) (hn : i.val + (n + 1) = sectionCount)
    (hcs : cs.length = i.val) (hoffs : offs.length = i.val)
    (hinv : ∀ j < i.val, counts.val[j]!.val = cs[j]! ∧ starts.val[j]!.val = offs[j]! ∧
      ends.val[j]!.val = offs[j]! + cs[j]! * widths[j]! ∧
      offs[j]! + cs[j]! * widths[j]! ≤ (bytesOf all).size)
    (val0 val1 val2 val3 : U64) (w0 w1 w2 w3 pos4 : Nat)
    (hval0 : val0.val = w0) (hval1 : val1.val = w1) (hval2 : val2.val = w2) (hval3 : val3.val = w3)
    (hp3 : p3.val = pos4)
    (ih : ∀ (i' pos' : Usize) (endv' : U64) (counts' starts' ends' : Array Usize 20#usize)
      (cs' offs' : List Nat),
      i'.val + n = sectionCount → cs'.length = i'.val → offs'.length = i'.val →
      (∀ j < i'.val, counts'.val[j]!.val = cs'[j]! ∧ starts'.val[j]!.val = offs'[j]! ∧
        ends'.val[j]!.val = offs'[j]! + cs'[j]! * widths[j]! ∧
        offs'[j]! + cs'[j]! * widths[j]! ≤ (bytesOf all).size) →
      Kernel.flat.read_directory_loop0 all a1 a2 fp file_len pos' magic' hash' length stamp count
        counts' starts' ends' endv' i' h24 h8' ver secs end1 ⦃ s =>
        SumAgrees s (readEntries f (bytesOf all) n i'.val endv'.val pos'.val >>= fun x =>
          tailOf (bytesOf all) count.val (cs' ++ x.1) (offs' ++ x.2.1) x.2.2) ⦄) :
    (do
      let s : _root_.Sum (core.result.Result Kernel.flat.Layout Kernel.flat.Rejection)
        (_root_.Sum _ Kernel.flat.Layout) ←
        (do
          let r4 ← core.option.Option.ok_or (val2.checked_mul val1) Kernel.flat.Rejection.SectionSize
          let s1 : _root_.Sum (core.result.Result Kernel.flat.Layout Kernel.flat.Rejection) _ ←
            match r4 with
            | core.result.Result.Ok prod =>
                if (val0 != UScalar.cast .U64 (i.wrapping_add 1#usize)) = true then
                  ok (Sum.inl (core.result.Result.Err Kernel.flat.Rejection.Directory))
                else
                  let i7 ← Array.index_usize Kernel.flat.WIDTHS i
                  if (val1 != i7) = true then
                    ok (Sum.inl (core.result.Result.Err Kernel.flat.Rejection.Directory))
                  else if (val3 != endv) = true then
                    ok (Sum.inl (core.result.Result.Err Kernel.flat.Rejection.Directory))
                  else
                    let i8 ← val3 % 8#u64
                    if (i8 != 0#u64) = true then
                      ok (Sum.inl (core.result.Result.Err Kernel.flat.Rejection.Directory))
                    else
                      let r5 ← core.option.Option.ok_or (val3.checked_add prod) Kernel.flat.Rejection.SectionOffset
                      match r5 with
                      | core.result.Result.Ok val5 =>
                        let r6 ← core.option.Option.ok_or (val5.checked_add 7#u64) Kernel.flat.Rejection.SectionOffset
                        match r6 with
                        | core.result.Result.Ok val6 =>
                          if val6 &&& ~~~7#u64 > file_len then
                            ok (Sum.inl (core.result.Result.Err Kernel.flat.Rejection.SectionBounds))
                          else if prod > IScalar.hcast UScalarTy.U64 core.num.Isize.MAX then
                            ok (Sum.inl (core.result.Result.Err Kernel.flat.Rejection.SectionBounds))
                          else
                            let r7 ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from val2
                            let r8 ← core.result.Result.map_err
                              Kernel.flat.read_directory.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection
                              r7 ()
                            match r8 with
                            | core.result.Result.Ok val7 =>
                              let a2_1 ← counts.update i val7
                              let a3 ← starts.update i (UScalar.cast UScalarTy.Usize val3)
                              let a4 ← ends.update i (UScalar.cast UScalarTy.Usize (val3.wrapping_add prod))
                              ok (Sum.inr (a1, a2, fp, file_len, p3, magic', hash', length, stamp, count,
                                a2_1, a3, a4, val6 &&& ~~~7#u64, i.wrapping_add 1#usize, h24, h8', ver, secs, end1))
                            | core.result.Result.Err e => ok (Sum.inl (core.result.Result.Err e))
                        | core.result.Result.Err e => ok (Sum.inl (core.result.Result.Err e))
                      | core.result.Result.Err e => ok (Sum.inl (core.result.Result.Err e))
            | core.result.Result.Err e => ok (Sum.inl (core.result.Result.Err e))
          match s1 with
          | Sum.inl r5 => ok (Sum.inl r5)
          | Sum.inr t => ok (Sum.inr (Sum.inl t)))
      match s with
      | Sum.inl r => ok (Sum.inl r)
      | Sum.inr s2 =>
        match s2 with
        | Sum.inl t =>
          let (i5, i6, i7, i8, i9, s2_1, s3, i10, i11, i12, a2_1, a3, a4, i13, i14, a5, a6, i15, i16, i17) := t
          Kernel.flat.read_directory_loop0 all i5 i6 i7 i8 i9 s2_1 s3 i10 i11 i12 a2_1 a3 a4 i13 i14 a5 a6 i15 i16 i17
        | Sum.inr l => ok (Sum.inr l)) ⦃ s =>
      SumAgrees s (match checkedU64 (w2 * w1) with
        | none => .error .overflow
        | some bytes =>
          if w0 ≠ i.val + 1 ∨ w1 ≠ widths.getD i.val 0 ∨ w3 ≠ endv.val ∨ w3 % 8 ≠ 0 then
            .error .directory
          else match checkedU64 (w3 + bytes) with
          | none => .error .overflow
          | some sum => match checkedU64 (sum + 7) with
            | none => .error .overflow
            | some padded =>
              let next := alignDown8 padded
              if next > (bytesOf all).size ∨ bytes > f.isizeMax then .error .bounds
              else if w2 > f.usizeMax then .error .countRange
              else readEntries f (bytesOf all) n (i.val + 1) next pos4 >>= fun x =>
                tailOf (bytesOf all) count.val (cs ++ w2 :: x.1) (offs ++ w3 :: x.2.1) x.2.2) ⦄ := by
  have hU : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have hmul := U64.checked_mul_bv_spec val2 val1
  rcases hm : val2.checked_mul val1 with _ | prod
  · rw [hm] at hmul
    simp only [Std.bind_ok, core.option.Option.ok_or_none, WP.spec_ok, SumAgrees, Agrees]
    have hc : checkedU64 (w2 * w1) = none := checkedU64_ge (by rw [← hval2, ← hval1]; omega)
    rw [hc]
    rfl
  rw [hm] at hmul
  obtain ⟨hmb, hprod, -⟩ := hmul
  simp only [Std.bind_ok, core.option.Option.ok_or_some]
  have hcm : checkedU64 (w2 * w1) = some (w2 * w1) := checkedU64_lt (by rw [← hval2, ← hval1]; omega)
  rw [hcm]
  dsimp only
  rw [hval2, hval1] at hprod
  have hi1 : (UScalar.cast .U64 (i.wrapping_add 1#usize)).val = i.val + 1 := by
    have hsz := usize_size_64 w64
    have h1 : (1#usize : Usize).val = 1 := by scalar_tac
    have : i.val < 20 := by simp only [sectionCount] at hn; omega
    rw [UScalar.cast_val_eq, Usize.wrapping_add_val_eq, h1, hsz]
    simp only [UScalarTy.U64_numBits_eq]; omega
  rw [arr_index Kernel.flat.WIDTHS i (by simp only [sectionCount] at hn; omega)]
  have hw := widths_val i.val (by simp only [sectionCount] at hn; omega)
  by_cases d1 : (val0 != UScalar.cast .U64 (i.wrapping_add 1#usize)) = true
  · rw [ite_eq_left d1]
    simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [bne_val, hi1, hval0] at d1
    rw [ite_eq_left (Or.inl d1)]
    rfl
  rw [ite_eq_right d1, Std.bind_ok]
  rw [bne_val, hi1, hval0, not_not] at d1
  by_cases d2 : (val1 != Kernel.flat.WIDTHS.val[i.val]!) = true
  · rw [ite_eq_left d2]
    simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [bne_val, hw, hval1] at d2
    rw [ite_eq_left (Or.inr (Or.inl d2))]
    rfl
  rw [ite_eq_right d2]
  rw [bne_val, hw, hval1, not_not] at d2
  by_cases d3 : (val3 != endv) = true
  · rw [ite_eq_left d3]
    simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [bne_val, hval3] at d3
    rw [ite_eq_left (Or.inr (Or.inr (Or.inl d3)))]
    rfl
  rw [ite_eq_right d3]
  rw [bne_val, hval3, not_not] at d3
  have h8 : (8#u64 : U64).val = 8 := by scalar_tac
  have hz : (0#u64 : U64).val = 0 := by scalar_tac
  rw [Std.bind_assoc, Std.bind_assoc]
  refine WP.spec_bind (UScalar.rem_spec val3 (y := 8#u64) (by scalar_tac)) fun i8 hi8 => ?_
  rw [h8] at hi8
  by_cases d4 : (i8 != 0#u64) = true
  · rw [ite_eq_left d4]
    simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees]
    rw [bne_val, hi8, hz, hval3] at d4
    rw [ite_eq_left (Or.inr (Or.inr (Or.inr d4)))]
    rfl
  rw [ite_eq_right d4]
  rw [bne_val, hi8, hz, hval3, not_not, d3] at d4
  rw [ite_eq_right (by simp only [d1, d2, d3, d4, ne_eq, not_true_eq_false, or_self, not_false_eq_true])]
  rw [← Std.bind_assoc]
  exact loop_spec_succ_tail all f hfu hfi w64 a1 a2 fp file_len hfl magic' hash' length stamp
    count h24 h8' ver secs end1 n i p3 counts starts ends cs offs hn hcs hoffs hinv
    val2 val3 prod w1 w2 w3 pos4 hval2 hval3 hprod d2 hp3 ih

/-- The directory loop from section `i` on, with sections below `i` read into the arrays. -/
theorem loop_spec (all : Slice U8) (f : ImageFormat) (hfu : f.usizeMax = Usize.max)
    (hfi : f.isizeMax = Isize.max.toNat) (w64 : System.Platform.numBits = 64)
    (a1 a2 fp file_len : U64) (hfl : file_len.val = (bytesOf all).size) (magic' hash' : Slice U8)
    (length stamp : U64) (count : Usize) (h24 : Array U8 24#usize) (h8 : Array U8 8#usize)
    (ver : U64) (secs : Usize) (end1 : U64) :
    ∀ (n : Nat) (i pos : Usize) (endv : U64) (counts starts ends : Array Usize 20#usize)
      (cs offs : List Nat),
      i.val + n = sectionCount → cs.length = i.val → offs.length = i.val →
      (∀ j < i.val, counts.val[j]!.val = cs[j]! ∧ starts.val[j]!.val = offs[j]! ∧
        ends.val[j]!.val = offs[j]! + cs[j]! * widths[j]! ∧
        offs[j]! + cs[j]! * widths[j]! ≤ (bytesOf all).size) →
      Kernel.flat.read_directory_loop0 all a1 a2 fp file_len pos magic' hash' length stamp count counts
        starts ends endv i h24 h8 ver secs end1 ⦃ s =>
        SumAgrees s (readEntries f (bytesOf all) n i.val endv.val pos.val >>= fun x =>
          tailOf (bytesOf all) count.val (cs ++ x.1) (offs ++ x.2.1) x.2.2) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i pos endv counts starts ends cs offs hn hcs hoffs hinv
    exact loop_spec_zero all f w64 a1 a2 fp file_len hfl magic' hash' length stamp count h24 h8
      ver secs end1 i pos endv counts starts ends cs offs hn hcs hoffs hinv
  | succ n ih =>
    intro i pos endv counts starts ends cs offs hn hcs hoffs hinv
    have hi : i < Kernel.flat.SECTIONS := by
      have : Kernel.flat.SECTIONS.val = sectionCount := by unfold Kernel.flat.SECTIONS; rfl
      simp only [sectionCount] at hn this; scalar_tac
    unfold Kernel.flat.read_directory_loop0
    simp only [hi, ↓reduceIte]
    have hE := readEntries_succ_eq f (bytesOf all) n i.val endv.val pos.val count.val cs offs
    obtain ⟨r0, p0, h0eq, h0⟩ := word_eq all pos
    rw [h0eq]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rcases r0 with val0 | e
    swap
    · split at h0
      · obtain ⟨_, hc, -⟩ := h0; cases hc
      rename_i hl0
      cases h0
      rw [hE]
      simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees, readWord, hl0, except_error_bind]
      rfl
    split at h0
    swap; · cases h0
    rename_i w0 hl0
    obtain ⟨v0, hv0, hval0, hp0⟩ := h0
    cases hv0
    simp only [readWord, hl0, except_ok_bind] at hE
    obtain ⟨r1, p1, h1eq, h1⟩ := word_eq all p0
    rw [h1eq]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [hp0] at h1
    rcases r1 with val1 | e
    swap
    · split at h1
      · obtain ⟨_, hc, -⟩ := h1; cases hc
      rename_i hl1
      cases h1
      rw [hE]
      simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees, hl1, except_error_bind]
      rfl
    split at h1
    swap; · cases h1
    rename_i w1 hl1
    obtain ⟨v1, hv1, hval1, hp1⟩ := h1
    cases hv1
    simp only [hl1, except_ok_bind] at hE
    obtain ⟨r2, p2, h2eq, h2⟩ := word_eq all p1
    rw [h2eq]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [hp1] at h2
    rcases r2 with val2 | e
    swap
    · split at h2
      · obtain ⟨_, hc, -⟩ := h2; cases hc
      rename_i hl2
      cases h2
      rw [hE]
      simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees, hl2, except_error_bind]
      rfl
    split at h2
    swap; · cases h2
    rename_i w2 hl2
    obtain ⟨v2, hv2, hval2, hp2⟩ := h2
    cases hv2
    simp only [hl2, except_ok_bind] at hE
    obtain ⟨r3, p3, h3eq, h3⟩ := word_eq all p2
    rw [h3eq]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [hp2] at h3
    rcases r3 with val3 | e
    swap
    · split at h3
      · obtain ⟨_, hc, -⟩ := h3; cases hc
      rename_i hl3
      cases h3
      rw [hE]
      simp only [Std.bind_ok, WP.spec_ok, SumAgrees, Agrees, hl3, except_error_bind]
      rfl
    split at h3
    swap; · cases h3
    rename_i w3 hl3
    obtain ⟨v3, hv3, hval3, hp3⟩ := h3
    cases hv3
    simp only [hl3, except_ok_bind] at hE
    rw [hE]
    simp only [lift, Std.bind_ok]
    exact loop_spec_succ_checks all f hfu hfi w64 a1 a2 fp file_len hfl magic' hash' length stamp
      count h24 h8 ver secs end1 n i p3 endv counts starts ends cs offs hn hcs hoffs hinv
      val0 val1 val2 val3 w0 w1 w2 w3 (pos.val + 8 + 8 + 8 + 8) hval0 hval1 hval2 hval3 hp3 ih

private def loadDirectoryRawTail (f : ImageFormat) (b : ByteArray) (pos : Nat) :
    Except LoadError Directory := do
  let (count, pos) ← readWord b pos
  if count > f.usizeMax then .error .countRange
  let (nsec, pos) ← readWord b pos
  if nsec ≠ sectionCount then .error .sizeMismatch
  let (flen, pos) ← readWord b pos
  if flen ≠ b.size then .error .sizeMismatch
  let (counts, offsets, last) ← readEntries f b sectionCount 0 headerLen pos
  let d : Directory := ⟨count, counts, offsets⟩
  if last ≠ b.size ∨ ¬ countsOK d.countOf (2 ^ 32 - 1) then .error .counts
  if d.countOf HINT_TABLE ≠ hintKeys (d.countOf PACKED_NODES) (d.countOf NAMES) + 1 then .error .hints
  if leNat b ((d.rangeOf HINT_TABLE).2 - 4) 4 ≠ some (d.countOf HINTS) then .error .hints
  if ¬ capacityOK (d.countOf LEVEL_TABLE) (d.countOf LEVELS) ∨
      ¬ capacityOK (d.countOf NAME_TABLE) (d.countOf NAMES) ∨
      ¬ capacityOK (d.countOf DISPLAY_TABLE) (d.countOf NAMES) then .error .capacity
  .ok d

private theorem loadDirectory_part2 (f : ImageFormat) (b : ByteArray) (pos : Nat) :
    loadDirectoryRawTail f b pos =
      (readWord b pos >>= fun (count, pos) =>
        if count > f.usizeMax then .error .countRange else
        readWord b pos >>= fun (nsec, pos) =>
        if nsec ≠ sectionCount then .error .sizeMismatch else
        readWord b pos >>= fun (flen, pos) =>
        if flen ≠ b.size then .error .sizeMismatch else
        readEntries f b sectionCount 0 headerLen pos >>= fun x =>
          tailOf b count x.1 x.2.1 x.2.2) := by
  unfold loadDirectoryRawTail
  rcases readWord b pos with e | ⟨count, pos⟩; · rfl
  simp only [except_ok_bind]
  by_cases h6 : count > f.usizeMax; · rw [ite_eq_left h6, ite_eq_left h6, except_error_bind]
  rw [ite_eq_right h6, ite_eq_right h6]
  rcases readWord b pos with e | ⟨nsec, pos⟩; · rfl
  simp only [except_ok_bind]
  by_cases h7 : nsec ≠ sectionCount; · rw [ite_eq_left h7, ite_eq_left h7, except_error_bind]
  rw [ite_eq_right h7, ite_eq_right h7]
  rcases readWord b pos with e | ⟨flen, pos⟩; · rfl
  simp only [except_ok_bind]
  by_cases h8 : flen ≠ b.size; · rw [ite_eq_left h8, ite_eq_left h8, except_error_bind]
  rw [ite_eq_right h8, ite_eq_right h8]
  rcases readEntries f b sectionCount 0 headerLen pos with e | ⟨cs, offs, last⟩; · rfl
  simp only [except_ok_bind, tailOf]

private def loadDirectoryRawAfterVer (f : ImageFormat) (b : ByteArray) (pos : Nat) :
    Except LoadError Directory := do
  let (h, pos) ← readBytes b pos 24
  if h ≠ hashId then .error .hashAbi
  let (abi, pos) ← readWord b pos
  if abi ≠ f.abi then .error .hashAbi
  let (len, pos) ← readWord b pos
  let (stamp, pos) ← readWord b pos
  if (len, stamp) ≠ f.source then .error .identity
  loadDirectoryRawTail f b pos

private theorem loadDirectory_part1b (f : ImageFormat) (b : ByteArray) (pos : Nat) :
    loadDirectoryRawAfterVer f b pos =
      (readBytes b pos 24 >>= fun (h, pos) =>
        if h ≠ hashId then .error .hashAbi else
        readWord b pos >>= fun (abi, pos) =>
        if abi ≠ f.abi then .error .hashAbi else
        readWord b pos >>= fun (len, pos) =>
        readWord b pos >>= fun (stamp, pos) =>
        if (len, stamp) ≠ f.source then .error .identity else
        loadDirectoryRawTail f b pos) := by
  unfold loadDirectoryRawAfterVer
  rcases readBytes b pos 24 with e | ⟨h, pos⟩; · rfl
  simp only [except_ok_bind]
  by_cases h3 : h ≠ hashId; · rw [ite_eq_left h3, ite_eq_left h3, except_error_bind]
  rw [ite_eq_right h3, ite_eq_right h3]
  rcases readWord b pos with e | ⟨abi, pos⟩; · rfl
  simp only [except_ok_bind]
  by_cases h4 : abi ≠ f.abi; · rw [ite_eq_left h4, ite_eq_left h4, except_error_bind]
  rw [ite_eq_right h4, ite_eq_right h4]
  rcases readWord b pos with e | ⟨len, pos⟩; · rfl
  simp only [except_ok_bind]
  rcases readWord b pos with e | ⟨stamp, pos⟩; · rfl
  simp only [except_ok_bind]
  by_cases h5 : (len, stamp) ≠ f.source; · rw [ite_eq_left h5, ite_eq_left h5, except_error_bind]
  rw [ite_eq_right h5, ite_eq_right h5]

private theorem loadDirectory_part1a (f : ImageFormat) (b : ByteArray) :
    loadDirectory f b =
      (readBytes b 0 8 >>= fun (mg, pos) =>
        if mg ≠ magic then .error .format else
        readWord b pos >>= fun (ver, pos) =>
        if ver ≠ version then .error .format else
        loadDirectoryRawAfterVer f b pos) := by
  unfold loadDirectory
  rcases readBytes b 0 8 with e | ⟨mg, pos⟩; · rfl
  simp only [except_ok_bind]
  by_cases h1 : mg ≠ magic; · rw [ite_eq_left h1, ite_eq_left h1, except_error_bind]
  rw [ite_eq_right h1, ite_eq_right h1]
  rcases readWord b pos with e | ⟨ver, pos⟩; · rfl
  simp only [except_ok_bind]
  by_cases h2 : ver ≠ version; · rw [ite_eq_left h2, ite_eq_left h2, except_error_bind]
  rw [ite_eq_right h2, ite_eq_right h2]
  rfl

private theorem read_directory_tail_spec (all : Slice U8) (s1 s2 fp : U64)
    (w64 : System.Platform.numBits = 64) (p5 : Usize) (hp5 : p5.val = 64)
    (val val2 : Slice U8) (val4 val5 : U64) :
    (do
      let (r6, pos6) ← Kernel.flat.word all p5
      match r6 with
      | core.result.Result.Ok val6 =>
        let r7 ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from val6
        let r8 ← core.result.Result.map_err
          Kernel.flat.read_directory.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection
          r7 ()
        match r8 with
        | core.result.Result.Ok val7 =>
          let (r9, pos7) ← Kernel.flat.word all pos6
          match r9 with
          | core.result.Result.Ok val8 =>
            if (val8 != UScalar.cast .U64 Kernel.flat.SECTIONS) = true
            then ok (core.result.Result.Err Kernel.flat.Rejection.Size)
            else
              let (r10, pos8) ← Kernel.flat.word all pos7
              match r10 with
              | core.result.Result.Ok val9 =>
                if (val9 != UScalar.cast .U64 all.len) = true
                then ok (core.result.Result.Err Kernel.flat.Rejection.Size)
                else
                  let «end» ← Kernel.flat.HEADER
                  let s ← Kernel.flat.read_directory_loop0 all s1 s2 fp
                    (UScalar.cast .U64 all.len) pos8 val val2 val4 val5 val7
                    (Array.repeat 20#usize 0#usize) (Array.repeat 20#usize 0#usize)
                    (Array.repeat 20#usize 0#usize) «end» 0#usize Kernel.flat.HASH
                    Kernel.flat.MAGIC Kernel.flat.VERSION Kernel.flat.SECTIONS «end»
                  match s with
                  | Sum.inl r11 => ok r11
                  | Sum.inr l => ok (core.result.Result.Ok l)
              | core.result.Result.Err e => ok (core.result.Result.Err e)
          | core.result.Result.Err e => ok (core.result.Result.Err e)
        | core.result.Result.Err e => ok (core.result.Result.Err e)
      | core.result.Result.Err e => ok (core.result.Result.Err e)) ⦃ r =>
      Agrees r (loadDirectoryRawTail (formatOf (s1, s2) fp) (bytesOf all) 64) ⦄ := by
  obtain ⟨r6, p6, h6eq, h6⟩ := word_eq all p5
  rw [h6eq]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hp5] at h6
  rcases r6 with val6 | e
  swap
  · dsimp only
    split at h6
    · obtain ⟨_, hc, -⟩ := h6; cases hc
    rename_i hl6
    cases h6
    simp only [WP.spec_ok]
    rw [loadDirectory_part2]
    simp only [readWord, hl6, except_error_bind]
    rfl
  dsimp only
  split at h6
  swap; · cases h6
  rename_i w6 hl6
  obtain ⟨v6, hv6, hval6, hp6⟩ := h6
  cases hv6
  refine WP.spec_bind (try_from_usize_spec val6) fun r7 hr7 => ?_
  split at hr7
  swap
  · rename_i hcnt
    subst hr7
    simp only [core.result.Result.map_err_err,
      Kernel.flat.read_directory.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection,
      Kernel.flat.read_directory.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection.call_once,
      Std.bind_ok, bind_tc_ok, WP.spec_ok]
    have hgt : Usize.max < w6 := by omega
    rw [loadDirectory_part2]
    simp only [readWord, hl6, except_ok_bind, formatOf, gt_iff_lt, hgt, ↓reduceIte]
    rfl
  rename_i hcnt
  obtain ⟨val7, rfl, hval7⟩ := hr7
  simp only [core.result.Result.map_err_ok, Std.bind_ok]
  have hcnt' : ¬ Usize.max < w6 := by omega
  obtain ⟨r8, p8, h8eq, h8⟩ := word_eq all p6
  rw [h8eq]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hp6] at h8
  rcases r8 with val8 | e
  swap
  · dsimp only
    split at h8
    · obtain ⟨_, hc, -⟩ := h8; cases hc
    rename_i hl8
    cases h8
    simp only [WP.spec_ok]
    rw [loadDirectory_part2]
    simp only [readWord, hl6, except_ok_bind, formatOf, gt_iff_lt, hcnt', ↓reduceIte, hl8,
      except_error_bind]
    rfl
  dsimp only
  split at h8
  swap; · cases h8
  rename_i w8 hl8
  obtain ⟨v8, hv8, hval8, hp8⟩ := h8
  cases hv8
  have hi3v : (UScalar.cast .U64 Kernel.flat.SECTIONS).val = sectionCount := by
    unfold Kernel.flat.SECTIONS; rw [UScalar.cast_val_eq]; simp [sectionCount]
  split
  · rename_i hne
    simp only [WP.spec_ok]
    rw [bne_val, hi3v, hval8] at hne
    rw [loadDirectory_part2]
    simp only [readWord, hl6, except_ok_bind, formatOf, gt_iff_lt, hcnt', ↓reduceIte, hl8, hne,
      ne_eq, not_false_eq_true]
    rfl
  rename_i hc8
  rw [bne_val, hi3v, hval8, not_not] at hc8
  obtain ⟨r9, p9, h9eq, h9⟩ := word_eq all p8
  rw [h9eq]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hp8] at h9
  rcases r9 with val9 | e
  swap
  · dsimp only
    split at h9
    · obtain ⟨_, hc, -⟩ := h9; cases hc
    rename_i hl9
    cases h9
    simp only [WP.spec_ok]
    rw [loadDirectory_part2]
    simp only [readWord, hl6, except_ok_bind, formatOf, gt_iff_lt, hcnt', ↓reduceIte, hl8, hc8,
      ne_eq, not_true_eq_false, hl9, except_error_bind]
    rfl
  dsimp only
  split at h9
  swap; · cases h9
  rename_i w9 hl9
  obtain ⟨v9, hv9, hval9, hp9⟩ := h9
  cases hv9
  have hflv : (UScalar.cast .U64 all.len).val = (bytesOf all).size := by
    rw [bytesOf_size, UScalar.cast_val_eq, Slice.len_val]
    apply Nat.mod_eq_of_lt
    have := Slice.length_ineq all
    have : Usize.max < 2 ^ 64 := by simp [Usize.max, Usize.numBits, w64]
    simp only [UScalarTy.numBits]
    have : all.length = all.val.length := rfl
    omega
  split
  · rename_i hne
    simp only [WP.spec_ok]
    rw [bne_val, hflv, hval9] at hne
    rw [loadDirectory_part2]
    simp only [readWord, hl6, except_ok_bind, formatOf, gt_iff_lt, hcnt', ↓reduceIte, hl8, hc8,
      ne_eq, not_true_eq_false, hl9, hne, not_false_eq_true]
    rfl
  rename_i hc9
  rw [bne_val, hflv, hval9, not_not] at hc9
  refine WP.spec_bind header_spec fun hd hhd => ?_
  have hload : loadDirectoryRawTail (formatOf (s1, s2) fp) (bytesOf all) 64 =
      (readEntries (formatOf (s1, s2) fp) (bytesOf all) 20 0 headerLen 88 >>= fun x =>
        tailOf (bytesOf all) val7.val x.1 x.2.1 x.2.2) := by
    rw [loadDirectory_part2]
    simp only [readWord, hl6, except_ok_bind, formatOf, gt_iff_lt, hcnt', ↓reduceIte, hl8, hc8,
      ne_eq, not_true_eq_false, hl9, hc9, hval7, hval6]
    rfl
  rw [hload]
  have hp9' : p9.val = 88 := by rw [hp9]
  refine WP.spec_bind (loop_spec all (formatOf (s1, s2) fp) rfl rfl w64 s1 s2 fp
    (UScalar.cast .U64 all.len) hflv val val2 val4 val5 val7
    Kernel.flat.HASH Kernel.flat.MAGIC Kernel.flat.VERSION Kernel.flat.SECTIONS hd 20 0#usize p9 hd
    (Array.repeat 20#usize 0#usize) (Array.repeat 20#usize 0#usize) (Array.repeat 20#usize 0#usize) [] []
    (by simp [sectionCount]) (by simp) (by simp) (by simp)) fun sres hsres => ?_
  rw [hp9', hhd] at hsres
  rcases sres with r11 | l <;> simp only [WP.spec_ok] <;> simpa [SumAgrees] using hsres

private theorem read_directory_mid_spec (all : Slice U8) (s1 s2 fp : U64)
    (w64 : System.Platform.numBits = 64) (p1 : Usize) (hp1' : p1.val = 16) (val : Slice U8) :
    (do
      let (r2, pos2) ← Kernel.flat.take all p1 24#usize
      match r2 with
      | core.result.Result.Ok val2 =>
        let b1 ← core.cmp.impls.PartialEqShared.ne
          (Kernel.Slice.Insts.CoreCmpPartialEqArray 24#usize core.cmp.PartialEqU8) val2 Kernel.flat.HASH
        if b1 = true
        then ok (core.result.Result.Err Kernel.flat.Rejection.HashOrAbi)
        else
          let (r3, pos3) ← Kernel.flat.word all pos2
          match r3 with
          | core.result.Result.Ok val3 =>
            if (val3 != fp) = true
            then ok (core.result.Result.Err Kernel.flat.Rejection.HashOrAbi)
            else
              let (r4, pos4) ← Kernel.flat.word all pos3
              match r4 with
              | core.result.Result.Ok val4 =>
                let (r5, pos5) ← Kernel.flat.word all pos4
                match r5 with
                | core.result.Result.Ok val5 =>
                  if (val4 != s1) = true
                  then ok (core.result.Result.Err Kernel.flat.Rejection.Identity)
                  else if (val5 != s2) = true
                  then ok (core.result.Result.Err Kernel.flat.Rejection.Identity)
                  else
                    let (r6, pos6) ← Kernel.flat.word all pos5
                    match r6 with
                    | core.result.Result.Ok val6 =>
                      let r7 ← Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from val6
                      let r8 ← core.result.Result.map_err
                        Kernel.flat.read_directory.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRejection
                        r7 ()
                      match r8 with
                      | core.result.Result.Ok val7 =>
                        let (r9, pos7) ← Kernel.flat.word all pos6
                        match r9 with
                        | core.result.Result.Ok val8 =>
                          if (val8 != UScalar.cast .U64 Kernel.flat.SECTIONS) = true
                          then ok (core.result.Result.Err Kernel.flat.Rejection.Size)
                          else
                            let (r10, pos8) ← Kernel.flat.word all pos7
                            match r10 with
                            | core.result.Result.Ok val9 =>
                              if (val9 != UScalar.cast .U64 all.len) = true
                              then ok (core.result.Result.Err Kernel.flat.Rejection.Size)
                              else
                                let «end» ← Kernel.flat.HEADER
                                let s ← Kernel.flat.read_directory_loop0 all s1 s2 fp
                                  (UScalar.cast .U64 all.len) pos8 val val2 val4 val5 val7
                                  (Array.repeat 20#usize 0#usize) (Array.repeat 20#usize 0#usize)
                                  (Array.repeat 20#usize 0#usize) «end» 0#usize Kernel.flat.HASH
                                  Kernel.flat.MAGIC Kernel.flat.VERSION Kernel.flat.SECTIONS «end»
                                match s with
                                | Sum.inl r11 => ok r11
                                | Sum.inr l => ok (core.result.Result.Ok l)
                            | core.result.Result.Err e => ok (core.result.Result.Err e)
                        | core.result.Result.Err e => ok (core.result.Result.Err e)
                      | core.result.Result.Err e => ok (core.result.Result.Err e)
                    | core.result.Result.Err e => ok (core.result.Result.Err e)
                | core.result.Result.Err e => ok (core.result.Result.Err e)
              | core.result.Result.Err e => ok (core.result.Result.Err e)
          | core.result.Result.Err e => ok (core.result.Result.Err e)
      | core.result.Result.Err e => ok (core.result.Result.Err e)) ⦃ r =>
      Agrees r (loadDirectoryRawAfterVer (formatOf (s1, s2) fp) (bytesOf all) 16) ⦄ := by
  have h24v : (24#usize : Usize).val = 24 := rfl
  obtain ⟨r2, p2, h2eq, h2⟩ := take_eq all p1 24#usize
  rw [h2eq]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hp1', h24v] at h2
  rcases r2 with val2 | e
  swap
  · dsimp only
    split at h2
    · obtain ⟨_, hc, -⟩ := h2; cases hc
    rename_i hle2
    cases h2
    simp only [WP.spec_ok]
    have hb2 : bytesAt (bytesOf all) 16 24 = none := by rw [bytesAt_bytesOf, ite_eq_right hle2]
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_error_bind]
    rfl
  dsimp only
  split at h2
  swap; · cases h2
  rename_i hle2
  obtain ⟨s2', hs2, hsv2, hp2⟩ := h2
  cases hs2
  have hb2 := bytesAt_ok all hle2 hsv2
  refine WP.spec_bind (ne_array_spec val2 Kernel.flat.HASH) fun b2 hb2' => ?_
  by_cases hbt : b2 = true
  · rw [ite_eq_left hbt]
    simp only [WP.spec_ok]
    have hne : u8s val2.val ≠ hashId := by
      rw [← hash_eq, Ne, u8s_inj]; simpa [hbt] using hb2'.symm
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_ok_bind, hne, ne_eq, not_false_eq_true, ↓reduceIte]
    rfl
  rw [ite_eq_right hbt]
  have hhs : u8s val2.val = hashId := by
    rw [← hash_eq, u8s_inj]; simpa [hbt] using hb2'.symm
  obtain ⟨r3, p3, h3eq, h3⟩ := word_eq all p2
  rw [h3eq]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hp2] at h3
  rcases r3 with val3 | e
  swap
  · dsimp only
    split at h3
    · obtain ⟨_, hc, -⟩ := h3; cases hc
    rename_i hl3
    cases h3
    simp only [WP.spec_ok]
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_ok_bind, hhs, ne_eq, not_true_eq_false, ↓reduceIte,
      readWord, hl3, except_error_bind]
    rfl
  dsimp only
  split at h3
  swap; · cases h3
  rename_i w3 hl3
  obtain ⟨v3, hv3, hval3, hp3⟩ := h3
  cases hv3
  by_cases hne : (val3 != fp) = true
  · rw [ite_eq_left hne]
    simp only [WP.spec_ok]
    rw [bne_val, hval3] at hne
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_ok_bind, hhs, ne_eq, not_true_eq_false, ↓reduceIte,
      readWord, hl3, formatOf, hne, not_false_eq_true]
    rfl
  rw [ite_eq_right hne]
  rw [bne_val, hval3, not_not] at hne
  obtain ⟨r4, p4, h4eq, h4⟩ := word_eq all p3
  rw [h4eq]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hp3] at h4
  rcases r4 with val4 | e
  swap
  · dsimp only
    split at h4
    · obtain ⟨_, hc, -⟩ := h4; cases hc
    rename_i hl4
    cases h4
    simp only [WP.spec_ok]
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_ok_bind, hhs, ne_eq, not_true_eq_false, ↓reduceIte,
      readWord, hl3, formatOf, hne, hl4, except_error_bind]
    rfl
  dsimp only
  split at h4
  swap; · cases h4
  rename_i w4 hl4
  obtain ⟨v4, hv4, hval4, hp4⟩ := h4
  cases hv4
  obtain ⟨r5, p5, h5eq, h5⟩ := word_eq all p4
  rw [h5eq]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rw [hp4] at h5
  rcases r5 with val5 | e
  swap
  · dsimp only
    split at h5
    · obtain ⟨_, hc, -⟩ := h5; cases hc
    rename_i hl5
    cases h5
    simp only [WP.spec_ok]
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_ok_bind, hhs, ne_eq, not_true_eq_false, ↓reduceIte,
      readWord, hl3, formatOf, hne, hl4, hl5, except_error_bind]
    rfl
  dsimp only
  split at h5
  swap; · cases h5
  rename_i w5 hl5
  obtain ⟨v5, hv5, hval5, hp5⟩ := h5
  cases hv5
  by_cases hne4 : (val4 != s1) = true
  · rw [ite_eq_left hne4]
    simp only [WP.spec_ok]
    rw [bne_val, hval4] at hne4
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_ok_bind, hhs, ne_eq, not_true_eq_false, ↓reduceIte,
      readWord, hl3, formatOf, hne, hl4, hl5, Prod.mk.injEq, hne4, false_and, not_false_eq_true]
    rfl
  rw [ite_eq_right hne4]
  rw [bne_val, hval4, not_not] at hne4
  by_cases hne5 : (val5 != s2) = true
  · rw [ite_eq_left hne5]
    simp only [WP.spec_ok]
    rw [bne_val, hval5] at hne5
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_ok_bind, hhs, ne_eq, not_true_eq_false, ↓reduceIte,
      readWord, hl3, formatOf, hne, hl4, hl5, Prod.mk.injEq, hne4, true_and, hne5,
      not_false_eq_true]
    rfl
  rw [ite_eq_right hne5]
  rw [bne_val, hval5, not_not] at hne5
  have hload2 : loadDirectoryRawAfterVer (formatOf (s1, s2) fp) (bytesOf all) 16 =
      loadDirectoryRawTail (formatOf (s1, s2) fp) (bytesOf all) 64 := by
    rw [loadDirectory_part1b]
    simp only [readBytes, hb2, except_ok_bind, hhs, ne_eq, not_true_eq_false, ↓reduceIte,
      readWord, hl3, formatOf, hne, hl4, hl5, Prod.mk.injEq, hne4, hne5, and_self]
  rw [hload2]
  exact read_directory_tail_spec all s1 s2 fp w64 p5 (by rw [hp5]) val val2 val4 val5

theorem read_directory_spec (all : Slice U8) (source : U64 × U64) (fp : U64)
    (w64 : System.Platform.numBits = 64) :
    Kernel.flat.read_directory all source fp ⦃ r =>
      Agrees r (loadDirectory (formatOf source fp) (bytesOf all)) ⦄ := by
  obtain ⟨s1, s2⟩ := source
  unfold Kernel.flat.read_directory
  simp only [lift, Std.bind_ok]
  obtain ⟨r0, p0, h0eq, h0⟩ := take_eq all 0#usize 8#usize
  have h0v : (0#usize : Usize).val = 0 := rfl
  have h8v : (8#usize : Usize).val = 8 := rfl
  rw [h0v, h8v] at h0
  rw [h0eq]
  simp only [Std.bind_ok, uncurry_apply_pair]
  rcases r0 with val | e
  · dsimp only
    split at h0
    swap; · cases h0
    rename_i hle0
    obtain ⟨s0, hs0, hsv0, hp0⟩ := h0
    cases hs0
    have hb0 := bytesAt_ok all hle0 hsv0
    refine WP.spec_bind (ne_array_spec val Kernel.flat.MAGIC) fun b hb => ?_
    by_cases hbt : b = true
    · rw [ite_eq_left hbt]
      simp only [WP.spec_ok]
      have hne : u8s val.val ≠ magic := by
        rw [← magic_eq, Ne, u8s_inj]; simpa [hbt] using hb.symm
      rw [loadDirectory_part1a]
      simp only [readBytes, hb0, except_ok_bind, hne, ne_eq, not_false_eq_true, ↓reduceIte]
      rfl
    rw [ite_eq_right hbt]
    have hmg : u8s val.val = magic := by
      rw [← magic_eq, u8s_inj]; simpa [hbt] using hb.symm
    obtain ⟨r1, p1, h1eq, h1⟩ := word_eq all p0
    rw [h1eq]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [hp0] at h1
    rcases r1 with val1 | e
    swap
    · dsimp only
      split at h1
      · obtain ⟨_, hc, -⟩ := h1; cases hc
      rename_i hl1
      cases h1
      simp only [WP.spec_ok]
      rw [loadDirectory_part1a]
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte,
        readWord, hl1, except_error_bind]
      rfl
    dsimp only
    split at h1
    swap; · cases h1
    rename_i w1 hl1
    obtain ⟨v1, hv1, hval1, hp1⟩ := h1
    cases hv1
    by_cases hne : (val1 != Kernel.flat.VERSION) = true
    · rw [ite_eq_left hne]
      simp only [WP.spec_ok]
      rw [bne_val, version_val, hval1] at hne
      rw [loadDirectory_part1a]
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte,
        readWord, hl1, hne, not_false_eq_true]
      rfl
    rw [ite_eq_right hne]
    rw [bne_val, version_val, hval1, not_not] at hne
    have hload1 : loadDirectory (formatOf (s1, s2) fp) (bytesOf all) =
        loadDirectoryRawAfterVer (formatOf (s1, s2) fp) (bytesOf all) 16 := by
      rw [loadDirectory_part1a]
      simp only [readBytes, hb0, except_ok_bind, hmg, ne_eq, not_true_eq_false, ↓reduceIte,
        readWord, hl1, hne]
    rw [hload1]
    exact read_directory_mid_spec all s1 s2 fp w64 p1 (by rw [hp1]) val
  · dsimp only
    split at h0
    · obtain ⟨s, hs, -⟩ := h0; cases hs
    rename_i h0'
    cases h0
    simp only [WP.spec_ok]
    have hb : bytesAt (bytesOf all) 0 8 = none := by
      rw [bytesAt_bytesOf, ite_eq_right h0']
    rw [loadDirectory_part1a]
    simp only [readBytes, hb, except_error_bind]
    rfl

/-- An iterator's successive `next` calls returning `xs`, then nothing. -/
inductive Runs {I T : Type _} (inst : core.iter.traits.iterator.Iterator I T) : I → List T → Prop where
  | done {i j} (next : inst.next i = .ok (none, j)) : Runs inst i []
  | more {i j x xs} (next : inst.next i = .ok (some x, j)) (rest : Runs inst j xs) :
    Runs inst i (x :: xs)

/-- Collecting an iterator gives what its `next` calls return, in order. -/
theorem iterToList_of_runs {I T : Type _} {inst : core.iter.traits.iterator.Iterator I T}
    {i xs} (h : Runs inst i xs) (acc : List T) :
    alloc.vec.FromIteratorVec.iterToList inst i acc = .ok (acc.reverse ++ xs) := by
  induction h generalizing acc with
  | done next =>
    rw [alloc.vec.FromIteratorVec.iterToList, next]
    simp
  | @more i j x xs next rest ih =>
    rw [alloc.vec.FromIteratorVec.iterToList, next]
    simp [ih]

/-- The end-of-input rejection becomes the error `read_exact` gives on an empty input. -/
theorem into_io_eof : Kernel.flat.Rejection.into_io .Eof = ok alloc.io.read.readExactEof := by
  unfold Kernel.flat.Rejection.into_io
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index, Std.bind_ok, lift, Array.to_slice_mut, Array.make,
    Std.Array.empty, Std.Array.to_slice, Shared0SliceU8.Insts.AllocIoReadRead.read_exact,
    core.result.Result.unwrap_err, core.slice.index.Slice.index]
  simp

/-- The sections `from_mapped` collects run through the backing's range between each pair of
bounds. -/
theorem runs_sections (mapped : _root_.flat.mapped.Mapped) :
    ∀ (xs ys : List Usize), xs.length = ys.length →
      Runs (Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (Kernel.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
              (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 20#usize)
              (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Usize 20#usize))
            Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize)
          Kernel.flat.Image.from_mapped.closure_1.Insts.CoreOpsFunctionFnMutTupleRangeUsizeData)
        ⟨⟨⟨⟨xs⟩, ⟨ys⟩⟩, ()⟩, mapped⟩
        (List.zipWith (fun s e => Kernel.flat.Data.Loaded mapped ⟨s, e⟩) xs ys)
  | [], [], _ => .done (by
      simp [Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
        Kernel.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair,
        Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, StdModel.mapIterator,
        StdModel.mapNext, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
        StdModel.arrayNext,
        Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize.call_mut,
        Kernel.flat.Image.from_mapped.closure_1.Insts.CoreOpsFunctionFnMutTupleRangeUsizeData.call_mut,
        _root_.flat.mapped.Mapped.Insts.CoreCloneClone.clone]
      rfl)
  | x :: xs, y :: ys, h => .more (by
      simp [Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
        Kernel.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair,
        Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator,
        core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next, StdModel.mapIterator,
        StdModel.mapNext, core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next, StdModel.arrayIterator,
        StdModel.arrayNext,
        Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize.call_mut,
        Kernel.flat.Image.from_mapped.closure_1.Insts.CoreOpsFunctionFnMutTupleRangeUsizeData.call_mut,
        _root_.flat.mapped.Mapped.Insts.CoreCloneClone.clone]) (runs_sections mapped xs ys (by simpa using h))
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- A loaded image is a directory's: its declaration count, and each section the backing's byte
range the directory gives it. -/
def ImageOf (mapped : _root_.flat.mapped.Mapped) :
    core.result.Result (alloc.sync.Arc Kernel.flat.Image) core.io.error.Error →
      Except LoadError Directory → Prop
  | .Ok img, .ok d => img.count.val = d.count ∧ img.sections.val.length = sectionCount ∧
      ∀ i < sectionCount, ∃ range : core.ops.range.Range Usize,
        img.sections.val[i]? = some (Kernel.flat.Data.Loaded mapped range) ∧
          range.start.val = d.offsets[i]! ∧ range.end.val = d.offsets[i]! + d.counts[i]! * widths[i]!
  | .Err _, .error _ => True
  | _, _ => False

/-- Accepting continuation of `Image::from_mapped` once the alignment check succeeds on `all`. -/
noncomputable def from_mapped_tail (mapped : _root_.flat.mapped.Mapped) (source : U64 × U64) (all : Slice U8) :
    Result (core.result.Result (alloc.sync.Arc Kernel.flat.Image) core.io.error.Error) := do
  let i ← _root_.flat.fingerprint
  let r ← Kernel.flat.read_directory all source i
  let r1 ←
    core.result.Result.map_err
      Kernel.flat.Rejection.into_io.Insts.CoreOpsFunctionFnOnceTupleRejectionError r ()
  match r1 with
  | core.result.Result.Ok val =>
    let ii ←
      Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter val.starts
    let z ←
      core.iter.traits.iterator.Iterator.zip.trait_default
        (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 20#usize)
        (Kernel.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter Std.Usize 20#usize)
        ii val.ends
    let ranges ←
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.map
        (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 20#usize)
        (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 20#usize)
        Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize
        z ()
    let m ←
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.map'
        (Kernel.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 20#usize)
        (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 20#usize))
        Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize
        Kernel.flat.Image.from_mapped.closure_1.Insts.CoreOpsFunctionFnMutTupleRangeUsizeData
        ranges mapped
    let sections ←
      core.iter.traits.iterator.Iterator.collect.default
        (Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (Kernel.core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (Kernel.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 20#usize)
        (Kernel.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator Std.Usize 20#usize))
        Kernel.flat.Image.from_mapped.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeUsizeRangeUsize)
        Kernel.flat.Image.from_mapped.closure_1.Insts.CoreOpsFunctionFnMutTupleRangeUsizeData)
        (core.iter.traits.collect.FromIteratorVec Kernel.flat.Data) m
    let a ← lift (alloc.sync.Arc.new ({ count := val.count, sections } : Kernel.flat.Image))
    ok (core.result.Result.Ok a)
  | core.result.Result.Err e => ok (core.result.Result.Err e)

private theorem rejection_into_io_ok (e : Kernel.flat.Rejection) :
    ∃ err, Kernel.flat.Rejection.into_io e = ok err := by
  cases e
  case Eof => exact ⟨_, into_io_eof⟩
  all_goals
    unfold Kernel.flat.Rejection.into_io _root_.flat.bad
    exact ⟨_, rfl⟩

/-- The accepting continuation of `Image::from_mapped` after the alignment check succeeds produces
`ImageOf` for the directory loaded on `all` at `formatOf source fp`. -/
theorem from_mapped_tail_spec (mapped : _root_.flat.mapped.Mapped) (source : U64 × U64)
    (all : Slice U8) {fp : U64}
    (hfp : _root_.flat.fingerprint = ok fp) (w64 : System.Platform.numBits = 64) :
    from_mapped_tail mapped source all ⦃ r =>
      ImageOf mapped r (loadDirectory (formatOf source fp) (bytesOf all)) ⦄ := by
  unfold from_mapped_tail
  simp only [hfp, Std.bind_ok]
  step with read_directory_spec all source _ w64 as ⟨r, hr⟩
  rcases hl : loadDirectory (formatOf source fp) (bytesOf all) with e' | d <;>
    rw [hl] at hr <;> rcases r with l | e <;> simp only [Agrees] at hr
  · -- a rejection
    simp only [core.result.Result.map_err_err,
      Kernel.flat.Rejection.into_io.Insts.CoreOpsFunctionFnOnceTupleRejectionError,
      Kernel.flat.Rejection.into_io.Insts.CoreOpsFunctionFnOnceTupleRejectionError.call_once]
    obtain ⟨_, hio⟩ := rejection_into_io_ok e
    rw [hio]
    simp only [bind_tc_ok, Std.bind_ok, WP.spec_ok, ImageOf]
  · -- an acceptance
    obtain ⟨hcount, hcl, hol, hrange⟩ := hr
    have hs : l.starts.val.length = l.ends.val.length := by
      rw [l.starts.property, l.ends.property]
    simp only [core.result.Result.map_err_ok, Std.bind_ok,
      Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
      core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.map,
      core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.map',
      core.iter.traits.iterator.Iterator.collect.default,
      alloc.vec.FromIteratorVec.from_iter,
      core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      iterToList_of_runs (runs_sections mapped _ _ hs), List.reverse_nil, List.nil_append, lift]
    have h20s : l.starts.val.length = 20 := l.starts.property
    have h20e : l.ends.val.length = 20 := l.ends.property
    have hlen : (List.zipWith (fun s e => Kernel.flat.Data.Loaded mapped ⟨s, e⟩) l.starts.val
        l.ends.val).length = 20 := by simp [h20s, h20e]
    have hmax : (List.zipWith (fun s e => Kernel.flat.Data.Loaded mapped ⟨s, e⟩) l.starts.val
        l.ends.val).length ≤ Usize.max := by rw [hlen]; scalar_tac
    rw [dite_eq_left hmax]
    simp only [Std.bind_ok, WP.spec_ok, ImageOf, alloc.sync.Arc.new]
    refine ⟨hcount, ?_, fun i hi => ?_⟩
    · simp only [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, hlen]; rfl
    have hi20 : i < 20 := by simpa [sectionCount] using hi
    obtain ⟨hst, hen⟩ := hrange i hi
    refine ⟨⟨l.starts.val[i]!, l.ends.val[i]!⟩, ?_, hst, hen⟩
    simp [alloc.vec.Vec.val, alloc.vec.Vec.from, Slice.from_val, List.getElem?_zipWith, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < l.starts.val.length),
      List.getElem?_eq_getElem (by omega : i < l.ends.val.length)]

/-! ### The section accessors -/

/-- Each section of a laid directory ends within the file. -/
theorem laid_bound {size : Nat} :
    ∀ {i e : Nat} {ns offs : List Nat} {last : Nat}, Laid size i e ns offs last →
      ∀ j < ns.length, offs[j]! + ns[j]! * widths.getD (i + j) 0 ≤ size
  | _, _, [], [], _, _, j, hj => absurd hj (by simp)
  | i, e, n :: ns, o :: offs, last, ⟨_, _, hle, hrest⟩, j, hj => by
    cases j with
    | zero =>
      simp only [List.getElem!_cons_zero, Nat.add_zero]
      simp only [alignUp8, alignDown8] at hle
      omega
    | succ j =>
      have := laid_bound hrest j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
  | _, _, [], _ :: _, _, h, _, _ | _, _, _ :: _, [], _, h, _, _ => h.elim

/-- The sections of an accepted directory lie within the file. -/
theorem rangeOf_le {f : ImageFormat} {b : ByteArray} {d : Directory} (h : loadDirectory f b = .ok d)
    {id : Nat} (h1 : 1 ≤ id) (h17 : id ≤ sectionCount) : (d.rangeOf id).2 ≤ b.size := by
  obtain ⟨hlen, hlaid, -⟩ := loadDirectory_ok h
  have := laid_bound hlaid (id - 1) (by rw [hlen]; simp only [sectionCount] at h17 ⊢; omega)
  simp only [Directory.rangeOf, Directory.countOf, List.getD_eq_getElem?_getD, Nat.zero_add] at this ⊢
  simpa [List.getElem!_eq_getElem?_getD] using this

/-- The bytes of a section loaded from a mapped backing whose `Mapped::read` returns `all`: the
backing's range. -/
theorem data_bytes_loaded (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hread : _root_.flat.mapped.Mapped.read mapped = ok all) (r : core.ops.range.Range Usize)
    (h1 : r.start.val ≤ r.end.val) (h2 : r.end.val ≤ all.val.length) :
    Kernel.flat.Data.bytes (.Loaded mapped r) ⦃ s => s.val = all.val.slice r.start.val r.end.val ⦄ := by
  unfold Kernel.flat.Data.bytes
  simp only [Kernel.flat.mapped_bytes, hread, Std.bind_ok,
    core.ops.range.Range.Insts.CoreCloneClone.clone, core.clone.impls.CloneUsize.clone,
    core.slice.index.Slice.index]
  apply WP.spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ ?_ ?_)
  · intro s hs; exact hs.1
  · simpa [UScalar.le_equiv] using h1
  · exact h2

theorem wrapping_sub_one_val (id : Usize) (h1 : 1 ≤ id.val) :
    (id.wrapping_sub 1#usize).val = id.val - 1 := by
  have h1' : (1#usize : Usize).val = 1 := by scalar_tac
  have := usize_size_ge
  rw [Usize.wrapping_sub_val_eq, h1']
  rw [show id.val + (UScalar.size .Usize - 1) = UScalar.size .Usize + (id.val - 1) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by have := id.hBounds; rw [UScalar.size_def]; omega)]

/-- `Image::section_bytes` of an image `from_mapped` returned: the file's bytes in the section's
range. -/
theorem section_bytes_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hread : _root_.flat.mapped.Mapped.read mapped = ok all) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) :
    Kernel.flat.Image.section_bytes img id ⦃ s =>
      s.val = all.val.slice (d.rangeOf id.val).1 (d.rangeOf id.val).2 ⦄ := by
  obtain ⟨-, -, hsec⟩ := himg
  obtain ⟨range, hget, hst, hen⟩ := hsec (id.val - 1) (by omega)
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  have hsub := wrapping_sub_one_val id h1
  have hr : (d.rangeOf id.val).1 = range.start.val ∧ (d.rangeOf id.val).2 = range.end.val := by
    simp only [Directory.rangeOf, Directory.countOf, List.getD_eq_getElem?_getD]
    simp only [hst, hen, List.getElem!_eq_getElem?_getD]
    exact ⟨rfl, rfl⟩
  rw [hr.2] at hle
  rw [hr.1, hr.2]
  unfold Kernel.flat.Image.section_bytes
  simp only [lift, Std.bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hsub]
  have hget' : img.sections[id.val - 1]? = some (Kernel.flat.Data.Loaded mapped range) := hget
  simp only [hget', Std.bind_ok]
  exact data_bytes_loaded mapped all hread range (by rw [hen, hst]; omega) hle

/-- The little-endian number of a list of bytes. -/
def leValue : List (BitVec 8) → Nat
  | [] => 0
  | b :: l => b.toNat + 256 * leValue l

theorem pow_bytes_succ (n : Nat) : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  rw [Nat.mul_succ, Nat.pow_add]

theorem leValue_lt : ∀ l : List (BitVec 8), leValue l < 2 ^ (8 * l.length)
  | [] => by simp [leValue]
  | b :: l => by
    have ih := leValue_lt l
    have hb : b.toNat < 256 := b.isLt
    rw [List.length_cons, pow_bytes_succ]
    unfold leValue
    omega

theorem fromLEBytes_toNat : ∀ l : List (BitVec 8), (BitVec.fromLEBytes l).toNat = leValue l
  | [] => by simp [BitVec.fromLEBytes, leValue]
  | b :: l => by
    have ih := fromLEBytes_toNat l
    have hl := leValue_lt l
    have hb : b.toNat < 256 := b.isLt
    have e := pow_bytes_succ l.length
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, ih, List.length_cons, e]
    have h1 : b.toNat < 2 ^ (8 * l.length) * 256 := by omega
    have h2 : leValue l < 2 ^ (8 * l.length) * 256 := by omega
    have h3 : leValue l <<< 8 < 2 ^ (8 * l.length) * 256 := by rw [Nat.shiftLeft_eq]; omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, or_shl_add _ _ _ (by omega)]
    change _ = b.toNat + 256 * leValue l
    omega

theorem mapM_some_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp), mapM_some_map f g l (fun y hy => h y (by simp [hy]))]
    rfl

/-- `u32::from_le_bytes`: the little-endian number of the four bytes. -/
theorem from_le_bytes_u32_val (a : Std.Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = leValue (a.val.map U8.bv) := by
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_toNat]

/-- The `u32` words of a byte list whose length is a multiple of four. -/
theorem decode_u32 (bs : List U8) (h : bs.length % 4 = 0) (hmax : bs.length / 4 ≤ Usize.max) :
    ∃ ws : Slice U32, KernelModel.FlatCast.decode core.num.U32.from_le_bytes bs = some ws ∧
      ws.val.length = bs.length / 4 ∧
      ∀ j < bs.length / 4, (ws.val[j]!).val = leValue (((bs.drop (j * 4)).take 4).map U8.bv) := by
  have h4 : (4#usize : Usize).val = 4 := by scalar_tac
  unfold KernelModel.FlatCast.decode
  simp only [h4, h, ne_eq, not_true_eq_false, or_false, OfNat.ofNat_ne_zero, ↓reduceIte]
  let g : Nat → U32 := fun i =>
    if hl : (List.take 4 (List.drop (i * 4) bs)).length = 4 then
      core.num.U32.from_le_bytes (Std.Array.from (List.take 4 (List.drop (i * 4) bs)) (by rw [hl]; rfl))
    else 0#u32
  have hlen : ∀ i ∈ List.range (bs.length / 4), (List.take 4 (List.drop (i * 4) bs)).length = 4 := by
    intro i hi
    simp only [List.mem_range] at hi
    simp only [List.length_take, List.length_drop]
    omega
  rw [mapM_some_map _ g _ (fun i hi => by simp only [g, hlen i hi, _root_.dite_true])]
  have hb : (List.map g (List.range (bs.length / 4))).length ≤ Usize.max := by simpa using hmax
  refine ⟨Slice.from _ hb, ?_, by simp, fun j hj => ?_⟩
  · simp [KernelModel.FlatCast.bounded]; exact hmax
  · have hl := hlen j (List.mem_range.mpr hj)
    simp only [Slice.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, g, hl, _root_.dite_true, from_le_bytes_u32_val, Std.Array.from_val]

theorem leValue_four (l : List U8) (h : l.length = 4) :
    leValue (l.map U8.bv) = (l[0]'(by omega)).val + 256 * ((l[1]'(by omega)).val + 256 *
      ((l[2]'(by omega)).val + 256 * (l[3]'(by omega)).val)) := by
  match l, h with
  | [a, b, c, e], _ =>
    simp only [List.map, leValue, Nat.mul_zero, Nat.add_zero]
    rfl

theorem u32s_eq (img : alloc.sync.Arc Kernel.flat.Image) (id : Usize) :
    Kernel.flat.Image.u32s img id = Std.bind (Kernel.flat.Image.section_bytes img id) (fun s =>
      bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U8.Insts.BytemuckPodPod)
        (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U32.Insts.BytemuckPodPod) s) := by
  unfold Kernel.flat.Image.u32s Kernel.flat.Image.section_bytes
  rw [Std.bind_assoc]; congr 1; funext i; rw [Std.bind_assoc]

/-- The `u32` words of a section's bytes: the reading's `u32At`. -/
theorem cast_u32_spec (all : Slice U8) (d : Directory) (id : Nat) (hle : d.hi id ≤ all.val.length)
    (hw : (d.hi id - d.lo id) % 4 = 0) (s : Slice U8) (hs : s.val = all.val.slice (d.lo id) (d.hi id)) :
    bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U8.Insts.BytemuckPodPod)
        (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U32.Insts.BytemuckPodPod) s ⦃ ws =>
      ws.val.length = (d.hi id - d.lo id) / 4 ∧
        ∀ j < ws.val.length, u32At (bytesOf all) d id j = some (ws.val[j]!).val ⦄ := by
  have hlohi : d.lo id ≤ d.hi id := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hslen : s.val.length = d.hi id - d.lo id := by
    rw [hs]; simp [List.slice]; omega
  have hmax : s.val.length / 4 ≤ Usize.max := by
    have := Slice.length_ineq s; omega
  obtain ⟨ws, hdec, hwl, hwv⟩ := decode_u32 s.val (by rw [hslen]; exact hw) hmax
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU32, hdec, WP.spec_ok]
  refine ⟨by rw [hwl, hslen], fun j hj => ?_⟩
  rw [hwl, hslen] at hj
  have hin : d.lo id + 4 * (j + 1) ≤ d.hi id := by omega
  have hall : d.lo id + 4 * j + 4 ≤ all.val.length := by omega
  simp only [u32At, wordAt, ite_eq_left hin, leNat4_bytesOf, dite_eq_left hall]
  have h4 : (List.take 4 (List.drop (j * 4) s.val)).length = 4 := by simp; omega
  rw [hwv j (by rw [hslen]; exact hj), leValue_four _ h4]
  simp only [hs, List.slice, List.getElem_take, List.getElem_drop]
  simp only [Nat.mul_comm j 4, ← Nat.add_assoc, Nat.add_zero]

/-- `Image::u32s` of an image `from_mapped` returned: the section's little-endian words, each the
reading's `u32At`. -/
theorem u32s_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hread : _root_.flat.mapped.Mapped.read mapped = ok all) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) (hw : (d.hi id.val - d.lo id.val) % 4 = 0) :
    Kernel.flat.Image.u32s img id ⦃ ws => ws.val.length = (d.hi id.val - d.lo id.val) / 4 ∧
      ∀ j < ws.val.length, u32At (bytesOf all) d id.val j = some (ws.val[j]!).val ⦄ := by
  rw [u32s_eq]
  apply WP.spec_bind (section_bytes_spec mapped all hread hd himg id h1 h17)
  intro s hs
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  exact cast_u32_spec all d id.val hle hw s hs

/-- `u64::from_le_bytes`: the little-endian number of the eight bytes. -/
theorem from_le_bytes_u64_val (a : Std.Array U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leValue (a.val.map U8.bv) := by
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_toNat]

/-- The `u64` words of a byte list whose length is a multiple of eight. -/
theorem decode_u64 (bs : List U8) (h : bs.length % 8 = 0) (hmax : bs.length / 8 ≤ Usize.max) :
    ∃ ws : Slice U64, KernelModel.FlatCast.decode core.num.U64.from_le_bytes bs = some ws ∧
      ws.val.length = bs.length / 8 ∧
      ∀ j < bs.length / 8, (ws.val[j]!).val = leValue (((bs.drop (j * 8)).take 8).map U8.bv) := by
  have h4 : (8#usize : Usize).val = 8 := by scalar_tac
  unfold KernelModel.FlatCast.decode
  simp only [h4, h, ne_eq, not_true_eq_false, or_false, OfNat.ofNat_ne_zero, ↓reduceIte]
  let g : Nat → U64 := fun i =>
    if hl : (List.take 8 (List.drop (i * 8) bs)).length = 8 then
      core.num.U64.from_le_bytes (Std.Array.from (List.take 8 (List.drop (i * 8) bs)) (by rw [hl]; rfl))
    else 0#u64
  have hlen : ∀ i ∈ List.range (bs.length / 8), (List.take 8 (List.drop (i * 8) bs)).length = 8 := by
    intro i hi
    simp only [List.mem_range] at hi
    simp only [List.length_take, List.length_drop]
    omega
  rw [mapM_some_map _ g _ (fun i hi => by simp only [g, hlen i hi, _root_.dite_true])]
  have hb : (List.map g (List.range (bs.length / 8))).length ≤ Usize.max := by simpa using hmax
  refine ⟨Slice.from _ hb, ?_, by simp, fun j hj => ?_⟩
  · simp [KernelModel.FlatCast.bounded]; exact hmax
  · have hl := hlen j (List.mem_range.mpr hj)
    simp only [Slice.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, g, hl, _root_.dite_true, from_le_bytes_u64_val, Std.Array.from_val]

theorem leValue_eight (l : List U8) (h : l.length = 8) :
    leValue (l.map U8.bv) = (l[0]'(by omega)).val + 256 * ((l[1]'(by omega)).val + 256 *
      ((l[2]'(by omega)).val + 256 * ((l[3]'(by omega)).val + 256 * ((l[4]'(by omega)).val + 256 *
      ((l[5]'(by omega)).val + 256 * ((l[6]'(by omega)).val + 256 * (l[7]'(by omega)).val)))))) := by
  match l, h with
  | [a, b, c, e, g, k, m, o], _ =>
    simp only [List.map, leValue, Nat.mul_zero, Nat.add_zero]
    rfl

theorem u64s_eq (img : alloc.sync.Arc Kernel.flat.Image) (id : Usize) :
    Kernel.flat.Image.u64s img id = Std.bind (Kernel.flat.Image.section_bytes img id) (fun s =>
      bytemuck.cast_slice (Kernel.bytemuck.no_uninit.NoUninit.Blanket Kernel.U8.Insts.BytemuckPodPod)
        (Kernel.bytemuck.anybitpattern.AnyBitPattern.Blanket Kernel.U64.Insts.BytemuckPodPod) s) := by
  unfold Kernel.flat.Image.u64s Kernel.flat.Image.section_bytes
  rw [Std.bind_assoc]; congr 1; funext i; rw [Std.bind_assoc]

/-- `Image::u64s` of an image `from_mapped` returned: the section's little-endian words, each the
reading's `u64At`. -/
theorem u64s_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hread : _root_.flat.mapped.Mapped.read mapped = ok all) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) (hw : (d.hi id.val - d.lo id.val) % 8 = 0) :
    Kernel.flat.Image.u64s img id ⦃ ws => ws.val.length = (d.hi id.val - d.lo id.val) / 8 ∧
      ∀ j < ws.val.length, u64At (bytesOf all) d id.val j = some (ws.val[j]!).val ⦄ := by
  rw [u64s_eq]
  apply WP.spec_bind (section_bytes_spec mapped all hread hd himg id h1 h17)
  intro s hs
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  change d.hi id.val ≤ _ at hle
  have hlohi : d.lo id.val ≤ d.hi id.val := by simp [Directory.lo, Directory.hi, Directory.rangeOf]
  have hslen : s.val.length = d.hi id.val - d.lo id.val := by
    change s.val = all.val.slice (d.lo id.val) (d.hi id.val) at hs
    rw [hs]; simp [List.slice]; omega
  have hmax : s.val.length / 8 ≤ Usize.max := by
    have := Slice.length_ineq s; omega
  obtain ⟨ws, hdec, hwl, hwv⟩ := decode_u64 s.val (by rw [hslen]; exact hw) hmax
  simp only [bytemuck.cast_slice, KernelModel.FlatCast.bytesToU64, hdec, WP.spec_ok]
  refine ⟨by rw [hwl, hslen], fun j hj => ?_⟩
  rw [hwl, hslen] at hj
  have hin : d.lo id.val + 8 * (j + 1) ≤ d.hi id.val := by omega
  have hall : d.lo id.val + 8 * j + 8 ≤ all.val.length := by omega
  simp only [u64At, wordAt, ite_eq_left hin, leNat_bytesOf, dite_eq_left hall]
  have h4 : (List.take 8 (List.drop (j * 8) s.val)).length = 8 := by simp; omega
  rw [hwv j (by rw [hslen]; exact hj), leValue_eight _ h4]
  change s.val = all.val.slice (d.lo id.val) (d.hi id.val) at hs
  simp only [hs, List.slice, List.getElem_take, List.getElem_drop]
  simp only [Nat.mul_comm j 8, ← Nat.add_assoc, Nat.add_zero]

theorem records_eq (img : alloc.sync.Arc Kernel.flat.Image) (id : Usize) :
    Kernel.flat.Image.records img id = Std.bind (Kernel.flat.Image.section_bytes img id) (fun s => do
      let i2 ← lift (Std.Usize.wrapping_sub id 1#usize)
      let i3 ← Std.Array.index_usize Kernel.flat.WIDTHS i2
      let i4 ← lift (UScalar.cast .Usize i3)
      Slice.len s / i4) := by
  unfold Kernel.flat.Image.records Kernel.flat.Image.section_bytes
  rw [Std.bind_assoc]; congr 1; funext i; rw [Std.bind_assoc]

/-- `Image::records` of an image `from_mapped` returned: the section's record count. -/
theorem records_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hread : _root_.flat.mapped.Mapped.read mapped = ok all) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) :
    Kernel.flat.Image.records img id ⦃ n => n.val = d.countOf id.val ⦄ := by
  rw [records_eq]
  apply WP.spec_bind (section_bytes_spec mapped all hread hd himg id h1 h17)
  intro s hs
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  change d.hi id.val ≤ _ at hle
  change s.val = all.val.slice (d.lo id.val) (d.hi id.val) at hs
  have hsub := wrapping_sub_one_val id h1
  have hid : (id.wrapping_sub 1#usize).val < 20 := by rw [hsub]; simp only [sectionCount] at h17; omega
  have hw := widths_val (id.val - 1) (by simp only [sectionCount] at h17; omega)
  have hwpos : 0 < widths.getD (id.val - 1) 0 := by
    have : id.val - 1 < 20 := by simp only [sectionCount] at h17; omega
    revert this; generalize id.val - 1 = k; revert k; decide
  simp only [lift, Std.bind_ok, arr_index Kernel.flat.WIDTHS _ hid, hsub]
  have hcast : (UScalar.cast .Usize (Kernel.flat.WIDTHS.val[id.val - 1]!)).val =
      widths.getD (id.val - 1) 0 := by
    rw [UScalar.cast_val_eq, hw]
    apply Nat.mod_eq_of_lt
    have : widths.getD (id.val - 1) 0 ≤ 32 := by
      have : id.val - 1 < 20 := by simp only [sectionCount] at h17; omega
      revert this; generalize id.val - 1 = k; revert k; decide
    have := usize_size_ge; rw [UScalar.size_def] at this; omega
  apply WP.spec_mono (Usize.div_spec (Slice.len s) (by rw [hcast]; omega))
  intro q hq
  rw [hq, Slice.len_val, hcast]
  have hslen : s.val.length = d.countOf id.val * widths.getD (id.val - 1) 0 := by
    rw [hs]
    simp only [Directory.lo, Directory.hi, Directory.rangeOf, List.getD_eq_getElem?_getD] at hle ⊢
    simp [List.slice]; omega
  change s.val.length / _ = _
  rw [hslen, Nat.mul_div_cancel _ hwpos]

/-- The declaration index of an image `from_mapped` returned: its word view is the reading's
`DECL_INDEX` words. -/
theorem denseIndex_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hread : _root_.flat.mapped.Mapped.read mapped = ok all) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) :
    Kernel.storage.packed.DenseIndex.new img Kernel.flat.DECL_INDEX ⦃ di =>
      Kernel.storage.packed.DenseIndex.as_slice di ⦃ ws =>
        ws.val.length = (d.hi DECL_INDEX - d.lo DECL_INDEX) / 4 ∧
          ∀ j < ws.val.length, u32At (bytesOf all) d DECL_INDEX j = some (ws.val[j]!).val ⦄ ⦄ := by
  have hid : (Kernel.flat.DECL_INDEX : Usize).val = DECL_INDEX := by
    unfold Kernel.flat.DECL_INDEX; rfl
  obtain ⟨-, -, hsec⟩ := himg
  obtain ⟨range, hget, hst, hen⟩ := hsec (DECL_INDEX - 1) (by decide)
  have hle := rangeOf_le hd (id := DECL_INDEX) (by decide) (by decide)
  rw [bytesOf_size] at hle
  have hsub := wrapping_sub_one_val Kernel.flat.DECL_INDEX (by rw [hid]; decide)
  rw [hid] at hsub
  unfold Kernel.storage.packed.DenseIndex.new Kernel.flat.Image.section
  simp only [lift, Std.bind_ok, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, hsub]
  have hget' : img.sections[DECL_INDEX - 1]? = some (Kernel.flat.Data.Loaded mapped range) := hget
  simp only [hget', Std.bind_ok, Kernel.flat.Data.Insts.CoreCloneClone.clone,
    _root_.flat.mapped.Mapped.Insts.CoreCloneClone.clone, core.ops.range.Range.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneUsize.clone, WP.spec_ok]
  unfold Kernel.storage.packed.DenseIndex.as_slice
  have hr : (d.rangeOf DECL_INDEX).1 = range.start.val ∧ (d.rangeOf DECL_INDEX).2 = range.end.val := by
    simp only [Directory.rangeOf, Directory.countOf, List.getD_eq_getElem?_getD]
    simp only [hst, hen, List.getElem!_eq_getElem?_getD]
    exact ⟨rfl, rfl⟩
  apply WP.spec_bind (data_bytes_loaded mapped all hread range (by rw [hen, hst]; omega) (by rw [← hr.2]; exact hle))
  intro s hs
  apply cast_u32_spec all d DECL_INDEX hle ?_ s (by rw [hs, ← hr.1, ← hr.2])
  simp [Directory.hi, Directory.lo, Directory.rangeOf, widths, DECL_INDEX]

/-- `snapshot::decode::record` of an image `from_mapped` returned, in range: the reading's record. -/
theorem record_spec (mapped : _root_.flat.mapped.Mapped) (all : Slice U8)
    (hread : _root_.flat.mapped.Mapped.read mapped = ok all) {f : ImageFormat} {d : Directory}
    (hd : loadDirectory f (bytesOf all) = .ok d) {img : alloc.sync.Arc Kernel.flat.Image}
    (himg : ImageOf mapped (.Ok img) (.ok d)) (id : Usize) (h1 : 1 ≤ id.val)
    (h17 : id.val ≤ sectionCount) (hw : (d.hi id.val - d.lo id.val) % 4 = 0) (width i : Usize)
    (hin : i.val * width.val + width.val ≤ (d.hi id.val - d.lo id.val) / 4) :
    Kernel.snapshot.decode.record img id width i ⦃ s =>
      record (bytesOf all) d id.val width.val i.val = some (s.val.map (·.val)) ⦄ := by
  unfold Kernel.snapshot.decode.record
  have hle := rangeOf_le hd h1 h17
  rw [bytesOf_size] at hle
  change d.hi id.val ≤ _ at hle
  have hlen := Slice.length_ineq all
  have hmax : i.val * width.val + width.val ≤ Usize.max := by
    have : (d.hi id.val - d.lo id.val) / 4 ≤ all.val.length := by omega
    omega
  have hmul := Usize.checked_mul_bv_spec i width
  rcases hm : i.checked_mul width with _ | z
  · rw [hm] at hmul; omega
  rw [hm] at hmul
  obtain ⟨-, hz, -⟩ := hmul
  simp only [lift, Std.bind_ok, core.option.Option.expect, ofOption]
  apply WP.spec_bind (u32s_spec mapped all hread hd himg id h1 h17 hw)
  intro ws ⟨hwl, hwv⟩
  have hadd : (z.wrapping_add width).val = i.val * width.val + width.val := by
    have hm : UScalar.size .Usize = Usize.max + 1 := by
      simp only [UScalar.size_UScalarTyUsize, Usize.size, Usize.max]
      have hpos : 0 < 2 ^ Usize.numBits := by positivity
      omega
    rw [Usize.wrapping_add_val_eq, hz, Nat.mod_eq_of_lt (by omega)]
  simp only [core.slice.index.Slice.index]
  apply WP.spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ ?_ ?_)
  · rintro s1 ⟨hs1, -⟩
    have hs : s1.val = (List.range width.val).map (fun k => ws.val[i.val * width.val + k]!) := by
      apply List.ext_getElem?
      intro k
      rw [hs1, hadd, hz]
      by_cases hk : k < width.val
      · rw [slice_getElem? _ _ _ _ (by omega), List.getElem?_map, List.getElem?_range hk]
        simp [List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i.val * width.val + k < ws.val.length by omega)]
      · rw [List.getElem?_eq_none (by simp [List.slice]; omega),
          List.getElem?_eq_none (by simp; omega)]
    rw [hs, List.map_map]
    unfold record u32Slice
    rw [ite_eq_left hin]
    exact mapM_some_map _ _ _ (fun k hk => by rw [List.mem_range] at hk; exact hwv _ (by omega))
  · simp only [UScalar.le_equiv, hadd, hz]; omega
  · rw [hadd]; have : ws.length = ws.val.length := rfl; omega

/-! ### The input a loaded image gives -/

/-- `refresh_context` without forcing changes only the spelling context and its generation. -/
theorem refresh_context_shape {self r : Kernel.parse.Input}
    (h : Kernel.parse.views.Input.refresh_context self false = ok r) :
    ∃ c g, r = { self with context := c, generations := g } := by
  unfold Kernel.parse.views.Input.refresh_context at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  iterate 6 (obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h)
  split at h
  · cases Result.ok_injective h; exact ⟨_, _, rfl⟩
  · iterate 4 (obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h)
    cases Result.ok_injective h; exact ⟨_, _, rfl⟩

theorem refresh_context_env {self r : Kernel.parse.Input}
    (h : Kernel.parse.views.Input.refresh_context self false = ok r) : r.env = self.env := by
  obtain ⟨_, _, rfl⟩ := refresh_context_shape h
  rfl

/-- A returned `from_image` input's declaration map: the dense map over the `DECLS` base that
`base` builds and the `DECL_INDEX` index. -/
theorem from_image_decls {img : alloc.sync.Arc Kernel.flat.Image}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : Kernel.parse.Input}
    (h : Kernel.snapshot.thaw.from_image img threads = ok (.Ok input)) :
    ∃ n b di, Kernel.flat.Image.records img Kernel.flat.DECLS = ok n ∧
      Kernel.snapshot.thaw.base Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord img n = ok b ∧
      Kernel.storage.packed.DenseIndex.new img Kernel.flat.DECL_INDEX = ok di ∧
      Kernel.storage.Map.from_mapped_dense Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
        Kernel.U32.Insts.Leap_kernelStorageStableHash b di = ok input.env.decls := by
  unfold Kernel.snapshot.thaw.from_image at h
  iterate 50 (obtain ⟨_, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h)
  split at h
  swap
  · cases Result.ok_injective h
  obtain ⟨i19, e_i19, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a9, e_a9, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i20, e_i20, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i21, e_i21, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b8, e_b8, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨names, e_names, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a10, e_a10, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i22, e_i22, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i23, e_i23, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b9, e_b9, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨name_keys, e_name_keys, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a11, e_a11, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i24, e_i24, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i25, e_i25, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b10, e_b10, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i26, e_i26, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hs1, e_hs1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨name_map, e_name_map, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a12, e_a12, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i27, e_i27, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i28, e_i28, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b11, e_b11, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i29, e_i29, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨hs2, e_hs2, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨name_intern, e_name_intern, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨a13, e_a13, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i30, e_i30, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i31, e_i31, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨b12, e_b12, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i32, e_i32, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨di, e_di, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨decls, e_decls, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨input0, e_input0, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨e, e_e, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨i33, e_i33, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  obtain ⟨input1, e_input1, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  have ha13 : a13 = img := (Result.ok_injective e_a13).symm
  have hi30 : i30 = img := (Result.ok_injective e_i30).symm
  have hi32 : i32 = img := (Result.ok_injective e_i32).symm
  rw [hi30] at e_i31
  rw [ha13] at e_b12
  rw [hi32] at e_di
  refine ⟨i31, b12, di, e_i31, e_b12, e_di, ?_⟩
  have hin := Result.ok_injective h
  simp only [core.result.Result.Ok.injEq] at hin
  subst hin
  rw [refresh_context_env e_input1]
  unfold Kernel.env.Environment.from_loaded at e_e
  obtain ⟨_, -, e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  obtain ⟨a1, ea1, e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  obtain ⟨_, -, e_e⟩ := Leap.Refinement.Fixpoint.bind_eq_ok e_e
  have := Result.ok_injective e_e
  subst this
  have ha1 : a1 = decls := (Result.ok_injective ea1).symm
  subst ha1
  exact e_decls

/-- The page cache of a returned `from_image` input's declarations: the cache `Pages.new` built
over the `DECLS` records with the `(u32, Arc<Decl>)` page record, behind the `Base` of its map. -/
theorem from_image_decl_pages {img : alloc.sync.Arc Kernel.flat.Image}
    {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {input : Kernel.parse.Input}
    (h : Kernel.snapshot.thaw.from_image img threads = ok (.Ok input)) :
    ∃ n pages b di, Kernel.flat.Image.records img Kernel.flat.DECLS = ok n ∧
      Kernel.storage.page_cache.Pages.new Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
        img n = ok pages ∧
      Kernel.storage.Base.from_packed Kernel.PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord n pages = ok b ∧
      Kernel.storage.packed.DenseIndex.new img Kernel.flat.DECL_INDEX = ok di ∧
      Kernel.storage.Map.from_mapped_dense Kernel.U32.Insts.CoreHashHash core.cmp.EqU32
        Kernel.U32.Insts.Leap_kernelStorageStableHash b di = ok input.env.decls := by
  obtain ⟨n, b, di, hn, hb, hdi, hm⟩ := from_image_decls h
  unfold Kernel.snapshot.thaw.base at hb
  obtain ⟨pages, hp, hb⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hb
  exact ⟨n, pages, b, di, hn, hp, hb, hdi, hm⟩

end Leap.Image
