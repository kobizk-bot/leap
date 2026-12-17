import Layered.Check.InternName
import Layered.Check.QuoteInv

/-!
# Fresh Universe Names (`inductive.rs`: `fresh_universe`)

`fresh_universe` picks the first of `u`, `u_1`, `u_2`, … that is none of the parameters' names and
interns it. These texts are ASCII, start with `u`, have no dot and need no escaping, so the interned
name is a single component under the root whose display text is the text itself: it is none of the
parameters, the known constants keep their names, the name tables stay well formed and every earlier
lookup is kept.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### ASCII texts as bytes -/

private theorem byte_list_loop (bytes : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bytes i acc = acc.reverse ++ bytes.data.toList.drop i := by
  rw [ByteArray.toList.loop]
  split
  · next hi =>
    rw [byte_list_loop bytes (i + 1)]
    have hd : bytes.data.toList.drop i = bytes.get! i :: bytes.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (show i < bytes.data.toList.length by simpa using hi)]
      simp [ByteArray.get!, hi]
    simp [List.reverse_cons, List.append_assoc, hd]
  · next hi =>
    have he : bytes.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt hi)
    simp [he]
termination_by bytes.size - i

theorem byteArray_toList (bytes : ByteArray) : bytes.toList = bytes.data.toList := by
  simpa [ByteArray.toList] using byte_list_loop bytes 0 ([] : List _)

theorem utf8EncodeChar_ascii {c : Char} (h : c.toNat < 128) : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  simp [String.utf8EncodeChar, show c.toNat ≤ 127 by omega]

/-- The UTF-8 bytes of ASCII characters are their codes. -/
theorem utf8_ascii_map : ∀ l : List Char, (∀ c ∈ l, c.toNat < 128) →
    (l.flatMap String.utf8EncodeChar).map UInt8.toNat = l.map Char.toNat
  | [], _ => rfl
  | c :: cs, hl => by
    have hc : c.toNat < 128 := hl c List.mem_cons_self
    rw [List.flatMap_cons, utf8EncodeChar_ascii hc, List.map_append,
      utf8_ascii_map cs fun d hd => hl d (List.mem_cons_of_mem _ hd)]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    congr 1
    exact UInt8.toNat_ofNat_of_lt' (by have : UInt8.size = 256 := rfl; omega)

/-- The bytes of a fitting ASCII text are its characters' codes. -/
theorem toStr_ascii {s : String} (hs : s.toByteArray.size ≤ U32.max) (ha : ∀ c ∈ s.toList, c.toNat < 128) :
    (toStr s).val.map (·.val) = s.toList.map Char.toNat := by
  rw [toStr_eq s hs]
  simp only [toStrOfLe, Slice.from_val, List.map_map]
  refine (List.map_congr_left (g := UInt8.toNat) (fun _ _ => rfl)).trans ?_
  rw [byteArray_toList, ← String.utf8Encode_toList]
  simp only [List.utf8Encode, List.toList_data_toByteArray]
  exact utf8_ascii_map _ ha

/-- The encoding of an ASCII text is its characters' codes. -/
theorem strOfString_ascii {s : String} {x : Str} (h : StdModel.strOfString s = Result.ok x)
    (ha : ∀ c ∈ s.toList, c.toNat < 128) : x.val.map (·.val) = s.toList.map Char.toNat := by
  unfold StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    simp only [Slice.from_val, List.map_map]
    refine (List.map_congr_left (g := UInt8.toNat) (fun _ _ => rfl)).trans ?_
    rw [byteArray_toList, ← String.utf8Encode_toList]
    simp only [List.utf8Encode, List.toList_data_toByteArray]
    exact utf8_ascii_map _ ha
  · simp at h

/-! ### Escaping -/

/-- The escape scan over bytes that are neither a dot nor a guillemet's lead byte finds nothing. -/
theorem needs_escape_loop_plain :
    ∀ (b : Slice U8) (i : Usize) (f : U8) (out : _root_.Sum Unit Unit), env.needs_escape_loop b i f = Result.ok out →
      (∀ x ∈ b.val, x.val ≠ 46 ∧ x.val ≠ 194) → out = .inr () := by
  partial_induct env.needs_escape_loop
  intro loop ih b i f out h hb
  dsimp only at h
  split at h
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    have hxm : x ∈ b.val := List.mem_of_getElem? (slice_index_usize_eq hx)
    obtain ⟨h46, h194⟩ := hb x hxm
    have hx46 : x ≠ 46#u8 := fun he => h46 (by rw [he]; rfl)
    have hx194 : x ≠ 194#u8 := fun he => h194 (by rw [he]; rfl)
    simp only [hx, hx46, hx194, ↓reduceIte, bind_ok] at h
    obtain ⟨sv, hsv, h⟩ := bind_eq_ok h
    obtain ⟨i4, -, hsv⟩ := bind_eq_ok hsv
    cases Result.ok_injective hsv
    exact ih _ _ _ _ h hb
  · cases Result.ok_injective h
    rfl

/-- A nonempty text of bytes other than a dot or a guillemet's lead byte, not starting with `#`, needs
no escaping. -/
theorem needs_escape_plain {part : Str} {e : Bool} (h : env.needs_escape part = Result.ok e) (hne : part.val ≠ [])
    (hh : ∀ x, part.val.head? = some x → x.val ≠ 35) (hb : ∀ x ∈ part.val, x.val ≠ 46 ∧ x.val ≠ 194) :
    e = false := by
  unfold env.needs_escape at h
  obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
  simp only [core.str.Str.as_bytes] at hb0
  cases Result.ok_injective hb0
  obtain ⟨be, hbe, h⟩ := bind_eq_ok h
  simp only [core.slice.Slice.is_empty] at hbe
  cases Result.ok_injective hbe
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp (by simpa using hemp)) hne
  · obtain ⟨x, hx, h⟩ := bind_eq_ok h
    have hx0 : part.val.head? = some x := by
      rw [List.head?_eq_getElem?]
      exact slice_index_usize_eq hx
    have hx35 : x ≠ 35#u8 := fun he => hh x hx0 (by rw [he]; rfl)
    simp only [hx35, ↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    rw [needs_escape_loop_plain _ _ _ _ hs hb] at h
    cases Result.ok_injective h
    rfl

/-- The display text of a plain component under the root is the component. -/
theorem keyDisplay_root_plain {ev : env.Environment} {part : Str} {d : alloc.sync.Arc Str}
    (h : keyDisplay ev (.Str 0#u32 part) = Result.ok (some d)) (hne : part.val ≠ [])
    (hh : ∀ x, part.val.head? = some x → x.val ≠ 35) (hb : ∀ x ∈ part.val, x.val ≠ 46 ∧ x.val ≠ 194) :
    d = part := by
  unfold keyDisplay at h
  obtain ⟨⟨display, _⟩, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.format_str_display at hd
  simp only [↓reduceIte, lift, alloc.sync.Arc.deref, alloc.sync.Arc.clone, bind_ok] at hd
  obtain ⟨b, hb', hd⟩ := bind_eq_ok hd
  have hoff := needs_escape_plain hb' hne hh hb
  simp only [hoff, Bool.false_eq_true, ↓reduceIte] at hd
  exact (Prod.mk.inj (Result.ok_injective hd)).1.symm

/-- The whole range of a text is the text. -/
theorem str_index_full {s out : Str} {e : Usize} (he : e.val = s.val.length)
    (h : Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr s
      { start := 0#usize, «end» := e } = Result.ok out) : out = s := by
  simp only [Str.Insts.CoreOpsIndexIndex.index, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet] at h
  split at h
  · simp only [bind_ok] at h
    cases Result.ok_injective h
    apply Slice.ext
    simp [he]
  · simp at h

/-! ### Interning a text without dots -/

/-- `Environment::name`'s walk (`env.rs:429-437`) over a nonempty text without dots interns the whole
text as one component under the root. -/
private theorem name_loop_plain_aux (s : Str) (bytes : Slice U8) :
    ∀ (self : env.Environment) (n : U32) (start i : Usize) (r : U32 × env.Environment),
      env.Environment.name_loop s self bytes n start i = Result.ok r → bytes = s → (∀ x ∈ s.val, x.val ≠ 46) →
      0 < s.val.length → bytes.val.length < Usize.max ∧
      (s.val.length < i.val → r = (n, self)) ∧
      (i.val ≤ s.val.length → n = 0#u32 → start = 0#usize → env.Environment.str_name self 0#u32 s = Result.ok r) := by
  partial_induct env.Environment.name_loop
  intro loop ih self n start i r h hb hd hpos
  subst hb
  dsimp only at h
  split at h
  · rename_i hle
    have hle' : i.val ≤ bytes.val.length := by scalar_tac
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨⟨self1, n1, start1⟩, hst, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨hlen, hrec⟩ := ih _ _ _ _ _ h rfl hd hpos
    have hi3v : i3.val = i.val + 1 := by
      rw [← Result.ok_injective hi3]
      exact Leap.Refinement.Models.usize_wrapping_succ_val i (hle'.trans_lt hlen) le_rfl
    refine ⟨hlen, fun hlt => absurd hle' (by omega), fun _ hn hs => ?_⟩
    subst hn hs
    split at hs1
    · rename_i hieq
      have hiv : i.val = bytes.val.length := by scalar_tac
      cases Result.ok_injective hs1
      simp only at hst
      have hgt : i > 0#usize := by scalar_tac
      simp only [hgt, ↓reduceIte] at hst
      obtain ⟨⟨self2, n2⟩, hsn, hst⟩ := bind_eq_ok hst
      obtain ⟨s2, hs2, hsn⟩ := bind_eq_ok hsn
      obtain ⟨⟨n3, self3⟩, hstr, hsn⟩ := bind_eq_ok hsn
      cases Result.ok_injective hsn
      obtain ⟨st2, -, hst⟩ := bind_eq_ok hst
      cases Result.ok_injective hst
      rw [str_index_full hiv hs2] at hstr
      rw [(hrec.1 (by omega))]
      exact hstr
    · rename_i hne
      obtain ⟨x, hx, hs1⟩ := bind_eq_ok hs1
      have hx46 : x ≠ 46#u8 := fun he => hd x (List.mem_of_getElem? (slice_index_usize_eq hx)) (by rw [he]; rfl)
      simp only [hx46, ↓reduceIte] at hs1
      cases Result.ok_injective hs1
      simp only at hst
      cases Result.ok_injective hst
      have hilt : i.val < bytes.val.length := by
        have : i.val ≠ bytes.val.length := fun he => hne (by scalar_tac)
        omega
      exact hrec.2 (by omega) rfl rfl
  · rename_i hgt
    cases Result.ok_injective h
    have finished : bytes.val.length < i.val := by
      change ¬ i.val ≤ bytes.val.length at hgt
      omega
    exact ⟨finished.trans_le (by scalar_tac), fun _ => rfl, fun hle => absurd hle (by scalar_tac)⟩

theorem name_loop_plain (s : Str) (bytes : Slice U8) :
    ∀ (self : env.Environment) (n : U32) (start i : Usize) (r : U32 × env.Environment),
      env.Environment.name_loop s self bytes n start i = Result.ok r → bytes = s → (∀ x ∈ s.val, x.val ≠ 46) →
      0 < s.val.length →
      (s.val.length < i.val → r = (n, self)) ∧
      (i.val ≤ s.val.length → n = 0#u32 → start = 0#usize → env.Environment.str_name self 0#u32 s = Result.ok r) := by
  intro ev n start i r h hs hd hp
  exact (name_loop_plain_aux s bytes ev n start i r h hs hd hp).2

/-! ### Decimal texts -/

/-- A text of decimal digits. -/
def DigitText (D : String) : Prop := ∀ c ∈ D.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57

theorem digitText_append {D E : String} (hD : DigitText D) (hE : DigitText E) : DigitText (D ++ E) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (hD c) (hE c)

/-- The digit table `env::push_decimal` indexes (`env.rs:707-710`). -/
theorem digit_table : (toStr "0123456789").val.map (·.val) = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57] := by
  have hsz : "0123456789".toByteArray.size = 10 := rfl
  have hfit : "0123456789".toByteArray.size ≤ U32.max := by rw [hsz, U32.max_eq]; omega
  have hlist : "0123456789".toList = ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'] := rfl
  have hascii : ∀ c ∈ "0123456789".toList, c.toNat < 128 := by
    rw [hlist]
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [toStr_ascii hfit hascii, hlist]
  rfl

/-- The digit writer (`env.rs:707-710`) appends `Nat.digitChar digit.val`. -/
private theorem push_digit_eq_char {text out : String} {digit : Usize} (bound : digit.val < 10)
    (run : env.push_digit text digit = Result.ok out) :
    out = text ++ String.singleton (Nat.digitChar digit.val) := by
  unfold env.push_digit at run
  obtain ⟨i, hi, run⟩ := bind_eq_ok run
  have hiv : i.val = digit.val + 1 := by
    rw [← Result.ok_injective hi]
    exact Leap.Refinement.Models.usize_wrapping_succ_val digit bound (by scalar_tac)
  obtain ⟨sd, hsd, run⟩ := bind_eq_ok run
  simp only [Str.Insts.CoreOpsIndexIndex.index, core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexStrStr.index,
    StdModel.strGet] at hsd
  split at hsd
  · simp only [bind_ok] at hsd
    cases Result.ok_injective hsd
    unfold alloc.string.String.push_str at run
    obtain ⟨R, hR, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    have hRs := strOfString_stringOfStr hR
    have hdig : ∀ d, d < 10 → ∀ (L : List U8) (hL : L.map (·.val) = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57])
        (x : Str), x.val = (L.take (d + 1)).drop d → ∀ R : String, StdModel.strOfString R = Result.ok x →
        R = String.singleton (Nat.digitChar d) := by
      intro d hd L hL x hx R hR
      have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
      have hmap : x.val.map (·.val) = [48 + d] := by
        rw [hx, List.map_drop, List.map_take, hL]
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hval : ∀ (S : String), S.toByteArray.size ≤ U32.max → (∀ c ∈ S.toList, c.toNat < 128) →
          S.toList.map Char.toNat = [48 + d] → R = S := by
        intro S hS hSa hSl
        refine (strOfString_eq_toStr hR hS).mp (Slice.ext _ _ ?_)
        apply List.map_injective_iff.mpr (fun a b h => UScalar.eq_of_val_eq h)
        rw [hmap, toStr_ascii hS hSa, hSl]
      have hS := hval (String.singleton (Nat.digitChar d))
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hS (lit_fits _ (by change 1 ≤ 1000; omega)) (by simp [Nat.digitChar]) (by decide)
    rw [hdig digit.val bound _ digit_table _ (by simp only [Slice.from_val]; rw [hiv]) R hRs]
  · simp at hsd

theorem push_digit_digit {text out : String} {digit : Usize} (bound : digit.val < 10)
    (run : env.push_digit text digit = Result.ok out) : ∃ D, out = text ++ D ∧ DigitText D := by
  refine ⟨String.singleton (Nat.digitChar digit.val), push_digit_eq_char bound run, ?_⟩
  have hcases : digit.val = 0 ∨ digit.val = 1 ∨ digit.val = 2 ∨ digit.val = 3 ∨ digit.val = 4 ∨
      digit.val = 5 ∨ digit.val = 6 ∨ digit.val = 7 ∨ digit.val = 8 ∨ digit.val = 9 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> simp [DigitText, Nat.digitChar]

private theorem toDigitsCore_append (fuel n : Nat) (ds : List Char) :
    Nat.toDigitsCore 10 fuel n ds = Nat.toDigitsCore 10 fuel n List.nil ++ ds := by
  induction fuel generalizing n ds with
  | zero => rfl
  | succ f ih =>
    rw [Nat.toDigitsCore, Nat.toDigitsCore]
    by_cases h0 : n / 10 = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds), ih (n / 10) ([Nat.digitChar (n % 10)] : List Char),
        List.append_assoc, List.singleton_append]

private theorem toString_nat_ge10 {n : Nat} (hge : 10 ≤ n) :
    toString n = toString (n / 10) ++ String.singleton (Nat.digitChar (n % 10)) := by
  have h1 : ∀ m, toString m = String.ofList (Nat.toDigits 10 m) := fun _ => rfl
  rw [h1 n, h1 (n / 10)]
  unfold Nat.toDigits
  have hstep : Nat.toDigitsCore 10 (n + 1) n List.nil =
      Nat.toDigitsCore 10 n (n / 10) ([Nat.digitChar (n % 10)] : List Char) := by
    rw [Nat.toDigitsCore, ite_eq_right (by omega)]
  rw [hstep, toDigitsCore_append]
  have hfuel : Nat.toDigitsCore 10 n (n / 10) List.nil = Nat.toDigitsCore 10 (n / 10 + 1) (n / 10) List.nil := by
    have hgen : ∀ (f₁ f₂ m : Nat), m < f₁ → m < f₂ →
        Nat.toDigitsCore 10 f₁ m List.nil = Nat.toDigitsCore 10 f₂ m List.nil := by
      intro f₁
      induction f₁ with
      | zero => intro _ m hm; omega
      | succ f₁ ih =>
        intro f₂ m hm₁ hm₂
        cases f₂ with
        | zero => omega
        | succ f₂ =>
          rw [Nat.toDigitsCore, Nat.toDigitsCore]
          by_cases h0 : m / 10 = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            rw [toDigitsCore_append f₁, toDigitsCore_append f₂, ih f₂ (m / 10) (by omega) (by omega)]
    exact hgen n (n / 10 + 1) (n / 10) (by omega) (Nat.lt_succ_self _)
  rw [hfuel, String.ofList_append]
  rfl

private theorem toString_nat_lt10 {n : Nat} (hlt : n < 10) :
    toString n = String.singleton (Nat.digitChar n) := by
  change String.ofList (Nat.toDigits 10 n) = String.singleton (Nat.digitChar n)
  unfold Nat.toDigits Nat.toDigitsCore
  rw [ite_eq_left (by omega), Nat.mod_eq_of_lt hlt]
  rfl

/-- `env.push_decimal` appends the exact Lean decimal representation `toString n.val`. -/
theorem push_decimal_eq_toString :
    ∀ (text : String) (n : U64) (out : String),
      env.push_decimal text n = Result.ok out → out = text ++ toString n.val := by
  intro text
  partial_induct env.push_decimal
  intro decimal ih n out run
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
  have hcast : ∀ r : U64, r.val < 10 → (UScalar.cast .Usize r).val = r.val := fun r hr => by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  split at run
  · rename_i hge
    have hgeNat : 10 ≤ n.val := hge
    obtain ⟨q, hq, run⟩ := bind_eq_ok run
    obtain ⟨wp, hp, run⟩ := bind_eq_ok run
    obtain ⟨r, hr, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    have hvq : q.val = n.val / 10 := by
      obtain ⟨z, hz, hvz⟩ := UScalar.div_spec (x := n) (y := 10#u64) (by decide)
      cases Result.ok_injective (hq.symm.trans hz); exact hvz
    have hvr : r.val = n.val % 10 := by
      have hsp := UScalar.rem_spec (x := n) (y := 10#u64) (by decide)
      rw [hr, WP.spec_ok] at hsp; exact hsp
    have hwp := ih q wp hp
    have hrLt : r.val < 10 := by omega
    have hcr := hcast r hrLt
    have hout := push_digit_eq_char (by omega) run
    rw [hout, hwp, hvq, hcr, hvr, String.append_assoc, ← toString_nat_ge10 hgeNat]
  · rename_i hlt
    have hltNat : n.val < 10 := by
      have : ¬ 10 ≤ n.val := hlt
      omega
    obtain ⟨r, hr, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    have hvr : r.val = n.val % 10 := by
      have hsp := UScalar.rem_spec (x := n) (y := 10#u64) (by decide)
      rw [hr, WP.spec_ok] at hsp; exact hsp
    have hrLt : r.val < 10 := by omega
    have hcr := hcast r hrLt
    have hout := push_digit_eq_char (by omega) run
    rw [hout, hcr, hvr, Nat.mod_eq_of_lt hltNat, ← toString_nat_lt10 hltNat]

/-- Formatting `"rec_"` with `push_decimal` at `k + 1` yields the UTF-8 string `s!"rec_{k + 1}"`. -/
theorem aux_recursor_str_eq {k : Nat} {initial suffix : String} {text : Str} {digits : U64}
    (seed : alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "rec_") = Result.ok initial)
    (num : digits.val = k + 1)
    (decimal : env.push_decimal initial digits = Result.ok suffix)
    (deref : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref suffix = Result.ok text) :
    strToUTF8? text = some s!"rec_{k + 1}" := by
  have hinit : initial = "rec_" :=
    stringOfStr_toStr (b := "rec_") (by rw [U32.max_eq]; decide) seed
  have hsuf := push_decimal_eq_toString initial digits suffix decimal
  rw [hinit, num] at hsuf
  have hread : StdModel.strOfString suffix = Result.ok text := deref
  unfold StdModel.strOfString at hread
  dsimp only at hread
  split at hread
  · cases Result.ok_injective hread
    unfold strToUTF8?
    have bytes : ByteArray.mk ((Slice.from _ (by assumption) : Slice U8).val.toArray.map
        (fun b => b.val.toUInt8)) = suffix.toByteArray := by
      apply ByteArray.ext
      apply Array.ext'
      simp only [Slice.from_val, Array.toList_map, List.map_map]
      rw [Leap.Refinement.Terms.byteArray_toList_eq_data_toList]
      simp [Function.comp_def]
    rw [bytes]
    have hRound : String.fromUTF8? suffix.toByteArray = some suffix := by
      simp [String.fromUTF8?, suffix.isValidUTF8]
    rw [hRound, hsuf]
    rfl
  · simp at hread

/-- The decimal writer (`env.rs:712-722`) appends decimal digits. -/
theorem push_decimal_digits : ∀ text n out, env.push_decimal text n = Result.ok out → ∃ D, out = text ++ D ∧ DigitText D := by
  intro text
  partial_induct env.push_decimal
  intro decimal ih n out run
  dsimp! (config := {zeta := true, iota := true, proj := true}) only at run
  have hcast : ∀ r : U64, r.val < 10 → (UScalar.cast .Usize r).val < 10 := fun r hr => by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq]
    · exact hr
    · cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  split at run
  · obtain ⟨q, -, run⟩ := bind_eq_ok run
    obtain ⟨wp, hp, run⟩ := bind_eq_ok run
    obtain ⟨r, hr, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    have hvr : r.val = n.val % 10 := by
      have hv := UScalar.rem_spec n (y := 10#u64) (by decide)
      rw [hr, WP.spec_ok] at hv
      exact hv
    obtain ⟨D1, rfl, hD1⟩ := ih _ _ hp
    obtain ⟨D2, rfl, hD2⟩ := push_digit_digit (hcast r (by rw [hvr]; omega)) run
    exact ⟨D1 ++ D2, by rw [String.append_assoc], digitText_append hD1 hD2⟩
  · obtain ⟨r, hr, run⟩ := bind_eq_ok run
    simp only [lift, bind_ok] at run
    have hvr : r.val = n.val % 10 := by
      have hv := UScalar.rem_spec n (y := 10#u64) (by decide)
      rw [hr, WP.spec_ok] at hv
      exact hv
    exact push_digit_digit (hcast r (by rw [hvr]; omega)) run

/-! ### The tried texts -/

/-- The texts `fresh_universe` tries: `u` and `u_` followed by decimal digits. -/
def UniverseText (s : String) : Prop := s = "u" ∨ ∃ D, DigitText D ∧ s = "u_" ++ D

theorem universeText_chars {s : String} (h : UniverseText s) :
    s.toList.head? = some 'u' ∧ ∀ c ∈ s.toList, c.toNat < 128 ∧ c.toNat ≠ 46 := by
  rcases h with rfl | ⟨D, hD, rfl⟩
  · refine ⟨rfl, fun c hc => ?_⟩
    change c ∈ ['u'] at hc
    obtain rfl := List.mem_singleton.mp hc
    decide
  · refine ⟨by simp [String.toList_append], fun c hc => ?_⟩
    rw [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · have : "u_".toList = ['u', '_'] := by decide
      rw [this] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · have := hD c hc
      omega

/-- `fresh_universe`'s loop (`inductive.rs:1396-1400`) returns a tried text that is none of the
parameters' names. -/
theorem fresh_universe_loop_ok (ps : Slice U32) (ev : env.Environment) :
    ∀ (s : String) (idx : U64) (out : String), inductive.fresh_universe_loop ps ev s idx = Result.ok out →
      UniverseText s → UniverseText out ∧
        ∀ p ∈ ps.val, ∃ a, arenaCell ev.names p.val = some a ∧ ∀ enc, StdModel.strOfString out = Result.ok enc → a ≠ enc := by
  partial_induct inductive.fresh_universe_loop
  intro loop ih s idx out h hs
  obtain ⟨it, hit, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.iter at hit
  cases Result.ok_injective hit
  obtain ⟨⟨b, it'⟩, hany, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  split at h
  · obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1' : s1 = "u_" := stringOfStr_toStr (lit_fits _ (by decide)) hs1
    subst hs1'
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    obtain ⟨D, rfl, hD⟩ := push_decimal_digits _ _ _ hs2
    obtain ⟨idx1, -, h⟩ := bind_eq_ok h
    exact ih _ _ _ h (.inr ⟨D, hD, rfl⟩)
  · rename_i hb
    have hbf : b = false := by simpa using hb
    subst hbf
    cases Result.ok_injective h
    refine ⟨hs, fun p hp => ?_⟩
    unfold core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any at hany
    exact any_false (Q := fun x => ∃ a, arenaCell ev.names x.val = some a ∧
        ∀ enc, StdModel.strOfString s = Result.ok enc → a ≠ enc) (p0 := (ev, s)) slice_pops
      (fun x b' p' hx => by
        simp only [inductive.fresh_universe.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool.call_mut] at hx
        obtain ⟨a, ha, hx⟩ := bind_eq_ok hx
        simp only [env.Environment.impl.names] at ha
        cases Result.ok_injective ha
        obtain ⟨i, hi, hx⟩ := bind_eq_ok hx
        simp only [lift] at hi
        cases Result.ok_injective hi
        obtain ⟨a1, ha1, hx⟩ := bind_eq_ok hx
        have hcell := index_cell_iff.mp ha1
        rw [cast_usize_val] at hcell
        obtain ⟨s1, hs1, hx⟩ := bind_eq_ok hx
        simp only [lift, alloc.sync.Arc.as_ref] at hs1
        cases Result.ok_injective hs1
        obtain ⟨b1, hb1, hx⟩ := bind_eq_ok hx
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hx)
        refine ⟨rfl, fun hbf => ⟨a1, hcell, fun enc henc he => ?_⟩⟩
        simp only [Shared0Str.Insts.CoreCmpPartialEqString.eq, henc, bind_ok] at hb1
        cases Result.ok_injective hb1
        simp [he] at hbf) _ _ _ hany rfl p (by simpa [sliceRest] using hp)

/-! ### `fresh_universe` -/

/-- No engine-known text starts with `u`, so none is a text `fresh_universe` tries. -/
theorem knownTexts_head {K : String} (hK : K ∈ knownTexts) : ((toStr K).val.map (·.val)).head? ≠ some 117 := by
  have step : ∀ s : String, s.toByteArray.size ≤ U32.max →
      (s.toList.all fun c => decide (c.toNat < 128)) = true →
      (s.toList.map Char.toNat).head? ≠ some 117 →
      ((toStr s).val.map (·.val)).head? ≠ some 117 := fun s hfit ha hhd => by
    rw [toStr_ascii hfit (fun c hc => of_decide_eq_true (List.all_eq_true.mp ha c hc))]
    exact hhd
  simp only [knownTexts, List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact step _ (lit_fits _ (by decide)) (by decide) (by decide)

/-- `inductive::fresh_universe` (`inductive.rs:1393-1402`) interns a name that is none of the parameters:
the known constants are unchanged and the name tables stay well formed. -/
theorem fresh_universe_ok {ctx : synthetic.Context} {ev ev' : env.Environment} {ps : Slice U32} {n : U32}
    (hnt : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : inductive.fresh_universe ev ps = Result.ok (n, ev')) :
    nbe.Known.new ev' ctx = nbe.Known.new ev ctx ∧ n ∉ ps.val ∧ NameTablesOK ev' := by
  unfold inductive.fresh_universe at h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have hs0' : s0 = "u" := stringOfStr_toStr (lit_fits _ (by decide)) hs0
  subst hs0'
  obtain ⟨out, hout, h⟩ := bind_eq_ok h
  obtain ⟨hU, hfree⟩ := fresh_universe_loop_ok ps ev _ _ _ hout (.inl rfl)
  obtain ⟨enc, henc, h⟩ := bind_eq_ok h
  simp only [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref] at henc
  obtain ⟨hhead, hchars⟩ := universeText_chars hU
  have hmap := strOfString_ascii henc fun c hc => (hchars c hc).1
  have hencHead : (enc.val.map (·.val)).head? = some 117 := by
    rw [hmap, List.head?_map, hhead]; rfl
  have hne : enc.val ≠ [] := fun he => by rw [he] at hencHead; simp at hencHead
  have h35 : ∀ x, enc.val.head? = some x → x.val ≠ 35 := fun x hx => by
    rw [List.head?_map, hx] at hencHead
    simp at hencHead
    omega
  have hb : ∀ x ∈ enc.val, x.val ≠ 46 ∧ x.val ≠ 194 := fun x hx => by
    have hm : x.val ∈ out.toList.map Char.toNat := by rw [← hmap]; exact List.mem_map_of_mem hx
    obtain ⟨c, hc, hcx⟩ := List.mem_map.mp hm
    have := hchars c hc
    omega
  have hfree' : ∀ p ∈ ps.val, ∃ a, arenaCell ev.names p.val = some a ∧ a ≠ enc := fun p hp => by
    obtain ⟨a, ha, hae⟩ := hfree p hp
    exact ⟨a, ha, hae enc henc⟩
  unfold env.Environment.name at h
  obtain ⟨m0, hm0, h⟩ := bind_eq_ok h
  simp only [lift] at hm0
  cases Result.ok_injective hm0
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hget : nameGet ev enc = Result.ok o := ho
  cases o with
  | some n0 =>
    cases Result.ok_injective h
    refine ⟨rfl, fun hn => ?_, hnt⟩
    obtain ⟨a, ha, hae⟩ := hfree' n hn
    have hc := hnt.2.2.2.2.2.1 enc n hget
    rw [ha] at hc
    exact hae (Option.some.inj hc)
  | none =>
    obtain ⟨bytes, hbytes, h⟩ := bind_eq_ok h
    simp only [core.str.Str.as_bytes] at hbytes
    cases Result.ok_injective hbytes
    have hpos : 0 < enc.val.length := List.length_pos_iff.mpr hne
    have hstr := (name_loop_plain enc enc ev 0#u32 0#usize 0#usize (n, ev') h rfl (fun x hx => (hb x hx).1)
      hpos).2 (Nat.zero_le _) rfl rfl
    obtain ⟨hnt', hgets, hkey, -⟩ := str_name_tables hnt hc hstr
    have same : ({ ev with compact_name_intern := none } : env.Environment) = ev := by
      cases ev
      cases hc
      rfl
    unfold env.Environment.str_name at hstr
    obtain ⟨buf, _, hstr⟩ := bind_eq_ok hstr
    obtain ⟨⟨j, e, buf'⟩, hin, hstr⟩ := bind_eq_ok hstr
    obtain ⟨hn, he⟩ := Prod.mk.inj (Result.ok_injective hstr)
    subst j e
    unfold env.Environment.str_name_in at hin
    rw [hc] at hin
    simp only [core.option.Option.as_mut, bind_ok, Aeneas.Std.uncurry_apply_pair] at hin
    obtain ⟨a, ha, hin⟩ := bind_eq_ok hin
    simp only [core.convert.IntoFrom.into, alloc.sync.ArcStr.Insts.CoreConvertFromShared0Str.from] at ha
    cases Result.ok_injective ha
    rw [same] at hin
    obtain ⟨-, hxN', -⟩ := intern_name_facts hnt hin
    have hdisp : ∀ ev0 d, keyDisplay ev0 (.Str 0#u32 enc) = Result.ok (some d) → d = enc :=
      fun _ _ hd => keyDisplay_root_plain hd hne h35 hb
    refine ⟨known_new_of_texts (fun K hK => ?_) _, fun hn => ?_, hnt'⟩
    · rcases hgets (toStr K) with h1 | ⟨d, hd, hq, -⟩
      · exact h1
      · rw [hdisp _ _ hd] at hq
        exact absurd (by rw [hq]; exact hencHead) (knownTexts_head hK)
    · obtain ⟨a, ha, hae⟩ := hfree' n hn
      have hpos' : 0 < n.val := by
        rcases Nat.eq_zero_or_pos n.val with h0 | h0
        · rw [h0, hnt'.2.2.2.1] at hkey; cases hkey
        · exact h0
      obtain ⟨d, hd, hcd⟩ := hnt'.2.2.2.2.2.2.2.2 n.val _ hpos' hkey
      rw [hdisp _ _ hd, hxN' _ _ ha] at hcd
      exact hae (Option.some.inj hcd)


end Layered.Check
