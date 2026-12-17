import JS.Shallow
import JS.Verify.Lib.Simp
import JS.Verify.Lib.Number

/-!
# Callbacks of the array methods in contracts

The models of the array methods take callbacks that may read the index. When a callback ignores
it, as most do, the models are Lean's `Array.filter`, `Array.map`, `Array.any`, `Array.all`,
`Array.findIdx?` and `Array.foldl`, whose library facts the automation then uses: these
equations are `ts_simp` lemmas.

Loop invariants over a prefix `xs.extract 0 i` extend it one element at a time
(`filterI_extract_succ`, `filter_extract_succ`); `findIndexI_spec` characterizes the first
selected index or `-1`. `truthyN_eq` states the truthiness of a Number as `x !== 0 &&
!Number.isNaN(x)`.
-/

namespace JS.Shallow

open JS.Logic

section bridge
variable {α β : Type}

theorem take_succ_of_lt (xs : Array α) {i : Nat} (hi : i < xs.size) :
    xs.toList.take (i + 1) = xs.toList.take i ++ [xs[i]] := by
  rw [List.take_add_one]; simp [Array.getElem?_eq_getElem hi]

theorem take_succ_of_ge (xs : Array α) {i : Nat} (hi : xs.size ≤ i) :
    xs.toList.take (i + 1) = xs.toList.take i := by
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]

theorem filterUpTo_toList (xs : Array α) (p : α → Bool) :
    ∀ i, (filterUpTo xs (fun x _ => p x) i).toList = (xs.toList.take i).filter p
  | 0 => by simp [filterUpTo]
  | i + 1 => by
    simp only [filterUpTo]
    split
    · rename_i hi
      rw [take_succ_of_lt xs hi, List.filter_append, ← filterUpTo_toList xs p i]
      split <;> simp_all
    · rw [take_succ_of_ge xs (by omega), filterUpTo_toList xs p i]

@[simp, ts_simp] theorem filterI_eq (xs : Array α) (p : α → Bool) : filterI xs (fun x _ => p x) = xs.filter p := by
  apply Array.toList_inj.1
  rw [filterI, filterUpTo_toList, Array.toList_filter, List.take_of_length_le (by simp)]

theorem mapUpTo_toList (xs : Array α) (f : α → β) :
    ∀ i, (mapUpTo xs (fun x _ => f x) i).toList = (xs.toList.take i).map f
  | 0 => by simp [mapUpTo]
  | i + 1 => by
    simp only [mapUpTo]
    split
    · rename_i hi
      rw [take_succ_of_lt xs hi, List.map_append, ← mapUpTo_toList xs f i]; simp
    · rw [take_succ_of_ge xs (by omega), mapUpTo_toList xs f i]

@[simp, ts_simp] theorem mapI_eq (xs : Array α) (f : α → β) : mapI xs (fun x _ => f x) = xs.map f := by
  apply Array.toList_inj.1
  rw [mapI, mapUpTo_toList, Array.toList_map, List.take_of_length_le (by simp)]

theorem findIdxUpTo_eq (xs : Array α) (p : α → Bool) :
    ∀ i, findIdxUpTo xs (fun x _ => p x) i = (xs.toList.take i).findIdx? p
  | 0 => by simp [findIdxUpTo]
  | i + 1 => by
    simp only [findIdxUpTo, findIdxUpTo_eq xs p i]
    by_cases hi : i < xs.size
    · rw [take_succ_of_lt xs hi, List.findIdx?_append]
      cases h : (xs.toList.take i).findIdx? p with
      | some k => simp
      | none =>
        have hlen : (xs.toList.take i).length = i := by simp; omega
        simp [hi, hlen]
    · rw [take_succ_of_ge xs (by omega)]
      cases (xs.toList.take i).findIdx? p <;> simp [hi]

theorem findIdx?_toList (xs : Array α) (p : α → Bool) : xs.toList.findIdx? p = xs.findIdx? p := by
  rw [← List.findIdx?_toArray, Array.toArray_toList]

theorem findIdxI_eq (xs : Array α) (p : α → Bool) : findIdxI xs (fun x _ => p x) = xs.findIdx? p := by
  rw [findIdxI, findIdxUpTo_eq, List.take_of_length_le (by simp), findIdx?_toList]

@[simp, ts_simp] theorem someI_eq (xs : Array α) (p : α → Bool) : someI xs (fun x _ => p x) = xs.any p := by
  rw [someI, findIdxI_eq, ← findIdx?_toList, List.findIdx?_isSome, Array.any_toList]

@[simp, ts_simp] theorem everyI_eq (xs : Array α) (p : α → Bool) : everyI xs (fun x _ => p x) = xs.all p := by
  rw [everyI, findIdxI_eq (p := fun x => !p x), ← findIdx?_toList, ← Array.all_toList]
  cases h : List.findIdx? (fun x => !p x) xs.toList with
  | none =>
    simp only [Option.isNone_none]
    rw [List.findIdx?_eq_none_iff] at h
    symm; rw [List.all_eq_true]; intro x hx; simpa using h x hx
  | some k =>
    simp only [Option.isNone_some]
    rw [List.findIdx?_eq_some_iff_getElem] at h
    obtain ⟨hk, hpk, -⟩ := h
    symm; simp only [List.all_eq_false]; exact ⟨_, List.getElem_mem hk, by simpa using hpk⟩

@[simp, ts_simp] theorem findIndexI_eq (xs : Array α) (p : α → Bool) :
    findIndexI xs (fun x _ => p x) = ((xs.findIdx? p).map Int.ofNat).getD (-1) := by
  rw [findIndexI, findIdxI_eq]

theorem foldUpTo_eq (xs : Array α) (g : β → α → β) (init : β) :
    ∀ i, foldUpTo xs (fun acc x _ => g acc x) init i = (xs.toList.take i).foldl g init
  | 0 => by simp [foldUpTo]
  | i + 1 => by
    simp only [foldUpTo]
    split
    · rename_i hi; rw [take_succ_of_lt xs hi, List.foldl_append, foldUpTo_eq xs g init i]; simp
    · rw [take_succ_of_ge xs (by omega), foldUpTo_eq xs g init i]

@[simp, ts_simp] theorem reduceI_eq (xs : Array α) (g : β → α → β) (init : β) :
    reduceI xs (fun acc x _ => g acc x) init = xs.foldl g init := by
  rw [reduceI, foldUpTo_eq, List.take_of_length_le (by simp), Array.foldl_toList]

end bridge
/-! ## Prefixes and searches -/

section facts
variable {α β : Type}

@[simp, ts_simp] theorem filterI_empty (f : α → Nat → Bool) : filterI (#[] : Array α) f = #[] := rfl
@[simp, ts_simp] theorem mapI_empty (f : α → Nat → β) : mapI (#[] : Array α) f = #[] := rfl

theorem filterUpTo_extract (xs : Array α) (f : α → Nat → Bool) (n : Nat) :
    ∀ i, i ≤ n → filterUpTo (xs.extract 0 n) f i = filterUpTo xs f (min i xs.size)
  | 0, _ => by simp [filterUpTo]
  | i + 1, hi => by
    have ih := filterUpTo_extract xs f n i (by omega)
    simp only [filterUpTo, Array.size_extract]
    by_cases h : i < xs.size
    · rw [show min (i + 1) xs.size = i + 1 by omega]
      simp only [filterUpTo, h, show i < min n xs.size - 0 by omega, ↓reduceDIte, ih, show min i xs.size = i by omega,
        Array.getElem_extract, Nat.zero_add]
    · rw [show min (i + 1) xs.size = min i xs.size by omega]
      simp only [show ¬ i < min n xs.size - 0 by omega, ↓reduceDIte, ih]

/-- The elements of a prefix that `f` selects, with their indices in the array. -/
theorem filterI_extract (xs : Array α) (f : α → Nat → Bool) (n : Nat) :
    filterI (xs.extract 0 n) f = filterUpTo xs f (min n xs.size) := by
  rw [filterI, filterUpTo_extract xs f n _ (by simp; omega), Array.size_extract]
  congr 1; omega

theorem filterI_extract_succ (xs : Array α) (f : α → Nat → Bool) {i : Nat} (hi : i < xs.size) :
    filterI (xs.extract 0 (i + 1)) f =
      if f xs[i] i then (filterI (xs.extract 0 i) f).push xs[i] else filterI (xs.extract 0 i) f := by
  rw [filterI_extract, filterI_extract, show min (i + 1) xs.size = i + 1 by omega, show min i xs.size = i by omega]
  simp [filterUpTo, hi]

@[simp, ts_simp] theorem filterI_extract_size (xs : Array α) (f : α → Nat → Bool) :
    filterI (xs.extract 0 xs.size) f = filterI xs f := by
  rw [Array.extract_size]

theorem filter_extract_succ (xs : Array α) (p : α → Bool) {i : Nat} (hi : i < xs.size) :
    (xs.extract 0 (i + 1)).filter p = if p xs[i] then ((xs.extract 0 i).filter p).push xs[i] else (xs.extract 0 i).filter p := by
  have := filterI_extract_succ xs (fun x _ => p x) hi
  simp only [filterI_eq] at this
  exact this

theorem findIdxI_lt {xs : Array α} {f : α → Nat → Bool} {k : Nat} (h : findIdxI xs f = some k) : k < xs.size :=
  findIdxUpTo_lt h

theorem findIdxUpTo_none [Inhabited α] {xs : Array α} {f : α → Nat → Bool} :
    ∀ {i}, findIdxUpTo xs f i = none → ∀ j, j < i → j < xs.size → f xs[j]! j = false
  | 0, _, j, hj, _ => absurd hj (Nat.not_lt_zero _)
  | i + 1, h, j, hj, hjs => by
    simp only [findIdxUpTo] at h
    split at h
    · cases h
    · rename_i hnone
      rcases Nat.lt_or_ge j i with hji | hji
      · exact findIdxUpTo_none hnone j hji hjs
      · obtain rfl : j = i := by omega
        simp only [hjs, ↓reduceDIte] at h
        rw [getElem!_pos xs j hjs]
        split at h
        · cases h
        · simpa using ‹¬f xs[j] j = true›

theorem findIdxUpTo_first [Inhabited α] {xs : Array α} {f : α → Nat → Bool} :
    ∀ {i k}, findIdxUpTo xs f i = some k → k < xs.size ∧ f xs[k]! k = true ∧ ∀ j, j < k → f xs[j]! j = false
  | 0, _, h => by simp [findIdxUpTo] at h
  | i + 1, k, h => by
    simp only [findIdxUpTo] at h
    split at h
    · rename_i k' hk'; cases h; exact findIdxUpTo_first hk'
    · rename_i hnone
      split at h
      · rename_i hi
        split at h
        · rename_i hf; cases h
          exact ⟨hi, by rw [getElem!_pos xs i hi]; exact hf,
            fun j hj => findIdxUpTo_none hnone j hj (by omega)⟩
        · cases h
      · cases h

/-- `findIndex` gives the first index whose element `f` selects, or `-1` when there is none. -/
theorem findIndexI_spec [Prim α] [Inhabited α] (xs : Array α) (f : α → Nat → Bool) :
    (findIndexI xs f = -1 ∧ ∀ j, j < xs.size → f xs[j]! j = false) ∨
      ∃ k : Nat, findIndexI xs f = k ∧ k < xs.size ∧ f xs[k]! k = true ∧ ∀ j, j < k → f xs[j]! j = false := by
  unfold findIndexI findIdxI
  cases h : findIdxUpTo xs f xs.size with
  | none => exact .inl ⟨rfl, fun j hj => findIdxUpTo_none h j hj hj⟩
  | some k => exact .inr ⟨k, rfl, findIdxUpTo_first h⟩

theorem findIndexI_bounds [Prim α] (xs : Array α) (f : α → Nat → Bool) :
    -1 ≤ findIndexI xs f ∧ findIndexI xs f < xs.size := by
  unfold findIndexI findIdxI
  cases h : findIdxUpTo xs f xs.size with
  | none => simp; omega
  | some k => have := findIdxUpTo_lt h; simp; omega

theorem findIndexI_ge [Prim α] (xs : Array α) (f : α → Nat → Bool) : -1 ≤ findIndexI xs f :=
  (findIndexI_bounds xs f).1

theorem findIndexI_lt [Prim α] (xs : Array α) (f : α → Nat → Bool) : findIndexI xs f < xs.size :=
  (findIndexI_bounds xs f).2

grind_pattern findIndexI_ge => findIndexI xs f
grind_pattern findIndexI_lt => findIndexI xs f

theorem Number.ofInt_eq_ofNat_toNat {i : Int} (h : 0 ≤ i) : JS.Number.ofInt i = JS.Number.ofNat i.toNat := by
  rw [JS.Number.ofNat_eq_ofInt, Int.toNat_of_nonneg h]

theorem Number.sameValueZero_self (x : JS.Number) : x.sameValueZero x = true := by
  unfold JS.Number.sameValueZero
  cases h : x.isNaN
  · simp [JS.Number.equal_refl h]
  · simp

@[simp, ts_simp] theorem sameValueZeroV_number (a b : JS.Number) :
    sameValueZeroV (.number a) (.number b) = a.sameValueZero b := rfl

/-- `includes` on numbers compares by SameValueZero. -/
@[simp, ts_simp] theorem includesA_number (xs : Array JS.Number) (v : JS.Number) :
    includesA xs v = xs.any (·.sameValueZero v) := rfl

/-- An element of an array is found by `includes`. -/
theorem includesA_of_mem {xs : Array JS.Number} {x : JS.Number} (h : x ∈ xs) : includesA xs x = true := by
  rw [includesA_number, Array.any_eq_true']
  exact ⟨x, h, Number.sameValueZero_self x⟩

/-- A prefix as long as the array is the array, as at the exit of a loop over prefixes. -/
@[grind =] theorem extract_zero_of_size_le {xs : Array α} {n : Nat} (h : xs.size ≤ n) : xs.extract 0 n = xs :=
  Array.extract_eq_self_of_le h

end facts
/-! ## SameValueZero -/

theorem Number.sameValueZero_comm (x y : JS.Number) : x.sameValueZero y = y.sameValueZero x := by
  unfold JS.Number.sameValueZero; rw [Bool.and_comm, JS.Number.equal_symm]

theorem Number.sameValueZero_trans {x y z : JS.Number} (h1 : x.sameValueZero y = true) (h2 : y.sameValueZero z = true) :
    x.sameValueZero z = true := by
  unfold JS.Number.sameValueZero at *
  simp only [Bool.or_eq_true, Bool.and_eq_true] at *
  rcases h1 with ⟨hx, hy⟩ | h1 <;> rcases h2 with ⟨hy', hz⟩ | h2
  · exact .inl ⟨hx, hz⟩
  · exact absurd (JS.Number.equal_not_nan h2).1 (by simp [hy])
  · exact absurd (JS.Number.equal_not_nan h1).2 (by simp [hy'])
  · exact .inr (JS.Number.equal_trans h1 h2)

theorem includesA_push (xs : Array JS.Number) (y v : JS.Number) :
    includesA (xs.push y) v = (includesA xs v || y.sameValueZero v) := by
  simp [includesA_number]

/-- Values that SameValueZero identifies are found alike. -/
theorem includesA_congr (xs : Array JS.Number) {v w : JS.Number} (h : v.sameValueZero w = true) :
    includesA xs v = includesA xs w := by
  simp only [includesA_number]
  apply Bool.eq_iff_iff.2
  simp only [Array.any_eq_true]
  constructor
  · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, Number.sameValueZero_trans hx h⟩
  · rintro ⟨i, hi, hx⟩; exact ⟨i, hi, Number.sameValueZero_trans hx (by rw [Number.sameValueZero_comm]; exact h)⟩


/-! ## The truthiness of numbers -/

set_option exponentiation.threshold 2048 in
theorem Number.toRat?_of_isZero {x : JS.Number} (h : x.isZero = true) : x.toRat? = some 0 := by
  simp only [JS.Number.isZero, beq_iff_eq] at h
  unfold JS.Number.toRat?
  have hf : x.isFinite = true := by simp [JS.Number.isFinite, h]
  simp [hf, h]

/-- For a Number that is not NaN, `x === 0` exactly when it is a signed zero. -/
theorem Number.equal_posZero {x : JS.Number} (h : x.isNaN = false) :
    JS.Number.equal x JS.Number.posZero = x.isZero := by
  have h0 : JS.Number.posZero.toRat? = some 0 := by set_option exponentiation.threshold 2048 in decide
  have hn0 : JS.Number.posZero.isNaN = false := by decide
  unfold JS.Number.equal
  simp only [h, hn0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, h0]
  cases hr : x.toRat? with
  | some a =>
    by_cases ha : a = 0
    · subst ha; simp [JS.Number.isZero_of_toRat?_zero hr]
    · have hz : x.isZero = false := by
        cases hz : x.isZero
        · rfl
        · rw [Number.toRat?_of_isZero hz] at hr; cases hr; exact absurd rfl ha
      simp [ha, hz]
  | none =>
    have hf : x.isFinite = false := by
      unfold JS.Number.toRat? at hr; split at hr
      · cases hr
      · simp_all
    have hz : x.isZero = false := by
      simp only [JS.Number.isFinite, JS.Number.isZero, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hf ⊢; omega
    rw [hz]
    have hb : JS.Number.posZero.bits = 0 := by decide
    rw [hb, beq_eq_false_iff_ne]
    intro he
    simp only [JS.Number.isZero, JS.Number.magnitude, he] at hz
    exact absurd hz (by decide)

/-- The truthiness of a Number: neither a signed zero nor NaN. -/
theorem truthyN_eq (x : JS.Number) :
    truthyN x = decide (JS.Number.equal x JS.Number.posZero = false ∧ (!x.isNaN) = true) := by
  cases hn : x.isNaN
  · simp [truthyN, hn, Number.equal_posZero hn]
  · simp [truthyN, hn]

end JS.Shallow
