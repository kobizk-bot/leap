import JS.Number

/-!
# The 0-1 knapsack problem

Items `i < n` with integer weights `ws[i]` and values `vs[i]`; a selection of the first `n`
items is a list of `n` Booleans, item `i` taken where its entry is `true`. `knap ws vs n c` is
the recurrence over the first `n` items with the capacity `c`: without the last item, or with it
when it fits. For nonnegative weights and a nonnegative capacity it is the largest value of a
selection whose weight is at most the capacity: some selection achieves it (`knap_achieved`) and
none exceeds it (`knap_optimal`).
-/

namespace JS.Verify.Lib

/-- The total of the entries of `xs` that a selection takes. -/
def selSum : List Int → List Bool → Int
  | x :: xs, b :: bs => (if b then x else 0) + selSum xs bs
  | _, _ => 0

/-- The knapsack recurrence over the first `n` items with the capacity `c`. -/
def knap (ws vs : List Int) : Nat → Int → Int
  | 0, _ => 0
  | n + 1, c => if ws[n]! > c then knap ws vs n c else max (vs[n]! + knap ws vs n (c - ws[n]!)) (knap ws vs n c)

theorem selSum_append (xs : List Int) (bs : List Bool) (x : Int) (b : Bool) (h : xs.length = bs.length) :
    selSum (xs ++ [x]) (bs ++ [b]) = selSum xs bs + (if b then x else 0) := by
  induction xs generalizing bs with
  | nil => cases bs with
    | nil => simp [selSum]
    | cons _ _ => simp at h
  | cons y ys ih => cases bs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.cons_append, selSum]
      rw [ih cs (by simpa using h)]; omega

theorem selSum_nonneg (xs : List Int) (bs : List Bool) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ selSum xs bs := by
  induction xs generalizing bs with
  | nil => simp [selSum]
  | cons y ys ih => cases bs with
    | nil => simp [selSum]
    | cons c cs =>
      simp only [selSum]
      have := ih cs (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have := h y (List.mem_cons_self ..)
      split <;> omega

theorem take_succ_getElem! (xs : List Int) (n : Nat) (h : n < xs.length) :
    xs.take (n + 1) = xs.take n ++ [xs[n]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  simp [h]

/-- The recurrence is achieved by a selection whose weight is at most the capacity. -/
theorem knap_achieved (ws vs : List Int) : ∀ n, n ≤ ws.length → n ≤ vs.length → ∀ c, 0 ≤ c →
    ∃ sel : List Bool, sel.length = n ∧ selSum (ws.take n) sel ≤ c ∧ selSum (vs.take n) sel = knap ws vs n c := by
  intro n
  induction n with
  | zero => intro _ _ c hc; exact ⟨[], rfl, by simp [selSum]; omega, by simp [selSum, knap]⟩
  | succ n ih =>
    intro hw hv c hc
    rw [take_succ_getElem! ws n (by omega), take_succ_getElem! vs n (by omega)]
    obtain ⟨s0, hl0, hw0, hv0⟩ := ih (by omega) (by omega) c hc
    have hlw : (ws.take n).length = s0.length := by simp [hl0]; omega
    have hlv : (vs.take n).length = s0.length := by simp [hl0]; omega
    simp only [knap]
    split
    · exact ⟨s0 ++ [false], by simp [hl0], by rw [selSum_append _ _ _ _ hlw]; simpa using hw0,
        by rw [selSum_append _ _ _ _ hlv]; simpa using hv0⟩
    · rename_i hfit
      obtain ⟨s1, hl1, hw1, hv1⟩ := ih (by omega) (by omega) (c - ws[n]!) (by omega)
      have hlw1 : (ws.take n).length = s1.length := by simp [hl1]; omega
      have hlv1 : (vs.take n).length = s1.length := by simp [hl1]; omega
      by_cases hmax : knap ws vs n c ≤ vs[n]! + knap ws vs n (c - ws[n]!)
      · refine ⟨s1 ++ [true], by simp [hl1], ?_, ?_⟩
        · rw [selSum_append _ _ _ _ hlw1]; simp only [↓reduceIte]; omega
        · rw [selSum_append _ _ _ _ hlv1]; simp only [↓reduceIte]; omega
      · refine ⟨s0 ++ [false], by simp [hl0], ?_, ?_⟩
        · rw [selSum_append _ _ _ _ hlw]; simpa using hw0
        · rw [selSum_append _ _ _ _ hlv]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- No selection of nonnegative weights at most the capacity exceeds the recurrence. -/
theorem knap_optimal (ws vs : List Int) (hnn : ∀ w ∈ ws, 0 ≤ w) : ∀ n, n ≤ ws.length → n ≤ vs.length →
    ∀ c (sel : List Bool), sel.length = n → selSum (ws.take n) sel ≤ c → selSum (vs.take n) sel ≤ knap ws vs n c := by
  intro n
  induction n with
  | zero => intro _ _ c sel _ _; simp [selSum, knap]
  | succ n ih =>
    intro hw hv c sel hl hsw
    obtain ⟨s0, b, rfl⟩ : ∃ s0 b, sel = s0 ++ [b] :=
      ⟨sel.dropLast, sel.getLast (by rintro rfl; simp at hl), (List.dropLast_concat_getLast _).symm⟩
    have hl0 : s0.length = n := by simpa using hl
    rw [take_succ_getElem! ws n (by omega)] at hsw
    rw [take_succ_getElem! vs n (by omega)]
    have hlw : (ws.take n).length = s0.length := by simp [hl0]; omega
    have hlv : (vs.take n).length = s0.length := by simp [hl0]; omega
    rw [selSum_append _ _ _ _ hlw] at hsw
    rw [selSum_append _ _ _ _ hlv]
    have hnn' : ∀ w ∈ ws.take n, 0 ≤ w := fun w hw' => hnn w (List.mem_of_mem_take hw')
    have hwn : 0 ≤ ws[n]! := hnn _ (by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show n < ws.length by omega)])
    simp only [knap]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsw ⊢
      have := ih (by omega) (by omega) c s0 hl0 (by omega)
      split <;> omega
    | true =>
      simp only [↓reduceIte] at hsw ⊢
      have h0 := selSum_nonneg _ s0 hnn'
      have := ih (by omega) (by omega) (c - ws[n]!) s0 hl0 (by omega)
      split <;> omega

/-- The recurrence is bounded by the total magnitude of the values. -/
theorem knap_abs_le (ws vs : List Int) : ∀ n c, (knap ws vs n c).natAbs ≤ ((vs.take n).map Int.natAbs).sum := by
  intro n
  induction n with
  | zero => intro c; simp [knap]
  | succ n ih =>
    intro c
    by_cases hn : n < vs.length
    · rw [take_succ_getElem! vs n hn]
      simp only [knap, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      have h1 := ih c
      have h2 := ih (c - ws[n]!)
      split <;> omega
    · rw [List.take_of_length_le (by omega)]
      have hge : vs.take n = vs := List.take_of_length_le (by omega)
      have hz : vs[n]! = 0 := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (show vs.length ≤ n by omega)]
      simp only [knap, hz]
      have h1 := ih c
      have h2 := ih (c - ws[n]!)
      rw [hge] at h1 h2
      split <;> omega

theorem sum_take_le (xs : List Nat) (n : Nat) : (xs.take n).sum ≤ xs.sum := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => cases n with
    | zero => simp
    | succ n => simp only [List.take_succ_cons, List.sum_cons]; have := ih n; omega

end JS.Verify.Lib
