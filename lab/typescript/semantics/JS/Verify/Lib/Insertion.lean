import JS.Verify.Lib.Order

namespace JS.Verify.Lib

open JS

theorem set_hole {P L : List Number} {h : Nat} (hh : h ≤ P.length) (x v : Number) :
    (P.take h ++ x :: L).set h v = P.take h ++ v :: L := by
  rw [List.set_append_right _ _ (by simp; omega)]
  simp [Nat.min_eq_left hh]

theorem take_pred {P : List Number} {h : Nat} (h0 : 0 < h) (hp : h - 1 < P.length) :
    P.take h = P.take (h - 1) ++ [P[h - 1]] := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl

theorem shift_hole {P L : List Number} {h : Nat} (h0 : 0 < h) (hh : h ≤ P.length) :
    P.take h ++ P[h - 1] :: (P.drop h ++ L) = P.take (h - 1) ++ P[h - 1] :: (P.drop (h - 1) ++ L) := by
  rw [take_pred h0 (by omega), List.drop_eq_getElem_cons (show h - 1 < P.length by omega),
    Nat.sub_add_cancel h0]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The sorted prefix `P` with `t` inserted after the elements `<= t` and before those `> t`. -/
theorem sorted_insert {P : List Number} {t : Number} {h : Nat} (hP : P.Pairwise le)
    (hA : ∀ a ∈ P.take h, le a t) (hB : ∀ b ∈ P.drop h, Number.lessThan t b = some true) :
    (P.take h ++ t :: P.drop h).Pairwise le := by
  have hP' := hP
  rw [← List.take_append_drop h P, List.pairwise_append] at hP'
  obtain ⟨h1, h2, h3⟩ := hP'
  rw [List.pairwise_append, List.pairwise_cons]
  refine ⟨h1, ⟨fun b hb => JS.Number.le_of_lessThan (hB b hb), h2⟩, ?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hA a ha
  · exact h3 a ha b hb

end JS.Verify.Lib
