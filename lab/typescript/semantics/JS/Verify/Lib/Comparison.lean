import JS.Verify.Lib.Shallow

namespace JS.Verify.Lib

open JS JS.Shallow

@[simp, ts_simp] theorem lt_true {a b : Number} :
    lt a b = true ↔ Number.lessThan a b = some true := by simp [lt]

@[simp, ts_simp] theorem gt_true {a b : Number} :
    gt a b = true ↔ Number.lessThan b a = some true := by simp [gt]

@[simp, ts_simp] theorem le_true {a b : Number} :
    Shallow.le a b = true ↔ le a b := by simp [Shallow.le, le]

@[simp, ts_simp] theorem ge_true {a b : Number} :
    ge a b = true ↔ le b a := by simp [ge, le]

@[grind →] theorem lt_of_lt_of_le {a b c : Number} (h₁ : lt a b = true) (h₂ : le b c) :
    lt a c = true := lt_true.mpr (Number.lessThan_of_lt_of_le (lt_true.mp h₁) h₂)

@[grind →] theorem lt_of_le_of_lt {a b c : Number} (h₁ : le a b) (h₂ : lt b c = true) :
    lt a c = true := lt_true.mpr (Number.lessThan_of_le_of_lt h₁ (lt_true.mp h₂))

@[grind →] theorem equal_false_of_lt {x y : Number} (h : lt x y = true) : Number.equal x y = false :=
  (Number.not_equal_of_lt (lt_true.mp h)).1

@[grind →] theorem equal_false_of_gt {x y : Number} (h : lt y x = true) : Number.equal x y = false :=
  (Number.not_equal_of_lt (lt_true.mp h)).2

@[grind →] theorem lt_of_not_lt_of_ne {x t : Number} (hx : x.isNaN = false) (ht : t.isNaN = false)
    (h : lt t x = false) (he : Number.equal x t = false) : lt x t = true := by
  apply lt_true.mpr
  exact Number.lt_of_not_lt_of_not_equal ht hx (by simpa [lt] using h) he

@[grind →] theorem le_of_not_lt {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : lt a b = false) : le b a :=
  Number.lessThan_false_of_not_true ha hb (by simpa [lt] using h)

@[grind →] theorem le_of_lt {a b : Number} (h : lt a b = true) : le a b :=
  Number.le_of_lessThan (lt_true.mp h)

@[grind →] theorem le_of_not_gt {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false)
    (h : gt a b = false) : le a b :=
  Number.lessThan_false_of_not_true hb ha (by simpa [gt] using h)

@[grind →] theorem le_of_gt {a b : Number} (h : gt a b = true) : le b a :=
  Number.le_of_lessThan (gt_true.mp h)

@[grind →] theorem not_gt_of_le {a b : Number} (h : le a b) : gt a b = false := by
  simp [gt, le] at *
  simp [h]

theorem lt_or_le {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    Number.lessThan a b = some true ∨ Number.lessThan a b = some false := by
  obtain ⟨v, hv⟩ := Number.lessThan_defined ha hb
  cases v <;> simp [hv]

end JS.Verify.Lib
