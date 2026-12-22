module

import all Init.Data.Array.QSort.Basic

namespace FunIndImportedRealize

/-- Realizing a functional induction principle for an imported stock `.olean` recursive definition
whose `.induct_unfolding` is not pre-realized (`Array.qpartition.loop`), both with unfolding on
and unfolding off, and under `fun_cases`. -/
theorem qpartition_loop_size {α : Type u} (lt : α → α → Bool) (lo hi : Nat)
    (as : Vector α n) (hhi : hi < n) (pivot : α) (i k : Nat)
    (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (Array.qpartition.loop lt lo hi hhi pivot as i k).2.size = n := by
  fun_induction Array.qpartition.loop <;> rfl

theorem qpartition_loop_size_no_unfolding {α : Type u} (lt : α → α → Bool) (lo hi : Nat)
    (as : Vector α n) (hhi : hi < n) (pivot : α) (i k : Nat)
    (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (Array.qpartition.loop lt lo hi hhi pivot as i k).2.size = n := by
  set_option tactic.fun_induction.unfolding false in
  fun_induction Array.qpartition.loop <;> rfl

theorem qpartition_loop_cases {α : Type u} (lt : α → α → Bool) (lo hi : Nat)
    (as : Vector α n) (hhi : hi < n) (pivot : α) (i k : Nat)
    (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (Array.qpartition.loop lt lo hi hhi pivot as i k).2.size = n := by
  fun_cases Array.qpartition.loop <;> rfl

end FunIndImportedRealize
