theorem split_after_by_cases_pos (p : Prop) (b : Bool) (h : b = true → True) :
    (if b = true then True else True) := by
  by_cases hp : p
  case neg =>
    split
    case isFalse => trivial
    case isTrue => trivial
  split
  case isFalse => trivial
  case isTrue => exact h ‹b = true›

theorem refine_tags_after_by_cases (p : Prop) : True ∧ True := by
  by_cases hp : p
  case neg =>
    refine ⟨?_, ?_⟩
    case refine_2 => trivial
    case refine_1 => trivial
  refine ⟨?_, ?_⟩
  case refine_2 => trivial
  case refine_1 => trivial

theorem match_tags_after_by_cases (p : Prop) (b : Bool) : True := by
  by_cases hp : p
  case neg => trivial
  match b with
  | true => _
  | false => _
  case match_2 => trivial
  case match_1 => trivial

theorem calc_step_tag_after_by_cases (p : Prop) (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by
  by_cases hp : p
  case neg => exact h1.trans h2
  calc a = b := h1;
  case calc.step => exact h2

def pairSum (left right : Nat) : Nat := left + right

theorem conv_congr_tag_after_by_cases (p : Prop) (x y : Nat) (h : x = y) :
    pairSum x x = pairSum y y := by
  by_cases hp : p
  case neg => rw [h]
  conv =>
    lhs
    congr
    case right => rw [h]
    case left => rw [h]
