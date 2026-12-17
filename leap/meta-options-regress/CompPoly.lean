module
public import CompPoly.Data.Option.Lemmas
@[expose] public section
namespace LeapOptionsFixture

theorem baseline_eq (n : Nat) : baseline n = n := by
  fun_induction baseline n <;> simp_all [baseline]

section
set_option tactic.fun_induction.unfolding false

theorem sourceScope_eq (n : Nat) : sourceScope n = n := by
  fun_induction sourceScope n <;> simp_all [sourceScope]

end

set_option tactic.fun_induction.unfolding false in
theorem commandScope_eq (n : Nat) : commandScope n = n := by
  fun_induction commandScope n <;> simp_all [commandScope]

set_option tactic.fun_induction.unfolding true in
theorem tacticScope_eq (n : Nat) : tacticScope n = n := by
  set_option tactic.fun_induction.unfolding false in
    fun_induction tacticScope n <;> simp_all [tacticScope]

theorem recovery_eq (n : Nat) : recovery n = n := by
  first
  | set_option tactic.fun_induction.unfolding false in fail "expected failure"
  | fun_induction recovery n <;> simp_all [recovery]

end LeapOptionsFixture
end
