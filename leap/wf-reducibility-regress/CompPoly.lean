module

public import Mathlib.Data.ENat.Basic

@[expose] public section
namespace LeapWfReducibilityRegress

def down (n : Nat) : Nat :=
  if h : n > 0 then down (n - 1) + 1 else 0
termination_by n
decreasing_by omega

@[semireducible] def semi (n : Nat) : Nat :=
  if h : n > 0 then semi (n - 1) + 1 else 0
termination_by n
decreasing_by omega

@[reducible] def red (n : Nat) : Nat :=
  if h : n > 0 then red (n - 1) + 1 else 0
termination_by n
decreasing_by omega

@[instance_reducible] def inst (n : Nat) : Nat :=
  if h : n > 0 then inst (n - 1) + 1 else 0
termination_by n
decreasing_by omega

@[implicit_reducible] def impl (n : Nat) : Nat :=
  if h : n > 0 then impl (n - 1) + 1 else 0
termination_by n
decreasing_by omega

def structural : Nat → Nat
  | 0 => 0
  | n + 1 => structural n + 1

theorem down_zero : down 0 = 0 := by simp [down]
theorem down_two : down 2 = 2 := by simp [down]
theorem semi_two : semi 2 = 2 := by simp [semi]
theorem inst_two : inst 2 = 2 := by simp [inst]
theorem impl_two : impl 2 = 2 := by simp [impl]

end LeapWfReducibilityRegress
end
