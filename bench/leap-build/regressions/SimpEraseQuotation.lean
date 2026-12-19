import Init

namespace QuotedResolve
def wrap (n : Nat) : Nat := 0 + n
@[simp] theorem unwrap (n : Nat) : wrap n = n := Nat.zero_add n
@[simp] def step : Nat → Nat
  | 0 => 1
  | n + 1 => n
end QuotedResolve

macro "quotedAdd" : tactic => `(tactic| simp only [QuotedResolve.unwrap])
macro "quotedErase" : tactic => `(tactic| simp [-QuotedResolve.unwrap])
macro "quotedDelta" : tactic => `(tactic| delta QuotedResolve.wrap)
macro "splicedErase" : tactic => do
  let rule := Lean.mkIdent ``QuotedResolve.unwrap
  `(tactic| simp [- $rule:ident])

example (n : Nat) : QuotedResolve.wrap n = n := by quotedAdd

example (P : Nat → Prop) (n : Nat) (h : P (QuotedResolve.wrap n)) :
    P (QuotedResolve.wrap (n + 0)) := by
  simp [-QuotedResolve.unwrap]
  exact h

example (P : Nat → Prop) (n : Nat) (h : P (QuotedResolve.wrap n)) :
    P (QuotedResolve.wrap (n + 0)) := by
  splicedErase
  exact h

example (P : Nat → Prop) (n : Nat) (h : P (QuotedResolve.wrap n)) :
    P (QuotedResolve.wrap (n + 0)) := by
  quotedErase
  exact h

example (n : Nat) : QuotedResolve.wrap n = 0 + n := by
  quotedDelta
  rfl

-- Reserved equation theorem realized via `simp [-...]`.
example (P : Nat → Prop) (h : P (QuotedResolve.step 0)) :
    P (QuotedResolve.step (0 + 0)) := by
  simp [-QuotedResolve.step.eq_1]
  exact h

-- Reserved equation theorem realized via `attribute [simp]` (`realizeGlobalConstWithInfos`).
def stepAttr : Nat → Nat
  | 0 => 1
  | n + 1 => n

attribute [simp] stepAttr.eq_1

example : stepAttr 0 = 1 := by simp

