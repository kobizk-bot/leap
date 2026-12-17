module
public meta import Lean.Elab.Command
public section

/-! A file that switches `Elab.async` on itself, as builds already run: Lean then runs the linters of each command
in a task outside the native elaborator's frames, and their Lean code calls back into it. -/

set_option Elab.async true

def asyncOptionF (n : Nat) : Nat := n + 1

theorem asyncOptionF_pos (n : Nat) : 0 < asyncOptionF n := by
  unfold asyncOptionF; exact Nat.succ_pos n

example : asyncOptionF 1 = 2 := rfl

def asyncSharedInput : Array Nat := #[1, 2, 3]

theorem asyncSharedInput_size : asyncSharedInput.size = 3 := by decide

theorem asyncSharedInput_get : asyncSharedInput[0]! = 1 := by decide

set_option Elab.async false in
theorem asyncOptionF_one : asyncOptionF 1 = 2 := by decide

instance asyncOptionInst : Inhabited Nat := ⟨asyncOptionF 0⟩
