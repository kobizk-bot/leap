import Init

namespace SharedProof

def shifted (n : Nat) := n + 1

@[simp] theorem target (n : Nat) : shifted n = n + 1 := rfl
theorem dependent (n : Nat) : shifted n = n.succ := by simp
theorem cast_eq (n : Nat) : cast (show Nat = Nat from by rfl) n = n := by rfl
theorem use_cast (n : Nat) : shifted n = n + 1 := by rw [← cast_eq n] ; exact target _
theorem recursive : (n : Nat) → n + 0 = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (recursive n)
theorem after_recursion (n : Nat) : n + 0 = n := recursive n

#check dependent

theorem use_binder (h : True) : True := by exact h
theorem ignore_binder (h : True) : True := by trivial
theorem proof_log : True := by
  trace "from the proof"
  trivial

#check proof_log

theorem local_open (p : Prop) : ¬¬p → p := by
  intro h
  open Classical in
    exact byContradiction h

theorem with_helper (p : Prop) (h : p) : p := prove h
where
  prove (h : p) : p := h

theorem use_helper (p : Prop) (h : p) : p := with_helper.prove p h

@[simp] theorem lex_empty [BEq α] {lt : α → α → Bool} {xs : Array α} : xs.lex #[] lt = false := by
  simp [Array.lex, Array.lex.go]

theorem lex_step [BEq α] (lt : α → α → Bool) (xs : Array α) : xs.lex #[] lt = false := by
  rw [Array.lex, Array.lex.go]
  simp
@[ext] theorem ext {x y : Id α} (h : x.run = y.run) : x = y := h

theorem nested (h : True) : True := by
  let rec go : Nat → True
    | 0 => h
    | n + 1 => go n
  exact go 3

def unpack (n : Nat) := n

theorem header_matcher (n : Nat) :
    unpack (match n with | 0 => 0 | k + 1 => k + 1) = n := by
  rw [unpack]
  cases n <;> rfl

end SharedProof
