-- Stock-vs-Leap regression fixture for native `proveCondEqThm` `simpIfTarget`/`splitIfTarget?`
-- (conditional match equations with string/nat literal overlaps and `ite`/`dite` conditions).

def classifyStr (s : String) : Nat :=
  match s with
  | "alpha" => 1
  | "beta" => 2
  | "gamma" => 3
  | _ => 0

theorem classifyStr_other (s : String) (h1 : s ≠ "alpha") (h2 : s ≠ "beta") (h3 : s ≠ "gamma") :
    classifyStr s = 0 := by
  simp [classifyStr, h1, h2, h3]

def pairLit (a : String) (b : Nat) : Nat :=
  match a, b with
  | "x", 0 => 10
  | "x", 1 => 20
  | "y", 0 => 30
  | _, _ => 40

theorem pairLit_fallback (a : String) (b : Nat)
    (h1 : a = "x" → b ≠ 0) (h2 : a = "x" → b ≠ 1) (h3 : a = "y" → b ≠ 0) :
    pairLit a b = 40 := by
  unfold pairLit
  split
  · exfalso; exact h1 rfl rfl
  · exfalso; exact h2 rfl rfl
  · exfalso; exact h3 rfl rfl
  · rfl

-- Dependent `dite` inside a match alternative whose conditional equation theorem must split/simplify `dite`.
def withDite (s : String) : Nat :=
  match s with
  | "a" => 1
  | t => if h : t = "b" then h.symm ▸ 2 else 3

theorem withDite_other (s : String) (h1 : s ≠ "a") (h2 : s ≠ "b") :
    withDite s = 3 := by
  simp [withDite, h1, h2]
