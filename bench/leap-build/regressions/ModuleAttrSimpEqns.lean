module

@[expose] public section

-- Realizing equation theorems via `attribute [simp]` in an `@[expose] public section`
-- creates a private `_sparseCasesOn` auxiliary inside the realization; it and the
-- equation theorems that depend on it must be committed into the environment immediately.
inductive Item where
  | tag (s : String)
  | num (n : Int)

def isTag : Item → Bool
  | .tag _ => true
  | _ => false

attribute [simp] isTag.eq_1 isTag.eq_2

theorem check_simp (x : Item) (h : ∀ s, x ≠ .tag s) : isTag x = false := by
  simp

def isTag2 : Item → Bool
  | .tag _ => true
  | _ => false

attribute [simp] isTag2.eq_1

theorem check_eq2_survives (x : Item) (h : ∀ s, x ≠ .tag s) : isTag2 x = false := by
  exact isTag2.eq_2 x h

def isTag3 : Item → Bool
  | .tag _ => true
  | _ => false

theorem check_backtrack_realization : True := by
  try (have := isTag3.eq_2; fail)
  trivial

theorem check_eq2_after_backtrack (x : Item) (h : ∀ s, x ≠ .tag s) : isTag3 x = false := by
  exact isTag3.eq_2 x h
