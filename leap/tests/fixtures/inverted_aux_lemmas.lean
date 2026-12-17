/-! `grind norm` and `simp` add a preprocessed or inverted (`←`) statement as an auxiliary lemma (`mkAuxLemma`), Lean's
`grind` handler and the native `simp` attribute alike: they share the lemma cache, so a statement is one lemma whichever
made it (another declaration's included), and each names its new lemmas past those the other made. -/

def double (n : Nat) : Nat := n + n
def twice (n : Nat) : Nat := 2 * n
def add2 (n : Nat) : Nat := n + 2
def plus2 (n : Nat) : Nat := 2 + n

theorem double_eq (n : Nat) : double n = twice n := by unfold double twice; omega
theorem both (n : Nat) : add2 n = plus2 n ∧ add2 (n + 1) = plus2 n + 1 := by unfold add2 plus2; omega
theorem both' (n : Nat) : plus2 n = add2 n ∧ plus2 (n + 1) = add2 n + 1 := by unfold add2 plus2; omega

attribute [local grind norm ←] double_eq
attribute [local simp ←] double_eq

attribute [grind norm] both
attribute [simp ←] both
attribute [grind norm ←] both

attribute [simp] both'
attribute [grind norm ←] both'
attribute [grind norm] both'

#check @double_eq._simp_1
#check @both._simp_1
#check @both._simp_2
#check @both._simp_3
#check @both._simp_4
#check @both'._simp_1
#check @both'._simp_2

theorem by_grind (n : Nat) (h : double n = 4) : twice n = 4 := by grind
theorem by_simp (n : Nat) : twice n = double n := by simp
