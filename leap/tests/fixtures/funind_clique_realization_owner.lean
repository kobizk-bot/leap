/-! A mutual clique's functional induction principles, and a structurally recursive function's `eq_def`, are realized
for the clique's first function, as Lean's `projectMutualInduct`, `deriveInductionStructural`,
`unpackMutualInduction` and `mkUnfoldEq` do. -/

mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
termination_by structural n => n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
termination_by structural n => n
end

#check @isEven.induct_unfolding
#check @isOdd.induct

def test_sorry : False := sorry

mutual
def bar (fixed : Nat) (varying : Nat) : Nat := foo (varying + fixed) fixed
decreasing_by exact test_sorry.elim
def foo (varying : Nat) (fixed := varying) : Nat := bar fixed (varying + fixed)
decreasing_by exact test_sorry.elim
end

#check @foo.induct
#check @bar.induct
