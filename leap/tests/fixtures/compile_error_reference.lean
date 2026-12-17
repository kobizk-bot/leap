/-! A definition's compiler errors are logged at the reference Lean compiles it at, its declaration name
(`addNonRec`'s `withRef preDef.ref`), though our build compiles the command's definitions after it. -/

noncomputable def bla1 : Nat := Classical.choice ⟨0⟩

/--
@ +1:4...12
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'bla1', which is 'noncomputable'
-/
#guard_msgs (positions := true) in
def usesBla1 : Nat := bla1 + 1
