import CompPoly.Data.Bytes.Bias

#check @downList.induct
#check @downNat.induct_unfolding

#check @instBEqBranchTag.beq_spec
example : (BranchTag.left 1 == .right) = false := by simp only [reduceBEq]
