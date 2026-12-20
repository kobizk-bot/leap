import CompPoly.Data.Bytes.Bias
import Lean.Elab.Command
import Lean.Meta.MethodSpecs
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.MethodSpecs

#check @instBEqBranchTag.beq_spec
example : (BranchTag.left 1 == .right) = false := by simp only [reduceBEq]

#check @instOrdZBranchTag.compare_spec
example : compare (ZBranchTag.left 1) .right = .lt := by simp only [reduceOrd]

open Lean Elab Command Meta in
run_cmd liftTermElabM do
  for (inst, op, expected) in [
    (``instBEqBranchTag, "beq", ``instBEqBranchTag.beq_spec),
    (``instBEqZBranchTag, "beq", ``instBEqZBranchTag.beq_spec),
    (``instOrdZBranchTag, "compare", ``instOrdZBranchTag.compare_spec),
  ] do
    let some thm ← Lean.getMethodSpecTheorem inst op
      | throwError "Lean.getMethodSpecTheorem missed {inst} ({op})"
    unless thm == expected do
      throwError "unexpected spec theorem for {inst}: got {thm}, expected {expected}"
