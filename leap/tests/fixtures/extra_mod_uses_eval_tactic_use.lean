module

public import CompPoly.Data.Bytes.Bias

public section

/-! A well-founded definition's `decreasing_by` runs Lean code that elaborates `List.sizeOf_lt_of_mem` through
`evalTactic`: the module records its extra module use of the lemma's module, as stock does (Strata's
`EliminateExceptions`). -/

inductive EvalTacticTree where
  | node : Nat → List EvalTacticTree → EvalTacticTree

private def EvalTacticTree.total : EvalTacticTree → Nat
  | .node n ts => n + (ts.attach.map fun ⟨t, _⟩ => t.total).sum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals (try term_by_mem_fixture)
  all_goals (try (simp_all; omega))

private theorem evalTacticTree_leaf : EvalTacticTree.total (.node 3 []) = 3 := by
  simp [EvalTacticTree.total]
