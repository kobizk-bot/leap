import Aeneas

open Lean Elab Command

axiom value {α : Type} : (α → Nat) → Nat
axiom value_eq {α : Type} (x : α) (f : α → Nat) : value f = f x

-- Matching the rewrite rule determines the type of the postponed constructor.
-- Its nested proof must still be visible to linters after restoring the context.
#eval (addLinter { name := `nestedProof, run := fun stx => do
  unless stx.isOfKind ``Lean.Parser.Command.declaration do return
  for tree in ← getInfoTrees do
    let nodes := tree.deepestNodes fun _ i _ => do
      let .ofTacticInfo ti := i | none
      guard (ti.stx.isOfKind ``Lean.Parser.Tactic.grind)
    if !nodes.isEmpty then return
  throwError "missing nested tactic" } : IO Unit)

theorem bound (b : Nat) (hb : b < 3) : value (fun i : Fin 3 => i.val) < 3 := by
  rememberContext rw [value_eq ⟨b, by grind⟩]
  resumeContext
  exact hb
