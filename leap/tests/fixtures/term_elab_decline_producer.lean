module
public meta import Lean.Elab.Term
public section

open Lean Elab Term

/-! An elaborator that declines after elaborating a subterm leaves none of the subterm's work to the next one: neither
an instance problem it left pending nor the error it logged for one that failed (Mathlib's `{x ∈ s | p}` elaborator
elaborates `s` before it declines a set). -/

class Pick (α : Type) where
  value : α

instance : Pick Nat := ⟨1⟩

class Missing (α : Type) where
  value : α

syntax (name := declineAfter) "declineAfter!" term : term

@[term_elab declineAfter] meta def elabDeclineFallback : TermElab := fun _ _ =>
  return mkNatLit 0

@[term_elab declineAfter] meta def elabDeclineAfter : TermElab := fun stx _ => do
  let _ ← elabTerm stx[1] none
  throwUnsupportedSyntax
