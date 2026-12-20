import Layered.Check.InductiveBridge
import Layered.Check.QuoteMotive
import Layered.Check.VerifierRowReads

/-! Metalean interpretations of operands recovered from native verifier rows. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement (LocalContext ExprDenotes liftFree termCell)
open Leap.Refinement.Terms Layered.Nbe

namespace Layered.Check

variable {L : LogicalWorld} {K : HeadRuleSet L.ζ} {n m : Nat}
  {Ξ : Leap.EndStatement.LocalContext L.ζ L.ps.length n m} {φ : U32 → Option (Var n)}

theorem verifier_app_operand {v f : U32} {fn arg : RawTerm} {V : Expr L.ζ L.ps.length n}
    (value : RawTermDenotes L.nodes v (.app fn arg)) (operand : RawTermDenotes L.nodes f arg)
    (den : ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v V)
    (proj : ExprProjTeleOK L.E L.B L.nodes v V) :
    ∃ F A, V = .app F A ∧ ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ f A ∧
      ExprProjTeleOK L.E L.B L.nodes f A := by
  cases value with
  | app node _ read =>
    obtain ⟨F,A,rfl,_,da⟩ := exprDenotes_app_inv node den
    cases proj with
    | app np _ pa =>
      rw [node] at np
      cases np
      exact ⟨F,A,rfl,exprDenotes_rawTerm_eq read operand da pa⟩
    | _ => simp_all

/-- For a row under a lambda, retain its domain and close the selected operand with that binder. -/
theorem verifier_lam_operand {v domain f wrapped : U32} {rd fn arg : RawTerm} {V : Expr L.ζ L.ps.length n}
    (value : RawTermDenotes L.nodes v (.lam rd (.app fn arg)))
    (dom : RawTermDenotes L.nodes domain rd) (operand : RawTermDenotes L.nodes f arg)
    (built : L.nodes wrapped.val = some (.Lam domain f))
    (den : ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v V)
    (proj : ExprProjTeleOK L.E L.B L.nodes v V) :
    ∃ D F A, V = .lam D (.app F A) ∧
      ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ wrapped (.lam D A) ∧
      ExprProjTeleOK L.E L.B L.nodes wrapped (.lam D A) := by
  cases value with
  | lam node dom₀ body =>
    cases den with
    | lam nd dd db =>
      rw [node] at nd
      cases nd
      cases proj with
      | lam np pd pb =>
        rw [node] at np
        cases np
        obtain ⟨dd',pd'⟩ := exprDenotes_rawTerm_eq dom₀ dom dd pd
        obtain ⟨_,_,rfl,da,pa⟩ := verifier_app_operand (L := L) body operand db pb
        exact ⟨_,_,_,rfl,.lam built dd' da,.lam built pd' pa⟩
      | _ => simp_all
    | _ => simp_all

section
variable {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
  {out : scope_backend.Storage}
  (hw : TermStoreWF t.scope) (envOK : EnvOK t ev ctx rows)
  (growth : TermArenasExtend t.scope out) (nodes : L.nodes = Leap.EndStatement.termCell out)

include hw envOK growth nodes

theorem bitwise_function_reading {op bitwise f : U32}
    (call : native.bitwise_function t ev op bitwise = Result.ok (some f)) :
    ∃ d v hints, rows op = some d ∧ d.kind = .Definition v hints ∧
      ∀ V, ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v V →
        ExprProjTeleOK L.E L.B L.nodes v V →
        ∃ F A, V = .app F A ∧ ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ f A ∧
          ExprProjTeleOK L.E L.B L.nodes f A := by
  obtain ⟨d,v,hints,_,_,found,kind,body,arg⟩ := bitwise_function_terms hw envOK call
  refine ⟨d,v,hints,found,kind,fun _ den proj => ?_⟩
  exact verifier_app_operand (nodes.symm ▸ RawTermDenotes.mono growth.cells body)
    (nodes.symm ▸ RawTermDenotes.mono growth.cells arg) den proj

theorem fix_functional_reading {op f : U32} (call : native.fix_functional t ev op false = Result.ok (some (none, f))) :
    ∃ d v hints, rows op = some d ∧ d.kind = .Definition v hints ∧
      ∀ V, ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v V →
        ExprProjTeleOK L.E L.B L.nodes v V →
        ∃ F A, V = .app F A ∧ ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ f A ∧
          ExprProjTeleOK L.E L.B L.nodes f A := by
  obtain ⟨d,v,hints,_,_,found,kind,arg,arm⟩ := fix_functional_terms hw envOK call
  rcases arm with ⟨_,_,body⟩ | ⟨impossible,_⟩
  · refine ⟨d,v,hints,found,kind,fun _ den proj => ?_⟩
    exact verifier_app_operand (nodes.symm ▸ RawTermDenotes.mono growth.cells body)
      (nodes.symm ▸ RawTermDenotes.mono growth.cells arg) den proj
  · contradiction

theorem fix_functional_wrapped_reading {op dom f wrapped : U32}
    (call : native.fix_functional t ev op true = Result.ok (some (some dom, f)))
    (built : L.nodes wrapped.val = some (.Lam dom f)) :
    ∃ d v hints, rows op = some d ∧ d.kind = .Definition v hints ∧
      ∀ V, ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ v V →
        ExprProjTeleOK L.E L.B L.nodes v V →
        ∃ D F A, V = .lam D (.app F A) ∧
          ExprDenotes L.E K L.B L.nodes L.srcLevels L.ps L.hnodup Ξ φ wrapped (.lam D A) ∧
          ExprProjTeleOK L.E L.B L.nodes wrapped (.lam D A) := by
  obtain ⟨d,v,hints,_,_,found,kind,arg,arm⟩ := fix_functional_terms hw envOK call
  rcases arm with ⟨impossible,_⟩ | ⟨_,dom₀,rd,same,domain,body⟩
  · contradiction
  · cases same
    refine ⟨d,v,hints,found,kind,fun _ den proj => ?_⟩
    exact verifier_lam_operand (nodes.symm ▸ RawTermDenotes.mono growth.cells body)
      (nodes.symm ▸ RawTermDenotes.mono growth.cells domain)
      (nodes.symm ▸ RawTermDenotes.mono growth.cells arg) built den proj

end
end Layered.Check
