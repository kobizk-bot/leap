import Layered.Check.Transaction
import Layered.Check.FootprintConsistent
import Layered.Check.ParseSoundness
import Layered.Stateful.DagNonVacuous
import LeapRefinement
import KernelModel
import ReleaseAudit.Check

/-! Exact contracts of the named refinement results used in the release description. -/

namespace Layered.Check

open scoped ReleaseAudit

section

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

#audit_export nested_transaction_trace :
    ∀ {threads : core.num.nonzero.NonZero Usize core.num.niche_types.NonZeroUsizeInner}
    {i0 i1 i2 i3 i4 i5 i6 i7 : parse.Input} {cp cq : parse.transaction.Checkpoint} {kn0 kn : nbe.Known},
    auditArg% hnew (parse.Input.new threads = Result.ok i0) → auditArg% hkn0 (nbe.Known.new i0.env i0.context = Result.ok kn0) →
    auditArg% hc1 (parse.transaction.Input.checkpoint i0 = Result.ok (.Ok cp, i1)) → auditArg% hb1 (BuilderRun i1 i2) →
    auditArg% hc2 (parse.transaction.Input.checkpoint i2 = Result.ok (.Ok cq, i3)) → auditArg% hb2 (BuilderRun i3 i4) →
    auditArg% hcm (parse.transaction.Input.commit_checkpoint i4 cq = Result.ok (.Ok (), i5)) → auditArg% hb3 (BuilderRun i5 i6) →
    auditArg% hrb (parse.transaction.Input.rollback i6 cp = Result.ok (.Ok (), i7)) →
    auditArg% hkn (nbe.Known.new i1.env synthetic.Context.LIVE = Result.ok kn) →
    staticWorld i7.t i7.env synthetic.Context.LIVE kn = staticWorld i1.t i1.env synthetic.Context.LIVE kn ∧
      nbe.Known.new i7.env synthetic.Context.LIVE = Result.ok kn ∧
      EnvOK i7.t i7.env synthetic.Context.LIVE (fun _ => none) ∧ NameTablesOK i7.env ∧
      StoreOK i7.t.u.levels i7.t.scope ∧ LevelArenaWF i7.t.u.levels ∧ InstOK i7.t ∧
      EnvJournaled i7.env List.nil ∧ i7.transaction = none ∧ i7.transaction_failed = false ∧
      i7.jobs.val = []

end

section

open CategoryTheory
open Aeneas Aeneas.Std Kernel
open Metalean Metalean.Checker.Value
open Leap.EndStatement hiding World
open Layered.Nbe

#audit_export footprint_relative_soundness_and_consistency :
    ∀ {S₀ S₁ : RawState} {seed : SeedData S₀}
    (tr : RawOpTrace S₀ S₁)
    (Keep : Occurrence → Bool)
    (seed' : RestrictedSeed seed Keep)
    (hClosed : PreErasureClosed tr Keep),
    auditArg% m₀ (Env.Model.{0} seed'.E₀') →
    auditArg% hSupp (PreModeledOn (footprint_structural_restriction tr Keep seed' hClosed).pre') →
    let R := footprint_structural_restriction tr Keep seed' hClosed
    ∃ m' : Env.Model.{0} R.E',
      R.E'.Con ∧
      (¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.falseTy) ∧
      (∀ ηF : Head R.ζ' (.inductive False.sig),
        ¬ ∃ e : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e : Expr.false ηF) ∧
      (∀ {ℓ : Nat} {e' T' : Expr R.ζ' ℓ 0}, R.E'[.nil] ⊢ e' : T' →
        ∀ ls : Fin ℓ → Level 0, m'.atoms[![]]⟦e'{ls}⟧ ∈ m'.atoms[![]]⟦T'{ls}⟧) ∧
      (∀ (H : ArithHeads R.ζ'), H.Valid R.E' →
        ∀ (φ : ArithFormula H 0), (∀ m : Env.Model.{0} R.E', φ.Sound m.atoms) →
        (∃ e' : Expr R.ζ' 0 0, R.E'[.nil] ⊢ e' : φ.toExpr) → φ.holds ![])

end

end Layered.Check

namespace Leap.EndStatement

open scoped ReleaseAudit

open Metalean CategoryTheory

#audit_export Layered.Check.kernel_consistent :
  ∀ {p : RustPrefix} {J : Selection p} {D : WorldFamily p J}
    (_hD : FamilyOK D)
    (h : HistoryCut) (hh : requiredCompletedCuts J h)
    (S : Support) (ext : Extend S)
    (m₀ : Env.Model.{0} (D.diagram.world h (D.coversReq h hh)).seedEnv)
    (_hm : Nonempty (Σ m, ModeledPrefix (@S) (@ext) m₀ (D.diagram.world h (D.coversReq h hh)).aboveSeed m)),
    (D.diagram.world h (D.coversReq h hh)).E.Con ∧
    ¬ ∃ e : Expr (D.diagram.world h (D.coversReq h hh)).ζ 0 0,
      (D.diagram.world h (D.coversReq h hh)).E[.nil] ⊢ e : Expr.falseTy

end Leap.EndStatement

namespace Layered.Stateful

open scoped ReleaseAudit
open Leap.EndStatement

#audit_export two_process_commit_import_witness :
  ∀ (b : Leap.Statement.BuildIdentity), auditArg% host (Leap.Statement.StdLibAndImagePremises b) →
    TwoProcessCommitImportWitness b

end Layered.Stateful

#audit_contracts "audit/contracts/expected.tsv"
