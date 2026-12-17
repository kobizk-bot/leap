module

public import CompPoly.Bivariate.Bytes
import all CompPoly.Bivariate.Bytes

/-! The overlapping match's equations and splitter realized here, by a private theorem after `cases` and again by a
later public one (Strata's `ObligationExtractionProps`): stock records the splitter's sparse `casesOn` reducible
here. -/

private theorem fixtureStep_not_lemma (p : Nat × Nat) (d : FixtureDecl) (h : ∀ n, d ≠ .lemma n) :
    (fixtureStep p d).toOption.isSome := by
  cases d
  case lemma n => exact absurd rfl (h n)
  all_goals simp only [fixtureStep, bind, Except.bind, pure, Except.pure, Except.toOption, Option.isSome]


/-- A later public theorem splitting the same match again. -/
public theorem fixtureStep_ne (p : Nat × Nat) (d : FixtureDecl) : fixtureStep p d ≠ .error "never" := by
  unfold fixtureStep
  split <;> (try split) <;> simp [bind, Except.bind, pure, Except.pure]
