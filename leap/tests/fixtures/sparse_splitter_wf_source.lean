module

/-! A function by well-founded recursion over a match with an equation hypothesis and an overlapping catch-all, not
exposed (Strata's `Lambda.LExpr.eql`). -/

public section

inductive FixtureExpr where
  | const (n : Nat)
  | abs (body : FixtureExpr)
  | app (f a : FixtureExpr)
  | op (name : String)

def fixtureEql (e1 e2 : FixtureExpr) : Option Bool :=
  match _he : e1, e2 with
  | .const c1, .const c2 => some (c1 == c2)
  | .abs b1, .abs b2 => fixtureEql b1 b2
  | .const _, .abs _ => some false
  | .abs _, .const _ => some false
  | _, _ => none
termination_by sizeOf e1

end
