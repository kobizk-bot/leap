import Fixture.Dep
import Lean.Elab.Tactic.BuiltinTactic

deriving instance TypeName for String
deriving instance TypeName for Bool

def originalPrefix : Nat := 0

def fixtureBase : Nat := 1

run_meta do
  let env ← Lean.getEnv
  unless env.areRealizationsEnabledForConst `fixtureBase do
    throwError "expected a declaration-time context"
  let seen ← Lean.Meta.realizeValue `fixtureBase "prefix" do
    return (← Lean.getEnv).contains `originalPrefix
  unless seen == env.contains `originalPrefix do
    throwError "realization used the discarded declaration"

def fixtureNext (n : Nat) : Nat := n + fixtureBase

theorem fixtureNext_pos (n : Nat) : 0 < fixtureNext n := by
  simp [fixtureNext, fixtureBase]

example (unused : Nat) : fixtureNext 0 = 1 := rfl

theorem fixtureDep_eq : fixtureDep = 1 := rfl
