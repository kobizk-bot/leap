module

import all Lean.ExtraModUses
public meta import Lean.Elab.Tactic.Basic

meta def resetExtraModUses : Lean.CoreM Unit :=
  Lean.modifyEnv (Lean.PersistentEnvExtension.setState Lean.extraModUses · ⟨[], ∅⟩)

def useBeforeReset := ``List.sum
def useOnlyBeforeReset := ``Nat.pow

#eval resetExtraModUses

def useAfterReset := ``List.sum
