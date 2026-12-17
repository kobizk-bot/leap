module

import all Lean.ExtraModUses
meta import Lean.CoreM

/-! Native code that Lean code calls runs in the caller's exporting view: `grind`'s attribute preprocesses a theorem
`withoutExporting`, so the simp lemma it uses (`Nat.succ_eq_add_one`) is a private dependency. -/

open Lean in
meta def dumpExtraModUses : CoreM Unit := do
  let es := (extraModUses.getState (← getEnv)).toList.map fun e => s!"{e.module} {e.isExported} {e.isMeta}"
  for e in es.toArray.qsort (· < ·) do
    IO.println e

@[expose] public section

def succProbe (n : Nat) : Nat := n

@[grind =] theorem succProbe_succ (n : Nat) : succProbe (Nat.succ n) = Nat.succ (succProbe n) := rfl

end

/--
info: Init.Coe false false
Init.Data.List.Basic false false
Init.Data.Nat.Basic false false
Init.Data.ToString.Macro false false
Init.Grind.Attr false false
Init.Notation false false
Init.Notation true false
-/
#guard_msgs in
#eval dumpExtraModUses
