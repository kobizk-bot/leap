import Lean.Elab.Tactic.BuiltinTactic
import Lean.Meta.CongrTheorems
import Lean.Meta.Tactic.FunIndInfo

open Lean Meta Elab Tactic

def base (n : Nat) := n

/-- Realize a theorem whose name is not reserved, with an entry in each extension keyed by declarations. -/
elab "realizeEntry" : tactic => do
  let n := `base.entry
  realizeConst ``base n do
    addDecl <| .thmDecl { name := n, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
    modifyEnv (congrKindsExt.insert · n #[.eq])
    setFunIndInfo { funName := ``base, funIndName := n, levelMask := #[], params := #[] }
  unless (congrKindsExt.find? (← getEnv) n).isSome do throwError "no congruence entry on the proof's branch"
  unless (← getFunIndInfoForInduct? n).isSome do throwError "no induction entry on the proof's branch"
