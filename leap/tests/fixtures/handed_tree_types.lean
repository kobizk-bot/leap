import Lean.Elab.Command

notation a " +' " b => a + b

/-- [Term] ↑n + (↑m + ↑l) : Int @ ⟨8, 28⟩-⟨8, 48⟩ @ Lean.Elab.Term.elabTypeAscription -/
#guard_msgs (substring := true) in
#info_trees in
#check fun (n m l : Nat) => (n + (m +' l) : Int)
