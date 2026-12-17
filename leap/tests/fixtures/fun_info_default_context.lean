module

public meta import Lean.Meta.FunInfo
public section

open Lean Meta

def funInfoProbe {β : Type} [LT β] [DecidableLT β] (a : β) : β := a

meta def funInfoProbeDec : MetaM (List Bool) := do
  let p : Config → ConstantInfo → CoreM Bool := fun _ i => return i.name != ``DecidableLT
  let info ← withCanUnfoldPred p <| withTransparency .all <| getFunInfo (mkConst ``funInfoProbe)
  let info2 ← getFunInfo (mkConst ``funInfoProbe)
  return (info.paramInfo.map (·.isDecInst)).toList ++ (info2.paramInfo.map (·.isDecInst)).toList

/-- info: [false, false, true, false, false, false, true, false] -/
#guard_msgs in
run_meta do logInfo m!"{← funInfoProbeDec}"
