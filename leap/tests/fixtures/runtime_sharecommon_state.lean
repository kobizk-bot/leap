import Lean.Util.ShareCommon

open Lean.ShareCommon

unsafe def sharedLists : ShareCommonT IO Bool := do
  let a := [1, 2]
  let b := [0, 1].map (· + 1)
  let a ← shareCommonM a
  let b ← shareCommonM b
  return ptrAddrUnsafe a == ptrAddrUnsafe b

/-- info: true -/
#guard_msgs in #eval sharedLists.run
