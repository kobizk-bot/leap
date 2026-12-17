def referenceIdentity : IO Bool := do
  let a ← IO.mkRef 0
  let b ← IO.mkRef 0
  return (← a.ptrEq a) && !(← a.ptrEq b)

/-- info: true -/
#guard_msgs in #eval referenceIdentity
