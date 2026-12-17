module
public import CompPoly.Data.Bytes.Bias
public section

/-! The corrected declarations the attribute added after the kernel refused their first ones are the constants
importers see. -/

/-- info: 'retriedTagged.retried' depends on axioms: [retriedAttrHolds] -/
#guard_msgs in
#print axioms retriedTagged.retried

/-- info: 'retriedTaggedTactic.retried' depends on axioms: [retriedAttrHolds] -/
#guard_msgs in
#print axioms retriedTaggedTactic.retried
