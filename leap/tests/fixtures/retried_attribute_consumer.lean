module
public import CompPoly.Bivariate.Bytes
public section

@[retried_sync] theorem retriedTagged : True := trivial

theorem retriedTaggedUse : retriedAttrProp := retriedTagged.retried

@[retried_sync] theorem retriedTaggedLemma : True := trivial

theorem retriedTaggedLemmaUse : retriedAttrProp := retriedTaggedLemma.retried

@[retried_sync] theorem retriedTaggedTactic (p : Prop) (h : p) : p ∧ True := by
  constructor
  · exact h
  · trivial

theorem retriedTaggedTacticUse : retriedAttrProp := retriedTaggedTactic.retried
