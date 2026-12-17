module
public section

/-! `deriving Ord` through its linear construction: Lean's handler makes the matcher `mkCasesOnSameCtor` registers
(`Match.addMatcherInfo` on an asynchronous extension), next to the one the native `BEq` handler makes. -/

set_option deriving.ord.linear_construction_threshold 0

inductive DerivedColor where
  | red
  | green (n : Nat)
  | blue (s : String)
  deriving BEq, Ord

inductive DerivedTree where
  | leaf (s : String)
  | node (xs : Array DerivedTree)
  deriving BEq, Ord
