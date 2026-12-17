module
public import CompPoly.Bivariate.Bytes
public section

/-! The module's constants of declarations the kernel refused are `addAsAxiom`'s axioms, and the theorem the kernel
checked after refusing the one of the same name is the imported module's constant. -/

/-- info: 'kernelProbeBad' depends on axioms: [kernelProbeBad] -/
#guard_msgs in
#print axioms kernelProbeBad

/-- info: 'flippedIteDef' depends on axioms: [flippedIteDef] -/
#guard_msgs in
#print axioms flippedIteDef

/-- info: 'flippedIteThm' depends on axioms: [flippedIteThm, sorryAx] -/
#guard_msgs in
#print axioms flippedIteThm

/-- info: 'flippedRetried' does not depend on any axioms -/
#guard_msgs in
#print axioms flippedRetried
