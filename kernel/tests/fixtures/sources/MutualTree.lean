axiom TreeRef : Type → Type

inductive GoalData (R C : Type) : Type
  | mk (rule : TreeRef R) (cluster : TreeRef C)

inductive ClusterData (G R : Type) : Type
  | mk (goal : TreeRef G) (rule : TreeRef R)

inductive RuleData (G C : Type) : Type
  | mk (goal : TreeRef G) (cluster : TreeRef C)

mutual
  unsafe inductive GoalUnsafe : Type
    | mk (d : GoalData RuleUnsafe ClusterUnsafe)
  unsafe inductive ClusterUnsafe : Type
    | mk (d : ClusterData GoalUnsafe RuleUnsafe)
  unsafe inductive RuleUnsafe : Type
    | mk (d : RuleData GoalUnsafe ClusterUnsafe)
end
