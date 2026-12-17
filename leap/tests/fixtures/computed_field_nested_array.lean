/-! A computed field of a nested inductive whose value folds the field over an `Array` of the inductive, as
Metalean's `FExpr.data` does. -/

inductive T where
  | leaf (n : Nat)
  | node (n : Nat) (xs : Array T)
  | app (f a : T)
with
  @[computed_field] size : T → Nat
    | .leaf n => n
    | .node n xs => xs.foldl (fun d x => d + x.size) n
    | .app f a => f.size + a.size

#eval (T.node 1 #[.leaf 2, .app (.leaf 3) (.leaf 4)]).size
