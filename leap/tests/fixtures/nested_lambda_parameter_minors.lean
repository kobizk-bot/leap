/-! A nested occurrence whose container's parameter is a lambda over the block's parameter, as Strata's `ReflTransTrace (StepCFGStateE … (fun ρ c σ' evs => EvalCmdViewE S π …))`: its auxiliary's minor premises are the container's constructors', named and kinded as theirs, and the next auxiliary's (`Box.mk`, an implicit field) are its own. -/

/-- A container over a relation, as `ReflTransTrace`: `refl`'s binder is explicit. -/
inductive Star {A : Type} (r : A → A → Prop) : A → A → Prop where
  | refl : ∀ x, Star r x x
  | step : ∀ x y z, r x y → Star r y z → Star r x z

/-- A container whose constructor's field is implicit. -/
inductive Box (α : Prop) : Prop where
  | mk {val : α} : Box α

inductive Ev (n : Nat) : Nat → Nat → Prop where
  | run {a b} : Star (fun x y => Ev n (x + n) y) a b → Ev n a b
  | boxed {a b} : Box (Ev n 0 0) → Ev n a b

theorem Ev.holds {n a b} (h : Ev n a b) : True :=
  Ev.rec (motive_1 := fun _ _ _ => True) (motive_2 := fun _ _ _ => True) (motive_3 := fun _ => True)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ => trivial) h
