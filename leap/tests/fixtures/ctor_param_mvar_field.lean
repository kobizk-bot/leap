/-! A constructor's unassigned metavariable becomes a field (`extraCtorParams`), the constructor's own parameters
excepted: a field whose type is such a parameter's metavariable keeps it, and the declaration reports what it could not
synthesize. -/

inductive Cover : (x y z : List α) -> Type u
  | done  : Cover [] [] []
  | left  : Cover x y z -> Cover (t :: x) y (t :: z)

/--
error: don't know how to synthesize implicit argument `z`
  @Linear ?_ (?_ :: ?_) ?_ (?_ :: ?_) c.left
context:
c : Cover ?_ ?_ ?_
⊢ List ?_
---
error: don't know how to synthesize implicit argument `x`
  @Linear ?_ (?_ :: ?_) ?_ (?_ :: ?_) c.left
context:
c : Cover ?_ ?_ ?_
⊢ List ?_
---
error: don't know how to synthesize implicit argument
  @Linear ?_ (?_ :: ?_) ?_ (?_ :: ?_) c.left
context:
c : Cover ?_ ?_ ?_
⊢ Type _
---
error: don't know how to synthesize implicit argument `α`
  @Cover.left ?_ ?_ ?_ ?_ ?_ c
context:
c : Cover ?_ ?_ ?_
⊢ Type _
---
error: don't know how to synthesize implicit argument
  @Linear ?_ ?_ ?_ ?_ c
context:
c : Cover ?_ ?_ ?_
⊢ Type _
-/
#guard_msgs in
set_option pp.mvars false in
inductive Linear : Cover x y z -> Prop
  | done : Linear .done
  | left : Linear c -> Linear (.left c)
