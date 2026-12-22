set_option maxRecDepth 20000

noncomputable def slow : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ r => r) 3000
def costly (_ : Nat) : Nat := Nat.pow 2 4294967296
def passNat (x : Nat) := x
noncomputable def inspect (x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun n _ => n) x
noncomputable def outer (x : Nat) :=
  inspect (passNat (passNat (passNat (passNat (passNat (costly x))))))

/-- After an expensive argument comparison, the next pair can agree without evaluating the power. -/
theorem probeAfterMiss : outer slow = outer 0 := rfl

macro "longSpine " x:term : term => do
  let mut t := x
  for _ in [:2100] do
    t ← `(Nat.succ $t)
  return t

noncomputable def selectNat (b : Bool) (big extra x : Nat) : Nat :=
  (fun _ _ : Nat => Bool.rec (motive := fun _ => Nat) (inspect x) x b) big extra

/-- The same head can reappear with arguments that are cheap to compare. -/
theorem probeRepeatedHead :
    selectNat true (longSpine 0) 0 (selectNat false 0 0 (costly slow)) =
    selectNat true (longSpine 1) 1 (selectNat false 0 0 (costly 0)) := rfl
