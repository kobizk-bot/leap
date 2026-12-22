set_option maxRecDepth 20000
def passNat (x : Nat) := x
noncomputable def inspect (x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun n _ => n) x
def kFun (f : Nat → Nat) := f (Nat.pow 2 4294967296)
macro "chain " x:term : term => do
  let mut t := x
  for _ in [:2100] do
    t ← `(passNat $t)
  return t
def left := chain (kFun (fun x => (fun y : Nat => y) x))
def right := chain (kFun (fun x => x))
theorem tailEq : inspect left = inspect right := rfl
