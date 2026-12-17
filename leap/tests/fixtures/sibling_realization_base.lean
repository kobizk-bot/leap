module

@[expose] public section

def siblingFixtureDrop : Nat → List Nat → List Nat
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: as => siblingFixtureDrop n as
