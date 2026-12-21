module
prelude
public import Init.Prelude
@[expose] public section

def borrowAdd (n : Nat) : UInt8 := UInt8.ofNat (HAdd.hAdd n 7)
