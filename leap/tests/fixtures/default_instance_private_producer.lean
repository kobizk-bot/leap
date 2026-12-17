module

public structure CustomMulT where
  x : Nat

@[default_instance]
public instance instHMulNatCustom : HMul Nat CustomMulT CustomMulT where
  hMul a b := { x := a + b.x }
