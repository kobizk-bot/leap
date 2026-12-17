module

public import CompPoly.Data.Bytes.Bias

public section

instance : DecidableEq (⟨Meta1⟩ : P).a :=
  show DecidableEq Meta1 from inferInstance
