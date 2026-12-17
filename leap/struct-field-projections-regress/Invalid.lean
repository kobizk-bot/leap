module
public import Mathlib.Data.ENat.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.NatInt
@[expose] public section
namespace LeapStructFieldProjections

def zeros : Submodule Nat Nat where
  carrier := {x | x = 0}
  add_mem' := by
    intro a b ha hb
    simp_all
  zero_mem' := by
    exact True.intro
  smul_mem' := by
    intro a b hb
    simp_all

end LeapStructFieldProjections
end
