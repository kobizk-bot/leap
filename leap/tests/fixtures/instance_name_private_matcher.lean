module
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Defs.PartialOrder
@[expose] public section

/-! `mkInstanceName` elaborates the type exporting, in a public scope, and names auxiliary declarations on the
command's generator (`_private.M.0`): the first instance's type needs a new matcher, private and out of view, so its
name is the fresh `inst`; the second reuses the first's public matcher (`Mathlib.Topology.MetricSpace.Cover`). -/

namespace Probe

class Refl {X : Type} (s : Set (X × X)) : Prop where
  ok : True

class Symm {X : Type} (s : Set (X × X)) : Prop where
  ok : True

variable {X : Type} [Preorder X] (ε : X)

instance : Refl {(x, y) : X × X | x ≤ ε → y ≤ ε} := ⟨trivial⟩
instance : Symm {(x, y) : X × X | x ≤ ε → y ≤ ε} := ⟨trivial⟩

end Probe
