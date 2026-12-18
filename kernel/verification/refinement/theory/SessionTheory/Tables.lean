module

public import SessionTheory.DiscoverRun
public import SessionTheory.World
public import SessionTheory.Transport
public import SessionTheory.Prefixes

/-!
# Identity-prefix lemma for inductive block decorations
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement

@[simp] theorem indBlockDecor_map_refl {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (d : IndBlockDecor E η) :
    d.map (Env.Prefix.refl (E := E)) = d := by
  cases d
  simp only [IndBlockDecor.map]
  congr 1
  funext s c
  exact (Ctx.functor _ _ _).map_id_apply _ _

end Leap.SessionTheory
