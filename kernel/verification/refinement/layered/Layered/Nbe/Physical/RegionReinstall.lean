import Layered.Nbe.Physical.RegionAllocate
import Layered.Nbe.Physical.RegionEnv
import Layered.Nbe.Physical.RegionStamps
import Layered.Nbe.Physical.RegionSubst

/-! # From item installation to root remapping -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical.Region

variable {W : World} {Δ : Ctx} {old start out : nbe.Engine} {G : Ghost}
  {frame : nbe.region.RegionFrame} {xs : List Source} {plan : nbe.region.EvacPlan}
  {roots : List nbe.V} {output : alloc.vec.Vec nbe.V}

theorem install_step (snap : Snapshot W Δ old start G frame) (p : nbe.region.EvacPlan) :
  ∀ xs x e vs es ss iter idx item f ws fs ts rest H,
    CursorOK W Δ old start G xs e H vs es ss →
    Item (input old frame) p.nats.val xs x item → idx.val = xs.length →
    installOne e p.nats p.whnf_stamps p.root_refs p.evacuated_vals vs es ss
      nbe.UNUSED nbe.ROOT nbe.NONE start.env start.context iter idx item = ok (f, ws, fs, ts, rest) →
    rest = iter ∧ ∃ J, CursorOK W Δ old start G (xs ++ [x]) f J ws fs ts := by
  intro xs x en vs es ss iter idx item out ws fs ts rest H state witness position call
  cases witness with
  | @val v slot ev stuck ge stored value red =>
    apply value_step state position call
    intro dst tail y alloc
    change old.s.vals.val[v.val]? = some slot at stored
    exact allocate_value snap state ge (val := slot.val) (by simp [Rd.slotVal, stored]) value alloc
  | env _ stored subst env =>
    cases env with
    | cons kind par val => exact cons_step snap state stored subst kind par val position call
    | dense kind layout cells => exact dense_step snap state stored subst kind layout cells position call
    | pruned kind layout par cells indexed =>
      exact pruned_step snap state stored subst kind layout par cells indexed position call
  | subst ge stored keyed => exact substitution_step snap state ge stored keyed position call

theorem reinstall (snap : Snapshot W Δ old start G frame)
    (trace : Trace (input old frame) plan.nats.val [] plan.items.val xs)
    (refs : List.Forall₂ (Planned frame.vals_mark (ValueAt xs)) roots plan.root_refs.val)
    (edges : ∀ pair ∈ plan.whnf_stamps.val, Stamp frame.vals_mark (ValueAt xs) (Edge (input old frame)) pair)
    (call : nbe.region.Engine.reinstall_plan start plan = ok (output, out)) :
    ∃ H, EnginePost W G Δ start out H ∧
      List.Forall₂ (CopiedVal (EngineRd old) (EngineRd out) G H) roots output.val := by
  unfold nbe.region.Engine.reinstall_plan at call
  iterate 3 obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨_, init, call⟩ := bind_eq_ok call
  cases Result.ok_injective init
  obtain ⟨_, enumerate, call⟩ := bind_eq_ok call
  cases Result.ok_injective enumerate
  obtain ⟨⟨en, vs⟩, loop, call⟩ := bind_eq_ok call
  obtain ⟨_, _, H, state⟩ := install_induction
    (fun ys e v E s => ∃ H, CursorOK W Δ old start G ys e H v E s)
    (fun ys x e v E s it i item f w F t r h =>
      let ⟨J, cursor⟩ := h
      install_step snap plan ys x e v E s it i item f w F t r J cursor)
    _ _ _ _ _ _ loop [] xs trace rfl ⟨G, .initial snap⟩
  obtain ⟨_, beginStamps, call⟩ := bind_eq_ok call
  cases Result.ok_injective beginStamps
  obtain ⟨_, stamps, call⟩ := bind_eq_ok call
  obtain ⟨_, resolve, call⟩ := bind_eq_ok call
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have tail := state.stamps snap stamps edges
  have copies := state.resolveArgs snap refs resolve
  exact ⟨H, state.post.trans tail, copies.imp (fun _ _ copy => copy.mono tail.ext tail.ghost)⟩

end Layered.Nbe.Physical.Region
