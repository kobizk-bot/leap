import Layered.Terms.AbstractRange

/-!
# Checker Locals (`check.rs`: `local`, `free`)

`Checker::local` pushes `(ty, value)` onto the engine's local context and returns a fresh `Free`
node for the new local's index; `Checker::free` reads that index back.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

theorem push_local_spec {en en' : nbe.Engine} {ty : U32} {val : Option U32} {i : U32}
    (h : nbe.Engine.push_local en ty val = Result.ok (i, en')) :
    i.val = en.locals.val.length ∧
      ∃ lv : alloc.vec.Vec (U32 × Option U32), lv.val = en.locals.val ++ [(ty, val)] ∧
        en' = { en with locals := lv } := by
  unfold nbe.Engine.push_local at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  have hsp := core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
    (alloc.vec.Vec.len en.locals)
  rw [hr, WP.spec_ok] at hsp
  obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
  obtain ⟨lv, hlv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases r with
  | Err _ => simp [core.result.Result.expect] at hidx
  | Ok x =>
    simp only [core.result.Result.expect] at hidx
    cases Result.ok_injective hidx
    refine ⟨?_, lv, ?_, rfl⟩
    · by_cases hle : (alloc.vec.Vec.len en.locals).val ≤ U32.max
      · obtain ⟨x', hx', hval⟩ := hsp.1 hle
        cases hx'
        rw [hval]
        simp [alloc.vec.Vec.len]
      · cases hsp.2 (by omega)
    · unfold alloc.vec.Vec.push at hlv
      dsimp only at hlv
      split at hlv
      · cases Result.ok_injective hlv; simp
      · simp at hlv

/-- `Checker::local` (`check.rs:232-238`). -/
theorem checker_local_ok {ck ck' : check.Checker} {ty : U32} {val binder : Option U32} {r : U32}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (h : check.Checker.local ck ty val binder = Result.ok (r, ck')) :
    ∃ (i : U32) (t' : term.Terms) (lv : alloc.vec.Vec (U32 × Option U32))
      (lb : alloc.vec.Vec (U32 × U32)),
      ck' = { ck with en := { ck.en with t := t', locals := lv, local_binders := lb } } ∧
      i.val = ck.en.locals.val.length ∧ lv.val = ck.en.locals.val ++ [(ty, val)] ∧
      StoreOK t'.u.levels t'.scope ∧ TermArenasExtend ck.en.t.scope t'.scope ∧ t'.u = ck.en.t.u ∧
      termCell t'.scope r.val = some (.Free i) := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hp, h⟩ := bind_eq_ok h
  obtain ⟨hi, lv, hlv, rfl⟩ := push_local_spec hp
  have key : ∀ {t' : term.Terms}, term.Terms.node ck.en.t (.Free i) = Result.ok (r, t') →
      StoreOK t'.u.levels t'.scope ∧ TermArenasExtend ck.en.t.scope t'.scope ∧ t'.u = ck.en.t.u ∧
        termCell t'.scope r.val = some (.Free i) := fun hn => by
    obtain ⟨hok1, hx1, hu1, old, hc, hs⟩ := terms_node_store_ok hok hn
    cases old <;> simp only [NodeSame] at hs
    subst hs
    exact ⟨hok1, hx1, hu1, hc⟩
  cases binder with
  | none =>
    obtain ⟨⟨i1, t⟩, hn, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨k1, k2, k3, k4⟩ := key hn
    exact ⟨i, t, lv, ck.en.local_binders, rfl, hi, hlv, k1, k2, k3, k4⟩
  | some b =>
    obtain ⟨lb, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i1, t⟩, hn, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨k1, k2, k3, k4⟩ := key hn
    exact ⟨i, t, lv, lb, rfl, hi, hlv, k1, k2, k3, k4⟩

/-- `Storage::view_node` views a cell holding `Free fv` as `Free fv`. -/
theorem view_node_free {s : scope_backend.Storage} {e fv : U32} {nv : scope_backend.NodeView}
    (hwp : ArenaWF s.packed)
    (h : scope_backend.Storage.view_node s e = Result.ok nv) (hc : termCell s e.val = some (.Free fv)) :
    nv = .Free fv := by
  unfold scope_backend.Storage.view_node scope_backend.Storage.view_packed
    scope_backend.PackedNode.decode_view at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hcell := hwp.arenaCell_of_packed_uncached hp
  rw [cast_usize_val] at hcell
  rw [termCell_eq, hcell, Option.bind_some] at hc
  cases hk : p.kind <;> simp [packedTerm, hk, Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  simp only [hk] at h
  cases Result.ok_injective h
  rw [hc]

/-- `Checker::free` (`check.rs:249-254`). -/
theorem checker_free_ok {ck : check.Checker} {v i fv : U32} (_hok : StoreOK ck.en.t.u.levels ck.en.t.scope)
    (hc : termCell ck.en.t.scope v.val = some (.Free fv))
    (h : check.Checker.free ck v = Result.ok i) : i = fv := by
  unfold check.Checker.free at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨nv, hnv, h⟩ := bind_eq_ok h
  rw [view_node_free _hok.terms.store.packed hnv hc] at h
  exact (Result.ok_injective h).symm

end Layered.Check
