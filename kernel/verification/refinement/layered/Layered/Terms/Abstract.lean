import Layered.Terms.Close

/-!
# Abstraction on Terms (`term.rs`: `abstract_free`)

`Terms::abstract_free e var depth` replaces free variable `var` in `e` by de Bruijn index
`depth`, through `scope_adapter::close`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- `Storage::free_at` reads the free-variable bound of the term a cell denotes. -/
theorem free_at_freeBound {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {e i : U32} (hok : TermStoreOK L s) (h : scope_backend.Storage.free_at s e = ok i) :
    ∀ raw, RawTermDenotes (termCell s) e raw → raw.freeBound = i.val := by
  intro raw hraw
  unfold scope_backend.Storage.free_at at h
  simp only [lift, bind_ok] at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have hc : arenaCell s.packed e.val = some p := by
    have := hok.store.packed.arenaCell_of_packed_uncached hp
    rwa [cast_usize_val] at this
  have hm := hok.cells e p raw hc hraw
  unfold scope_backend.Storage.free_from_packed at h
  simp only [inline_free_eq, bind_ok] at h
  split at h
  · rename_i hlt
    cases Result.ok_injective h
    rw [core.convert.num.FromU32U8.from_val_eq]
    exact (hm.freeInline hlt).symm
  · rename_i hsat
    obtain ⟨f, hf, hfv, -⟩ := hm.freeSat hsat
    rw [hf] at h
    cases Result.ok_injective h
    exact hfv.symm

/-- `Terms::node` keeps `StoreOK` and returns a handle whose cell holds the node. -/
theorem terms_node_store_ok {t t' : term.Terms} {node : expr_ast.Node} {i : U32}
    (hok : StoreOK t.u.levels t.scope) (h : term.Terms.node t node = ok (i, t')) :
    StoreOK t'.u.levels t'.scope ∧ TermArenasExtend t.scope t'.scope ∧ t'.u = t.u ∧
      Found t'.scope node i := by
  obtain ⟨hu, -, hx, hfound, -⟩ := terms_node_spec hok.terms.store h
  refine ⟨?_, hx, hu, hfound⟩
  rw [hu]
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.construct at hc
    obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hbt
      obtain ⟨leaf, hleaf, hc⟩ := bind_eq_ok hc
      have hin := levels_before_true (hbt ▸ hb)
      rw [arena_len_of_bounded hok.terms.levelsWF.bounded hlen] at hin
      exact (storage_node_store_ok hok (fun hf => parameters_false (hf ▸ hleaf))
        hin hc).1
    · cases Result.ok_injective hc

/-- `Terms::abstract_free` (`term.rs:297-302`). -/
theorem abstract_free_ok {t t' : term.Terms} {e var depth r : U32} (hok : StoreOK t.u.levels t.scope)
    (h : term.Terms.abstract_free t e var depth = ok (r, t')) :
    StoreOK t'.u.levels t'.scope ∧ TermArenasExtend t.scope t'.scope ∧ t'.u = t.u ∧
      ∀ raw, RawTermDenotes (termCell t.scope) e raw →
        RawTermDenotes (termCell t'.scope) r (raw.close var depth.val) := by
  unfold term.Terms.abstract_free at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have hfb := free_at_freeBound hok.terms hm
  split at h
  · rename_i hle
    cases Result.ok_injective h
    refine ⟨hok, TermArenasExtend.refl _, rfl, fun raw hraw => ?_⟩
    rw [RawTerm.close_of_freeBound_le _ (by rw [hfb raw hraw]; exact hle)]
    exact hraw
  · unfold term.scope_adapter.close at h
    obtain ⟨⟨target, t1⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨hok1, hx1, hu1, hfound⟩ := terms_node_store_ok hok hnode
    have hcellT : termCell t1.scope target.val = some (.Free var) := by
      obtain ⟨old, hc, hs⟩ := hfound
      cases old <;> simp only [NodeSame] at hs
      subst hs; exact hc
    obtain ⟨⟨o, s⟩, hcl, h⟩ := bind_eq_ok h
    unfold scope_backend.Storage.close at hcl
    obtain ⟨hst, hxs, -, hres⟩ := close_atom_ok target var _ _ _ _ hcl hok1 hcellT
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    cases o with
    | none => simp [core.option.Option.expect] at hi
    | some r' =>
      simp only [core.option.Option.expect] at hi
      cases Result.ok_injective hi
      exact ⟨hst, hx1.trans hxs, hu1, fun raw hraw => hres _ rfl raw (hraw.mono hx1.cells)⟩


end Layered.Terms
