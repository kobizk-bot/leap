import Layered.Check.ModuleOwnerTrace
import Layered.Check.CallDecls
import Layered.Check.MutualDecls
import Layered.Check.CallFacts
import Layered.Check.ModuleLocalPlacement
import Layered.Check.ModulePayloadStore
import Layered.Check.ModulePayloadWrites

/-!
# Module Declaration Facts

Name-table preservation across `Environment::put`, `Environment::insert_arc` and `Environment::insert`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement ModuleWire Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `Environment::put` leaves the four name tables unchanged. -/
theorem env_put_name_tables {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = Result.ok ev') :
    ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧
    ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨m1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := decls_mut_back hdm m1
    exact ⟨h1, h2, h3, h4⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨m, back⟩, hdm, h⟩ := bind_eq_ok h
    obtain ⟨m1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := decls_mut_back hdm m1
    exact ⟨h1, h2, h3, h4⟩

/-- `Environment::insert_arc` leaves the four name tables unchanged. -/
theorem env_insert_arc_name_tables {ev : env.Environment} {d : alloc.sync.Arc env.Decl} {p}
    (h : env.Environment.insert_arc ev d = Result.ok p) :
    p.2.names = ev.names ∧ p.2.name_map = ev.name_map ∧
    p.2.name_keys = ev.name_keys ∧ p.2.name_intern = ev.name_intern := by
  unfold env.Environment.insert_arc at h
  unwind h using [env_put_name_tables]
  all_goals first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (cases Result.ok_injective h; clear_steps; simp_all only [and_self])

/-- `Environment::insert` leaves the four name tables unchanged. -/
theorem env_insert_name_tables {ev : env.Environment} {d : env.Decl} {p}
    (h : env.Environment.insert ev d = Result.ok p) :
    p.2.names = ev.names ∧ p.2.name_map = ev.name_map ∧
    p.2.name_keys = ev.name_keys ∧ p.2.name_intern = ev.name_intern := by
  unfold env.Environment.insert at h
  simp only [lift, bind_ok] at h
  exact env_insert_arc_name_tables h

end Layered.Check
