import Layered.Check.QuotientSteps
import Layered.Check.EnvOK
import Layered.Terms.Substitute
import Layered.Terms.Spine

/-!
# Exposing a Head (`inductive::expose_head`)

`expose_head` contracts the head of a term's spine by source β, ζ or δ, by substitution and level
instantiation only. An exposed result reads a raw term related to the input by `ExposeStep`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- `raw'` contracts the head of `raw`: β of a λ head applied to an argument, ζ of a `let` head, or
δ of a safe, total definition applied at as many levels as it has universe parameters. -/
def ExposeStep (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (rows : U32 → Option env.Decl) (raw raw' : RawTerm) : Prop :=
  (∃ ty b a rest, RawTerm.spine raw = (.lam ty b, a :: rest) ∧ raw' = rest.foldl .app (b.substOne a 0)) ∨
  (∃ ty v b, (RawTerm.spine raw).1 = .letE ty v b ∧ raw' = (RawTerm.spine raw).2.foldl .app (b.substOne v 0)) ∨
  (∃ n us d value hints vals V V', (RawTerm.spine raw).1 = .const n us ∧ rows n = some d ∧
    d.kind = .Definition value hints ∧ d.unsafe_ = false ∧ d.«partial» = false ∧
    List.Forall₂ (LvlEval levels) us vals ∧ d.params.val.length = us.length ∧
    RawTermDenotes nodes value V ∧ RawLvlMap (LevelMapped levels d.params.val us vals) V V' ∧
    raw' = (RawTerm.spine raw).2.foldl .app V')

theorem split_first_some {α : Type} {s r : Slice α} {x : α}
    (h : core.slice.Slice.split_first s = Result.ok (some (x, r))) : s.val = x :: r.val := by
  unfold core.slice.Slice.split_first at h
  split at h
  · cases Result.ok_injective h
  · rename_i y ys hy
    cases Result.ok_injective h
    simpa [Slice.from_val] using hy

/-- Every level of a list below the length of a well-formed level arena evaluates. -/
theorem lvlEval_list {L : verified_arena.Arena level_ast.Univ} (hw : LevelArenaWF L) :
    ∀ us : List U32, (∀ l ∈ us, l.val < arenaLen L) → ∃ vals, List.Forall₂ (LvlEval (arenaCell L)) us vals
  | [], _ => ⟨[], .nil⟩
  | l :: us, h => by
    obtain ⟨u, hu⟩ := lvlEval_exists hw l.val l rfl (h l (by simp))
    obtain ⟨vals, hv⟩ := lvlEval_list hw us (fun x hx => h x (by simp [hx]))
    exact ⟨u :: vals, .cons hu hv⟩

/-- `inductive::expose_head` (`inductive.rs:295-318`). -/
theorem expose_head_ok {ck ck' : check.Checker} {e : U32} {o : Option U32} {raw : RawTerm}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK ck.en.t.u.levels ck.en.t.scope) (hw : LevelArenaWF ck.en.t.u.levels)
    (hinst : InstOK ck.en.t) (hE : EnvOK ck.en.t ck.en.env ctx rows)
    (hr : RawTermDenotes (termCell ck.en.t.scope) e raw)
    (h : inductive.expose_head ck e = Result.ok (o, ck')) :
    ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ i, o = some i → ∃ raw', RawTermDenotes (termCell ck'.en.t.scope) i raw' ∧
        ExposeStep (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows raw raw' := by
  have hnone : (none, ck) = (o, ck') → ck' = { ck with en := { ck.en with t := ck'.en.t } } ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope ∧
      ArenaExtends ck.en.t.u.levels ck'.en.t.u.levels ∧
      StoreOK ck'.en.t.u.levels ck'.en.t.scope ∧ LevelArenaWF ck'.en.t.u.levels ∧ InstOK ck'.en.t ∧
      ∀ i, o = some i → ∃ raw', RawTermDenotes (termCell ck'.en.t.scope) i raw' ∧
        ExposeStep (termCell ck'.en.t.scope) (arenaCell ck'.en.t.u.levels) rows raw raw' := by
    intro heq
    cases heq
    exact ⟨rfl, TermArenasExtend.refl _, ArenaExtends.refl _, hok, hw, hinst, fun _ hi => by cases hi⟩
  -- The tail shared by the three contractions: the head applied to the remaining arguments.
  have finish : ∀ (t1 t2 : term.Terms) (head i : U32) (rest : Slice U32) (H : RawTerm) (ras : List RawTerm),
      TermArenasExtend ck.en.t.scope t1.scope → ArenaExtends ck.en.t.u.levels t1.u.levels →
      StoreOK t1.u.levels t1.scope → LevelArenaWF t1.u.levels → InstOK t1 →
      RawTermDenotes (termCell t1.scope) head H →
      List.Forall₂ (RawTermDenotes (termCell ck.en.t.scope)) rest.val ras →
      term.Terms.apps t1 head rest = ok (i, t2) →
      TermArenasExtend ck.en.t.scope t2.scope ∧ ArenaExtends ck.en.t.u.levels t2.u.levels ∧
        StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧ InstOK t2 ∧
        TermArenasExtend t1.scope t2.scope ∧ t2.u = t1.u ∧
        RawTermDenotes (termCell t2.scope) i (ras.foldl .app H) := by
    intro t1 t2 head i rest H ras hx1 hl1 hok1 hw1 hi1 hH hras happ
    obtain ⟨hok2, hx2, hu2, hi⟩ :=
      apps_store_ok hok1 hH (hras.imp (fun _ _ hr' => hr'.mono hx1.cells)) happ
    refine ⟨hx1.trans hx2, by rw [hu2]; exact hl1, hok2, by rw [hu2]; exact hw1,
      hi1.scope_grow (apps_scope happ) hx2, hx2, hu2, hi⟩
  unfold inductive.expose_head at h
  obtain ⟨⟨f, args⟩, hsp, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨hargsOK, hf, hargs⟩ := terms_spine_spec hok.terms.store.packed hok.terms.store.extra hr hsp
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
  cases Result.ok_injective hs
  simp only [lift, bind_ok] at h
  obtain ⟨view, hView, h⟩ := bind_eq_ok h
  generalize hS : RawTerm.spine raw = S at hf hargs
  obtain ⟨S1, S2⟩ := S
  dsimp only at hf hargs
  obtain ⟨n, hCell⟩ : ∃ n, termCell ck.en.t.scope f.val = some n := by
    cases hf <;> exact ⟨_, ‹_›⟩
  have hfields := view_node_cell hok.terms.store.packed hok.terms.store.extra hView hCell
  cases view <;> dsimp only at hfields h
  all_goals try exact hnone (Result.ok_injective h)
  case Const n2 empty =>
    obtain ⟨hidden, _, h⟩ := bind_eq_ok h
    cases hidden
    case true => exact hnone (Result.ok_injective h)
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨packed, ls, us, hPacked, hLevels, hUS, rfl, hEmpty⟩ := hfields
    have hraw := raw_inv hCell hf
    have hus : UniverseArgs.toList us = ls := universeArgsOfList_toList hUS
    have hmap := hE.table.map n2
    unfold lookupDeclInMap at hmap
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok, hmap] at h
    cases hrow : rows n2 with
    | none => rw [hrow] at h; exact hnone (Result.ok_injective h)
    | some d =>
      rw [hrow] at h
      dsimp only at h
      split at h
      · rename_i value hints hkind
        obtain ⟨argsL, hArgsL, h⟩ := bind_eq_ok h
        have hArgLevels : argsL.data.val = ls := by
          by_cases he : empty = true
          · simp only [he] at hArgsL
            rw [hEmpty he]
            unfold smallvec.SmallVec.new at hArgsL
            cases Result.ok_injective hArgsL
            rfl
          · simp only [he] at hArgsL
            simp only [term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at hArgsL
            unfold scope_backend.Storage.const_universe_args at hArgsL
            simp only [lift, bind_ok] at hArgsL
            obtain ⟨packed', hPacked', hArgsL⟩ := bind_eq_ok hArgsL
            have hRead := hok.terms.store.packed.arenaCell_of_packed_uncached hPacked'
            rw [cast_usize_val, hPacked] at hRead
            cases hRead
            exact const_universe_args_spec hok.terms.store.level_args hok.terms.store.levelArgsBound hLevels hArgsL
        by_cases hunsafe : d.unsafe_ = true
        · simp only [hunsafe, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        have hunsafe' : d.unsafe_ = false := Bool.eq_false_iff.mpr hunsafe
        simp only [hunsafe', Bool.false_eq_true, ↓reduceIte] at h
        by_cases hpartial : d.«partial» = true
        · simp only [hpartial, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        have hpartial' : d.«partial» = false := Bool.eq_false_iff.mpr hpartial
        simp only [hpartial', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨len, hLen, h⟩ := bind_eq_ok h
        rw [Leap.Refinement.Models.smallvec_len_spec] at hLen
        cases Result.ok_injective hLen
        by_cases hlen : (alloc.vec.Vec.len d.params != alloc.vec.Vec.len argsL.data) = true
        · simp only [hlen, ↓reduceIte] at h; exact hnone (Result.ok_injective h)
        simp only [hlen] at h
        have hlenv : d.params.val.length = (UniverseArgs.toList us).length := by
          simpa [hus, hArgLevels] using hlen
        obtain ⟨levels, hReadLevels, h⟩ := bind_eq_ok h
        have hLevelVals : levels.val = UniverseArgs.toList us := by
          unfold smallvec.SmallVec.Insts.CoreOpsDerefDerefSlice.deref at hReadLevels
          cases Result.ok_injective hReadLevels
          exact hArgLevels.trans hus.symm
        obtain ⟨⟨head, t1⟩, hinstl, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        have hin : ∀ l ∈ UniverseArgs.toList us, l.val < arenaLen ck.en.t.u.levels :=
          hok.terms.levelsIn _ _ hCell
        obtain ⟨vals, hvals⟩ := lvlEval_list hw _ hin
        have hvals' : List.Forall₂ (LvlEval (arenaCell ck.en.t.u.levels)) levels.val vals := by
          rw [hLevelVals]; exact hvals
        obtain ⟨hx1, hl1, hok1, hw1, hi1, hden⟩ := instantiate_levels_ok hok hw hvals' hinst hinstl
        obtain ⟨V, hV, _⟩ := hE.valueClosed n2 d value hints hrow hkind
        obtain ⟨V', hV', hmapV⟩ := hden V hV
        obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
        have hs4v := args_deref hargsOK hs4
        obtain ⟨rest, hrest, h⟩ := bind_eq_ok h
        simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index] at hrest
        cases Result.ok_injective hrest
        obtain ⟨⟨i3, t2⟩, happ, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        obtain ⟨hx, hl, hok2, hw2, hi2, hx2, hu2, hres⟩ :=
          finish t1 t2 head i3 s4 V' S2 hx1 hl1 hok1 hw1 hi1 hV' (by rw [hs4v]; exact hargs) happ
        refine ⟨rfl, hx, hl, hok2, hw2, hi2, fun i hi => ?_⟩
        cases hi
        refine ⟨_, hres, .inr (.inr ⟨n2, _, d, value, hints, vals, V, V', by rw [hS]; exact hraw, hrow,
          hkind, hunsafe', hpartial', ?_, hlenv, ?_, ?_, by rw [hS]⟩)⟩
        · rw [hu2]; exact hvals.imp (fun _ _ hv => hv.mono hl1)
        · exact hV.mono (hx1.trans hx2).cells
        · rw [hu2]
          rw [hLevelVals] at hmapV
          simpa only [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using hmapV
      · exact hnone (Result.ok_injective h)
  case Lam ty body =>
    rw [hfields] at hCell
    have hraw := raw_inv hCell hf
    simp only [RawOfNode] at hraw
    obtain ⟨rty, rb, rfl, _, hbody⟩ := hraw
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1v := args_deref hargsOK hs1
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
    cases o1 with
    | none => exact hnone (Result.ok_injective h)
    | some p =>
      obtain ⟨arg, rest⟩ := p
      dsimp only at h
      have hsplit := split_first_some ho1
      rw [← hs1v, hsplit] at hargs
      cases hargs with
      | cons harg hrest =>
        rename_i ta ras
        obtain ⟨⟨head, t1⟩, hsub, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        obtain ⟨hso, hok1, hx1, hhead⟩ := terms_subst_ok hok hbody harg hsub
        have hu1 : t1.u = ck.en.t.u := by rw [hso]
        obtain ⟨⟨i1, t2⟩, happ, h⟩ := bind_eq_ok h
        simp only [Aeneas.Std.uncurry_apply_pair] at h
        cases Result.ok_injective h
        obtain ⟨hx, hl, hok2, hw2, hi2, -, -, hres⟩ :=
          finish t1 t2 head i1 rest _ ras hx1 (by rw [hu1]; exact ArenaExtends.refl _) hok1
            (by rw [hu1]; exact hw) (hinst.scope_grow hso hx1) hhead hrest happ
        refine ⟨rfl, hx, hl, hok2, hw2, hi2, fun i hi => ?_⟩
        cases hi
        exact ⟨_, hres, .inl ⟨rty, rb, ta, ras, hS, rfl⟩⟩
  case Let ty value body =>
    rw [hfields] at hCell
    have hraw := raw_inv hCell hf
    simp only [RawOfNode] at hraw
    obtain ⟨rty, rv, rb, rfl, _, hvalue, hbody⟩ := hraw
    obtain ⟨⟨head, t1⟩, hsub, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨hso, hok1, hx1, hhead⟩ := terms_subst_ok hok hbody hvalue hsub
    have hu1 : t1.u = ck.en.t.u := by rw [hso]
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    have hs1v := args_deref hargsOK hs1
    obtain ⟨rest, hrest, h⟩ := bind_eq_ok h
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index] at hrest
    cases Result.ok_injective hrest
    obtain ⟨⟨i1, t2⟩, happ, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    obtain ⟨hx, hl, hok2, hw2, hi2, -, -, hres⟩ :=
      finish t1 t2 head i1 s1 _ S2 hx1 (by rw [hu1]; exact ArenaExtends.refl _) hok1
        (by rw [hu1]; exact hw) (hinst.scope_grow hso hx1) hhead (by rw [hs1v]; exact hargs) happ
    refine ⟨rfl, hx, hl, hok2, hw2, hi2, fun i hi => ?_⟩
    cases hi
    exact ⟨_, hres, .inr (.inl ⟨rty, rv, rb, by rw [hS], by rw [hS]⟩)⟩



end Layered.Check
