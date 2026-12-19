import Layered.Session.ValidateMap
import Layered.Session.CheckerRun
import Layered.Check.TermsPrivExt
import Layered.Check.BuiltinsValidateFrame

/-!
# Checker runs grow the three term arenas

Every write a checker makes to its terms appends to the node, metadata or level arena (`TermArenaGrowth`): node
construction, level interning, binding over locals and abstraction. So does `builtins::validate`, on every verdict.
With the store invariants of `TermsPrivExt`, the grown arenas keep every cell of the metadata arena as well as of
the node and level arenas.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

open ValidateHelpers

/-! ### Single writes -/

theorem terms_succ_growth {t t' : term.Terms} {a i : U32} (h : term.Terms.succ t a = Result.ok (i, t')) :
    TermArenaGrowth t t' := by
  unfold term.Terms.succ term.Universes.succ at h
  exact term_level_arena_growth h

theorem terms_constant_growth {t t' : term.Terms} {n i : U32} {us : Slice U32}
    (h : term.Terms.constant t n us = Result.ok (i, t')) : TermArenaGrowth t t' := by
  unfold term.Terms.constant at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact term_node_arena_growth h

theorem terms_app_growth {t t' : term.Terms} {f a i : U32} (h : term.Terms.app t f a = Result.ok (i, t')) :
    TermArenaGrowth t t' := by
  unfold term.Terms.app at h
  exact term_node_arena_growth h

theorem terms_apps_loop_growth :
    ∀ iter (t : term.Terms) f (out : U32 × term.Terms), term.Terms.apps_loop iter t f = Result.ok out →
      TermArenaGrowth t out.2 := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t f out call
  obtain ⟨⟨arg, next⟩, _, call⟩ := bind_eq_ok call
  cases arg with
  | none => cases Result.ok_injective call; exact .refl _
  | some a =>
    obtain ⟨⟨i, t'⟩, node, call⟩ := bind_eq_ok call
    exact (term_node_arena_growth node).trans (ih next t' i out call)

theorem terms_apps_growth {t t' : term.Terms} {f i : U32} {args : Slice U32}
    (h : term.Terms.apps t f args = Result.ok (i, t')) : TermArenaGrowth t t' := by
  unfold term.Terms.apps at h
  obtain ⟨iter, _, h⟩ := bind_eq_ok h
  exact terms_apps_loop_growth iter t f (i, t') h

theorem terms_abstract_range_arena_growth {t t' : term.Terms} {e lo hi r : U32}
    (h : term.Terms.abstract_range t e lo hi = Result.ok (r, t')) : TermArenaGrowth t t' := by
  exact ⟨terms_abstract_range_growth h, by rw [abstract_range_scope h]; exact .refl _⟩

theorem terms_abstract_free_arena_growth {t t' : term.Terms} {e var depth r : U32}
    (h : term.Terms.abstract_free t e var depth = Result.ok (r, t')) : TermArenaGrowth t t' := by
  exact ⟨terms_abstract_free_growth h, by rw [abstract_free_scope h]; exact .refl _⟩

theorem named_const_growth {ck ck' : check.Checker} {n : Str} {us : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.named_const ck n us = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  unfold check.Checker.named_const at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact .refl _
  | Ok val =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases Result.ok_injective h; exact .refl _
    | Ok _ =>
      obtain ⟨⟨i, t1⟩, hconst, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact terms_constant_growth hconst

theorem checker_local_growth {ck ck' : check.Checker} {ty r : U32} {val binder : Option U32}
    (h : check.Checker.local ck ty val binder = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpush, h⟩ := bind_eq_ok h
  unfold nbe.Engine.push_local at hpush
  obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨idx, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨v, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpush)
  cases binder with
  | none =>
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact term_node_arena_growth hnd
  | some b =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact term_node_arena_growth hnd

theorem bind_loop0_growth {self : check.Checker}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {nativeMode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32}
    {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o1 : Option U32} {b4 : Bool} {fl : Option nbe.Failure}
    {o2 : Option inductive.Gadgets}
    {lambda : Bool} {first last first1 last1 lo : U32} :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 nativeMode wanted i1 i2 i3 b2 a b3
        i4 v4 threshold region fps keys closures o1 b4 fl o2 body lambda first last first1 last1 lo = Result.ok res →
      TermArenaGrowth t res.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body res h
  obtain ⟨⟨o3, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o3 with
  | none => cases Result.ok_injective h; exact .refl _
  | some i5 =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨i6, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨ty, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t3, ty1⟩, htyStep, h⟩ := bind_eq_ok h
    have g3 : TermArenaGrowth t t3 := by
      split at htyStep
      · obtain ⟨_, _, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨⟨ty2, t4⟩, habs, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact terms_abstract_range_arena_growth habs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact .refl _
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t4⟩, hnode, h⟩ := bind_eq_ok h
    exact (g3.trans (term_node_arena_growth hnode)).trans (ih iter1 t4 body1 res h)
theorem bind_loop1_growth {self : check.Checker}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {nativeMode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32}
    {b2 : limits.Budget} {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32}
    {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o1 : Option U32} {b4 : Bool} {fl : Option nbe.Failure}
    {lambda : Bool} :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 nativeMode wanted i1 i2 i3 b2 a b3
        i4 v4 threshold region fps keys closures o1 b4 fl body lambda = Result.ok res →
      TermArenaGrowth t res.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body res h
  obtain ⟨⟨o2, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none => cases Result.ok_injective h; exact .refl _
  | some v5 =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨nd, _, h⟩ := bind_eq_ok h
    cases nd with
    | Free i6 =>
      obtain ⟨⟨body1, t3⟩, habs, h⟩ := bind_eq_ok h
      obtain ⟨s2, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨ty, _⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
      exact ((terms_abstract_free_arena_growth habs).trans (term_node_arena_growth hnode)).trans
        (ih iter1 t4 body2 res h)
    | _ => simp at h
theorem checker_bind_growth {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  obtain ⟨t', rfl, -⟩ := checker_bind_scope h
  unfold check.Checker.bind at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hInr : ∀ p, sm = Sum.inr p → TermArenaGrowth ck.en.t p.2.en.t := by
    intro p hEq
    cases o with
    | none => rw [hEq] at hsm; cases Result.ok_injective hsm
    | some first =>
      obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      cases s1 with
      | inl _ => rw [hEq] at hsm; cases Result.ok_injective hsm
      | inr p1 =>
        have hp1 : p1 = p := Sum.inr.inj ((Result.ok_injective hsm).trans hEq)
        subst hp1
        cases o1 with
        | none => cases Result.ok_injective hs1
        | some last =>
          obtain ⟨b, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · obtain ⟨lo, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨i, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨body1, t1⟩, habs, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨iter, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨t2, body2⟩, hlp0, hs1⟩ := bind_eq_ok hs1
            cases Sum.inr.inj (Result.ok_injective hs1)
            exact (terms_abstract_range_arena_growth habs).trans (bind_loop0_growth _ t1 body1 _ hlp0)
          · cases Result.ok_injective hs1
  cases sm with
  | inl _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨iter, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, body1⟩, hlp1, h⟩ := bind_eq_ok h
    have hck := (Prod.mk.inj (Result.ok_injective h)).2
    rw [← hck]
    exact bind_loop1_growth _ ck.en.t body _ hlp1
  | inr p =>
    have hp := hInr p rfl
    have hck := (Prod.mk.inj (Result.ok_injective h)).2
    rw [← hck]
    exact hp
/-! ### `builtins::validate` -/

private theorem expected_type_head_growth {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : builtins.expected_type ck nm u = Result.ok (r, ck'))
    (hrest : nm ≠ toStr "False" → nm ≠ toStr "True" → nm ≠ toStr "Nat" → nm ≠ toStr "Bool" →
      nm ≠ toStr "True.intro" → nm ≠ toStr "Nat.zero" → nm ≠ toStr "Nat.succ" → TermArenaGrowth ck.en.t ck'.en.t) :
    TermArenaGrowth ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : TermArenaGrowth ck.en.t t3 :=
    ((terms_succ_growth h0).trans (term_node_arena_growth h1')).trans
      ((term_node_arena_growth h2').trans (term_node_arena_growth h3'))
  by_cases h1 : nm = toStr "False"
  · subst h1; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h1 h
  by_cases h2 : nm = toStr "True"
  · subst h2; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h2 h
  by_cases h3 : nm = toStr "Nat"
  · subst h3; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h3 h
  by_cases h4 : nm = toStr "Bool"
  · subst h4; have h := peel_str_eq h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ht3
  have h := peel_str_ne h4 h
  by_cases h5 : nm = toStr "True.intro"
  · subst h5; have h := peel_str_eq h; obtain ⟨_, -, h⟩ := bind_eq_ok h; exact ht3.trans (named_const_growth h)
  have h := peel_str_ne h5 h
  by_cases h6 : nm = toStr "Nat.zero"
  · subst h6; have h := peel_str_eq h; obtain ⟨_, -, h⟩ := bind_eq_ok h; exact ht3.trans (named_const_growth h)
  have h := peel_str_ne h6 h
  by_cases h7 : nm = toStr "Nat.succ"
  · subst h7; have h := peel_str_eq h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, ck1⟩, hnc, h⟩ := bind_eq_ok h
    have hck1 : TermArenaGrowth ck.en.t ck1.en.t := ht3.trans (named_const_growth hnc)
    cases r0 with
    | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck1
    | Ok val =>
      obtain ⟨⟨_, ck2⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, ck3⟩, hb, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (hck1.trans (checker_local_growth hl)).trans (checker_bind_growth hb)
  exact hrest h1 h2 h3 h4 h5 h6 h7

private theorem expected_type_bool_eq_growth {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h1 : nm ≠ toStr "False") (h2 : nm ≠ toStr "True") (h3 : nm ≠ toStr "Nat") (h4 : nm ≠ toStr "Bool")
    (h5 : nm ≠ toStr "True.intro") (h6 : nm ≠ toStr "Nat.zero") (h7 : nm ≠ toStr "Nat.succ")
    (h : builtins.expected_type ck nm u = Result.ok (r, ck'))
    (hrest : nm ≠ toStr "Bool.false" → nm ≠ toStr "Bool.true" → nm ≠ toStr "Eq" → nm ≠ toStr "Eq.refl" →
      TermArenaGrowth ck.en.t ck'.en.t) :
    TermArenaGrowth ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : TermArenaGrowth ck.en.t t3 :=
    ((terms_succ_growth h0).trans (term_node_arena_growth h1')).trans
      ((term_node_arena_growth h2').trans (term_node_arena_growth h3'))
  have h := peel_str_ne h7 (peel_str_ne h6 (peel_str_ne h5 (peel_str_ne h4 (peel_str_ne h3 (peel_str_ne h2 (peel_str_ne h1 h))))))
  by_cases h8 : nm = toStr "Bool.false"
  · subst h8; have h := peel_str_sum_eq h; rw [bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h; exact ht3.trans (named_const_growth h)
  have h := peel_str_sum_ne h8 h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases h9 : nm = toStr "Bool.true"
  · subst h9; have hs := peel_str_eq hs; cases Result.ok_injective hs
    obtain ⟨_, -, h⟩ := bind_eq_ok h; exact ht3.trans (named_const_growth h)
  have hs := peel_str_ne h9 hs
  by_cases h10 : nm = toStr "Eq"
  · subst h10; have hs := peel_str_sum_eq hs; rw [bind_ok] at hs
    obtain ⟨⟨_, ck1⟩, hl1, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck2⟩, hl2, hs⟩ := bind_eq_ok hs
    have hs := peel_str_eq hs
    obtain ⟨⟨_, ck3⟩, hl3, hs⟩ := bind_eq_ok hs
    obtain ⟨_, -, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck4⟩, hb, hs⟩ := bind_eq_ok hs
    cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (((ht3.trans (checker_local_growth hl1)).trans (checker_local_growth hl2)).trans
      (checker_local_growth hl3)).trans (checker_bind_growth hb)
  have hs := peel_str_sum_ne h10 hs
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  by_cases h11 : nm = toStr "Eq.refl"
  · subst h11; have hs1 := peel_str_eq hs1; cases Result.ok_injective hs1
    obtain ⟨⟨_, ck1⟩, hl1, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck2⟩, hl2, hs⟩ := bind_eq_ok hs
    have hs := peel_str_ne h10 hs
    obtain ⟨_, -, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨r0, ck3⟩, hnc, hs⟩ := bind_eq_ok hs
    have hck3 := ((ht3.trans (checker_local_growth hl1)).trans (checker_local_growth hl2)).trans
      (named_const_growth hnc)
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, t5⟩, happs, hs⟩ := bind_eq_ok hs
      obtain ⟨_, -, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, ck4⟩, hb, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (hck3.trans (terms_apps_growth happs)).trans (checker_bind_growth hb)
  exact hrest h8 h9 h10 h11

private theorem expected_type_nonempty_growth {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h1 : nm ≠ toStr "False") (h2 : nm ≠ toStr "True") (h3 : nm ≠ toStr "Nat") (h4 : nm ≠ toStr "Bool")
    (h5 : nm ≠ toStr "True.intro") (h6 : nm ≠ toStr "Nat.zero") (h7 : nm ≠ toStr "Nat.succ")
    (h8 : nm ≠ toStr "Bool.false") (h9 : nm ≠ toStr "Bool.true") (h10 : nm ≠ toStr "Eq")
    (h11 : nm ≠ toStr "Eq.refl")
    (h : builtins.expected_type ck nm u = Result.ok (r, ck'))
    (hrest : nm ≠ toStr "Nonempty" → nm ≠ toStr "Nonempty.intro" → nm ≠ toStr "Classical.choice" →
      TermArenaGrowth ck.en.t ck'.en.t) :
    TermArenaGrowth ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : TermArenaGrowth ck.en.t t3 :=
    ((terms_succ_growth h0).trans (term_node_arena_growth h1')).trans
      ((term_node_arena_growth h2').trans (term_node_arena_growth h3'))
  have h := peel_str_ne h7 (peel_str_ne h6 (peel_str_ne h5 (peel_str_ne h4 (peel_str_ne h3 (peel_str_ne h2 (peel_str_ne h1 h))))))
  have h := peel_str_sum_ne h8 h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs := peel_str_sum_ne h10 (peel_str_ne h9 hs)
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  have hs1 := peel_str_ne h11 hs1
  by_cases h12 : nm = toStr "Nonempty"
  · subst h12; have hs1 := peel_str_sum_eq hs1; rw [bind_ok] at hs1
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_eq hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨_, ck2⟩, hb, hs1⟩ := bind_eq_ok hs1
    cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact (ht3.trans (checker_local_growth hl1)).trans (checker_bind_growth hb)
  have hs1 := peel_str_sum_ne h12 hs1
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  by_cases h13 : nm = toStr "Nonempty.intro"
  · subst h13; have hs2 := peel_str_eq hs2; cases Result.ok_injective hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_ne h12 hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r0, ck2⟩, hnc, hs1⟩ := bind_eq_ok hs1
    have hck2 := (ht3.trans (checker_local_growth hl1)).trans (named_const_growth hnc)
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck2
    | Ok val =>
      obtain ⟨⟨_, t5⟩, happ, hs1⟩ := bind_eq_ok hs1
      have hs1 := peel_str_eq hs1
      obtain ⟨⟨_, ck3⟩, hl3, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨_, ck4⟩, hb, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ((hck2.trans (terms_app_growth happ)).trans (checker_local_growth hl3)).trans (checker_bind_growth hb)
  have hs2 := peel_str_ne h13 hs2
  by_cases h14 : nm = toStr "Classical.choice"
  · subst h14; have hs2 := peel_str_eq hs2; cases Result.ok_injective hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_ne h12 hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r0, ck2⟩, hnc, hs1⟩ := bind_eq_ok hs1
    have hck2 := (ht3.trans (checker_local_growth hl1)).trans (named_const_growth hnc)
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck2
    | Ok val =>
      obtain ⟨⟨_, t5⟩, happ, hs1⟩ := bind_eq_ok hs1
      have hs1 := peel_str_ne h13 hs1
      obtain ⟨⟨_, ck3⟩, hl3, hs1⟩ := bind_eq_ok hs1
      obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
      obtain ⟨⟨_, ck4⟩, hb, hs1⟩ := bind_eq_ok hs1
      cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ((hck2.trans (terms_app_growth happ)).trans (checker_local_growth hl3)).trans (checker_bind_growth hb)
  exact hrest h12 h13 h14

private theorem expected_type_iff_growth {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h1 : nm ≠ toStr "False") (h2 : nm ≠ toStr "True") (h3 : nm ≠ toStr "Nat") (h4 : nm ≠ toStr "Bool")
    (h5 : nm ≠ toStr "True.intro") (h6 : nm ≠ toStr "Nat.zero") (h7 : nm ≠ toStr "Nat.succ")
    (h8 : nm ≠ toStr "Bool.false") (h9 : nm ≠ toStr "Bool.true") (h10 : nm ≠ toStr "Eq")
    (h11 : nm ≠ toStr "Eq.refl") (h12 : nm ≠ toStr "Nonempty") (h13 : nm ≠ toStr "Nonempty.intro")
    (h14 : nm ≠ toStr "Classical.choice")
    (h : builtins.expected_type ck nm u = Result.ok (r, ck'))
    (hrest : nm ≠ toStr "Iff" → nm ≠ toStr "Iff.intro" → nm ≠ toStr "propext" → TermArenaGrowth ck.en.t ck'.en.t) :
    TermArenaGrowth ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : TermArenaGrowth ck.en.t t3 :=
    ((terms_succ_growth h0).trans (term_node_arena_growth h1')).trans
      ((term_node_arena_growth h2').trans (term_node_arena_growth h3'))
  have h := peel_str_ne h7 (peel_str_ne h6 (peel_str_ne h5 (peel_str_ne h4 (peel_str_ne h3 (peel_str_ne h2 (peel_str_ne h1 h))))))
  have h := peel_str_sum_ne h8 h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs := peel_str_sum_ne h10 (peel_str_ne h9 hs)
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  have hs1 := peel_str_sum_ne h12 (peel_str_ne h11 hs1)
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  have hs2 := peel_str_ne h14 (peel_str_ne h13 hs2)
  by_cases h15 : nm = toStr "Iff"
  · subst h15; have hs2 := peel_str_sum_eq hs2; rw [bind_ok] at hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_eq hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck3⟩, hb, hs2⟩ := bind_eq_ok hs2
    cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ((ht3.trans (checker_local_growth hl1)).trans (checker_local_growth hl2)).trans (checker_bind_growth hb)
  have hs2 := peel_str_sum_ne h15 hs2
  obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
  by_cases h16 : nm = toStr "Iff.intro"
  · subst h16; have hs3 := peel_str_eq hs3; cases Result.ok_injective hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_ne h15 hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, ck3⟩, hnc, hs2⟩ := bind_eq_ok hs2
    have hck3 := ((ht3.trans (checker_local_growth hl1)).trans (checker_local_growth hl2)).trans
      (named_const_growth hnc)
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, t5⟩, happs, hs2⟩ := bind_eq_ok hs2
      have hs2 := peel_str_eq hs2
      obtain ⟨⟨_, ck4⟩, hl4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck5⟩, hb5, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck6⟩, hl6, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck7⟩, hb7, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck8⟩, hl8, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck9⟩, hl9, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, ck10⟩, hb10, hs2⟩ := bind_eq_ok hs2
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (((((((hck3.trans (terms_apps_growth happs)).trans (checker_local_growth hl4)).trans
        (checker_bind_growth hb5)).trans (checker_local_growth hl6)).trans
        (checker_bind_growth hb7)).trans (checker_local_growth hl8)).trans
        (checker_local_growth hl9)).trans (checker_bind_growth hb10)
  have hs3 := peel_str_ne h16 hs3
  by_cases h17 : nm = toStr "propext"
  · subst h17; have hs3 := peel_str_eq hs3; cases Result.ok_injective hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_ne h15 hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, ck3⟩, hnc, hs2⟩ := bind_eq_ok hs2
    have hck3 := ((ht3.trans (checker_local_growth hl1)).trans (checker_local_growth hl2)).trans
      (named_const_growth hnc)
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck3
    | Ok val =>
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨_, t5⟩, happs, hs2⟩ := bind_eq_ok hs2
      have hs2 := peel_str_ne h16 hs2
      obtain ⟨⟨_, ck4⟩, hl4, hs2⟩ := bind_eq_ok hs2
      obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
      obtain ⟨⟨r1, ck5⟩, hnc1, hs2⟩ := bind_eq_ok hs2
      have hck5 := ((hck3.trans (terms_apps_growth happs)).trans (checker_local_growth hl4)).trans
        (named_const_growth hnc1)
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck5
      | Ok val1 =>
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, t6⟩, happs1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨_, ck6⟩, hb6, hs2⟩ := bind_eq_ok hs2
        cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        exact (hck5.trans (terms_apps_growth happs1)).trans (checker_bind_growth hb6)
  exact hrest h15 h16 h17

private theorem expected_type_quot_growth {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h1 : nm ≠ toStr "False") (h2 : nm ≠ toStr "True") (h3 : nm ≠ toStr "Nat") (h4 : nm ≠ toStr "Bool")
    (h5 : nm ≠ toStr "True.intro") (h6 : nm ≠ toStr "Nat.zero") (h7 : nm ≠ toStr "Nat.succ")
    (h8 : nm ≠ toStr "Bool.false") (h9 : nm ≠ toStr "Bool.true") (h10 : nm ≠ toStr "Eq")
    (h11 : nm ≠ toStr "Eq.refl") (h12 : nm ≠ toStr "Nonempty") (h13 : nm ≠ toStr "Nonempty.intro")
    (h14 : nm ≠ toStr "Classical.choice") (h15 : nm ≠ toStr "Iff") (h16 : nm ≠ toStr "Iff.intro")
    (h17 : nm ≠ toStr "propext")
    (h : builtins.expected_type ck nm u = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : TermArenaGrowth ck.en.t t3 :=
    ((terms_succ_growth h0).trans (term_node_arena_growth h1')).trans
      ((term_node_arena_growth h2').trans (term_node_arena_growth h3'))
  have h := peel_str_ne h7 (peel_str_ne h6 (peel_str_ne h5 (peel_str_ne h4 (peel_str_ne h3 (peel_str_ne h2 (peel_str_ne h1 h))))))
  have h := peel_str_sum_ne h8 h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hs := peel_str_sum_ne h10 (peel_str_ne h9 hs)
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  have hs1 := peel_str_sum_ne h12 (peel_str_ne h11 hs1)
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  have hs2 := peel_str_sum_ne h15 (peel_str_ne h14 (peel_str_ne h13 hs2))
  obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
  have hs3 := peel_str_ne h17 (peel_str_ne h16 hs3)
  by_cases h18 : nm = toStr "Quot.sound"
  · subst h18
    have hs3 := peel_str_eq hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck2⟩, hl2, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck3⟩, hl3, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck4⟩, hb4, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck5⟩, hl5, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, t4⟩, ha4, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨_, ck6⟩, hl6, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨r0, ck7⟩, hnc7, hs3⟩ := bind_eq_ok hs3
    have hck7 := (((((((ht3.trans (checker_local_growth hl1)).trans (checker_local_growth hl2)).trans
      (checker_local_growth hl3)).trans (checker_bind_growth hb4)).trans
      (checker_local_growth hl5)).trans (terms_apps_growth ha4)).trans
      (checker_local_growth hl6)).trans (named_const_growth hnc7)
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck7
    | Ok val =>
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨_, t5⟩, ha5, hs3⟩ := bind_eq_ok hs3
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨r1, ck8⟩, hnc8, hs3⟩ := bind_eq_ok hs3
      have hck8 := (hck7.trans (terms_apps_growth ha5)).trans (named_const_growth hnc8)
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck8
      | Ok val1 =>
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨_, t6⟩, ha6, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨_, t7⟩, ha7, hs3⟩ := bind_eq_ok hs3
        obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r2, ck9⟩, hnc9, hs3⟩ := bind_eq_ok hs3
        have hck9 := ((hck8.trans (terms_apps_growth ha6)).trans (terms_apps_growth ha7)).trans
          (named_const_growth hnc9)
        cases r2 with
        | Err _ =>
          cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck9
        | Ok val2 =>
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨_, t8⟩, ha8, hs3⟩ := bind_eq_ok hs3
          obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨_, ck10⟩, hb10, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact (hck9.trans (terms_apps_growth ha8)).trans (checker_bind_growth hb10)
  · have hs3 := peel_str_ne h18 hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨p, hnc, hs3⟩ := bind_eq_ok hs3
    cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ht3.trans (named_const_growth hnc)

/-- `builtins.expected_type` grows the checker's term arenas on every return. -/
theorem expected_type_growth {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : builtins.expected_type ck nm u = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t :=
  expected_type_head_growth h fun h1 h2 h3 h4 h5 h6 h7 =>
    expected_type_bool_eq_growth h1 h2 h3 h4 h5 h6 h7 h fun h8 h9 h10 h11 =>
      expected_type_nonempty_growth h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h fun h12 h13 h14 =>
        expected_type_iff_growth h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h fun h15 h16 h17 =>
          expected_type_quot_growth h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h

/-- `builtins.check_signature` grows the checker's term arenas on every return. -/
theorem check_signature_growth {ck ck' : check.Checker} {nm : Str} {u ty : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.check_signature ck nm u ty = Result.ok (r, ck')) : TermArenaGrowth ck.en.t ck'.en.t := by
  unfold builtins.check_signature at h
  obtain ⟨⟨r0, ck1⟩, hexp, h⟩ := bind_eq_ok h
  have hk := expected_type_growth hexp
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact hk
  | Ok val =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact hk
    · iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact hk

/-- `builtins.validate` grows the term arenas on every verdict. -/
theorem validate_growth {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : TermArenaGrowth t t' := by
  unfold builtins.validate at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨nm, -, h⟩ := bind_eq_ok h
  obtain ⟨quotient1, -, h⟩ := bind_eq_ok h
  obtain ⟨shape, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases Result.ok_injective h
    split at hs
    · cases Result.ok_injective hs
    · obtain ⟨⟨shape1, b⟩, -, hs⟩ := bind_eq_ok hs
      rcases ite_of_ok hs with ⟨-, hs⟩ | ⟨-, hs⟩
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective hs))
        exact .refl _
      · cases Result.ok_injective hs
  | inl shape1 =>
    dsimp only at h
    ite_split h
    · iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact .refl _
    ite_split h
    · iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact .refl _
    cases shape1 with
    | none =>
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      ite_split h
      · cases Result.ok_injective h; exact .refl _
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact .refl _
    | some p =>
      obtain ⟨arity, shape2⟩ := p
      rcases ite_of_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact .refl _
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
      cases s1 with
      | inr p1 =>
        cases Result.ok_injective h
        cases shape2 with
        | Inductive np ni expected =>
          dsimp only at hs1
          cases hdk : d.kind with
          | Inductive params indices ctors _ _ _ all _ _ =>
            rw [hdk] at hs1; dsimp only at hs1
            rcases ite_of_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
            · exact err5_eq hs1 ▸ .refl _
            rcases ite_of_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
            · exact err5_eq hs1 ▸ .refl _
            obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨b, -, hs1⟩ := bind_eq_ok hs1
            rcases ite_of_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
            · exact err5_eq hs1 ▸ .refl _
            obtain ⟨b1, -, hs1⟩ := bind_eq_ok hs1
            rcases ite_of_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
            · cases Result.ok_injective hs1
            · exact err5_eq hs1 ▸ .refl _
          | _ =>
            rw [hdk] at hs1; dsimp only at hs1
            exact err5_eq hs1 ▸ .refl _
        | Constructor parent np nf =>
          dsimp only at hs1
          cases hdk : d.kind with
          | Constructor induct params fields =>
            rw [hdk] at hs1; dsimp only at hs1
            obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
            rcases ite_of_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
            · exact err5_eq hs1 ▸ .refl _
            rcases ite_of_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
            · exact err5_eq hs1 ▸ .refl _
            rcases ite_of_ok hs1 with ⟨-, hs1⟩ | ⟨-, hs1⟩
            · exact err5_eq hs1 ▸ .refl _
            cases Result.ok_injective hs1
          | _ =>
            rw [hdk] at hs1; dsimp only at hs1
            exact err5_eq hs1 ▸ .refl _
        | Axiom =>
          dsimp only at hs1
          cases hdk : d.kind with
          | Axiom => rw [hdk] at hs1; dsimp only at hs1; cases Result.ok_injective hs1
          | _ =>
            rw [hdk] at hs1; dsimp only at hs1
            exact err5_eq hs1 ▸ .refl _
      | inl _ =>
        obtain ⟨⟨t1, u⟩, ht1, h⟩ := bind_eq_ok h
        have hmk1 : TermArenaGrowth t t1 := by
          ite_split ht1
          · obtain ⟨_, -, ht1⟩ := bind_eq_ok ht1
            obtain ⟨⟨_, _⟩, hlv, ht1⟩ := bind_eq_ok ht1
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective ht1)
            exact term_level_arena_growth hlv
          · obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective ht1)
            exact .refl _
        obtain ⟨⟨t2, _⟩, htake, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨ck, hck, h⟩ := bind_eq_ok h
        obtain ⟨⟨r1, ck1⟩, hsig, h⟩ := bind_eq_ok h
        obtain ⟨⟨t3, _⟩, hparts, h⟩ := bind_eq_ok h
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have h1 : t2 = t1 := mem_take_terms htake
        have h2 : ck.en.t = t2 := checker_new_terms hck
        have h3 : t3 = ck1.en.t := into_parts_terms hparts
        rw [h3]
        exact hmk1.trans (h1 ▸ h2 ▸ check_signature_growth hsig)

/-- Arena growth plus an unpacked level map gives the term backings: growth fixes every arena's base, and `MapKeep`
fixes the level map's. -/
theorem termArenaGrowth_backing {t t' : term.Terms} (hg : TermArenaGrowth t t') (hm : MapKeep t t') :
    TermsFlatBasesKept t t' :=
  ⟨by rw [hg.scope.packed.base], by rw [hg.scope.extra.base], by rw [hg.scope.level_args.base],
   by rw [hg.scope.wide_masks.base], by rw [hg.scope.nats.base], by rw [hg.scope.strs.base],
   by rw [hg.scope.freeBounds], by rw [hg.levels.base], hm⟩

/-- `builtins.validate` is a checker run on every verdict. -/
theorem TermsRun.validate {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : TermsRun t t' := by
  have hx := builtins_validate_priv_ext hok hlw hinst h
  have hmk := validate_mapKeep h
  exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.nodesExt, hx.levelsExt, hmk,
    termArenaGrowth_backing (validate_growth h) hmk⟩

end Layered.Session
