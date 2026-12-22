import Layered.Check.TermsPrivExt
import Layered.Check.CheckSoundness
import Layered.Check.NativeAuthorization
import Layered.Check.QuotientDeclare
import Layered.Nbe.WorldMono
import Layered.Nbe.Physical.OuterNbe

/-!
# `builtins::validate` Private Arena Framing and `Derives` Arena Restriction

When `parse::check_one` validates a declaration (including prelude reserved axioms such as
`propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`), `builtins::validate` constructs
expected types into the worker's private `Terms` tail before `check::check_declaration` runs, and
`Terms::rewind` then restores `Terms` back to its checkpoint.

This module proves:
1. **`TermsPrivExt` & `builtins_validate_priv_ext`:** `builtins.validate` preserves `StoreOK`,
   `LevelArenaWF`, `InstOK`, and the `.base`/`.private` fields of `nodes`/`meta`/`levels`, and
   only monotonically extends `nodes` and `levels` (`ArenaExtends`).
2. **`staticWorld_extends_of_priv_ext`:** the resulting `staticWorld` extends the base
   `staticWorld` (`WorldExtends`), allowing `StoreInv.mono_world` across `builtins.validate`.
3. **`derives_restrict_arenas`:** any `Derives` derivation in `staticWorld t₁ ev ctx kn` whose
   input handles lie in `t₀` restricts back to `staticWorld t₀ ev ctx kn` with no change to
   judgments or values, because `Derives` never allocates nodes or levels and `EnvOK` keeps all
   declaration terms/levels inside `t₀`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 2. `Checker` Helpers and `builtins::validate` Framing -/

/-- Invariant carried on `ck` through `builtins.expected_type`: `ck.en.t` privately extends `t₀`
and every local's type in `ck.en.locals` is an in-bounds node handle. -/
def CheckerPrivExt (t₀ : term.Terms) (ck : check.Checker) : Prop :=
  TermsPrivExt t₀ ck.en.t ∧
  ∀ p ∈ ck.en.locals.val, p.1.val < termLen ck.en.t.scope

private theorem checkerPrivExt_set_t {t₀ : term.Terms} {ck : check.Checker} {t' : term.Terms}
    (hCk : CheckerPrivExt t₀ ck) (hExt : TermsPrivExt ck.en.t t') :
    CheckerPrivExt t₀ { ck with en := { ck.en with t := t' } } := by
  have hle := arenaLen_le_of_extends hCk.1.1.terms.store.packed hExt.1.terms.store.packed hExt.2.2.2.2.2.1.packed
  exact ⟨hCk.1.trans hExt, fun p hp => Nat.lt_of_lt_of_le (hCk.2 p hp) hle⟩

private theorem vec_push_mem_iff {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = Result.ok v') : ∀ y, y ∈ v'.val ↔ y ∈ v.val ∨ y = x := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; intro y; simp
  · simp at h

theorem checker_local_priv_ext {t₀ : term.Terms} {ck ck' : check.Checker} {ty r : U32}
    {val binder : Option U32}
    (hCk : CheckerPrivExt t₀ ck) (hty : ty.val < termLen ck.en.t.scope)
    (h : check.Checker.local ck ty val binder = Result.ok (r, ck')) :
    CheckerPrivExt t₀ ck' ∧ r.val < termLen ck'.en.t.scope := by
  unfold check.Checker.local at h
  obtain ⟨⟨i, e⟩, hpush, h⟩ := bind_eq_ok h
  unfold nbe.Engine.push_local at hpush
  obtain ⟨_, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨idx, _, hpush⟩ := bind_eq_ok hpush
  obtain ⟨v, hv, hpush⟩ := bind_eq_ok hpush
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hpush)
  have hvMem := vec_push_mem_iff hv
  cases binder with
  | none =>
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hExt1, hr1⟩ := terms_node_priv_ext (t₀ := ck.en.t) (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1)
      hnd (r := .free idx) rfl
    have hle := arenaLen_le_of_extends hCk.1.1.terms.store.packed hExt1.1.terms.store.packed hExt1.2.2.2.2.2.1.packed
    refine ⟨⟨hCk.1.trans hExt1, fun p hp => ?_⟩, hr1⟩
    rcases (hvMem p).mp hp with hp0 | rfl
    · exact Nat.lt_of_lt_of_le (hCk.2 p hp0) hle
    · exact Nat.lt_of_lt_of_le hty hle
  | some b =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨i1, t1⟩, hnd, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨hExt1, hr1⟩ := terms_node_priv_ext (t₀ := ck.en.t) (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1)
      hnd (r := .free idx) rfl
    have hle := arenaLen_le_of_extends hCk.1.1.terms.store.packed hExt1.1.terms.store.packed hExt1.2.2.2.2.2.1.packed
    refine ⟨⟨hCk.1.trans hExt1, fun p hp => ?_⟩, hr1⟩
    rcases (hvMem p).mp hp with hp0 | rfl
    · exact Nat.lt_of_lt_of_le (hCk.2 p hp0) hle
    · exact Nat.lt_of_lt_of_le hty hle

theorem checker_named_const_priv_ext {t₀ : term.Terms} {ck ck' : check.Checker}
    {n : Str} {us : Slice U32} {res : U32}
    (hCk : CheckerPrivExt t₀ ck)
    (h : check.Checker.named_const ck n us = Result.ok (.Ok res, ck')) :
    CheckerPrivExt t₀ ck' ∧ res.val < termLen ck'.en.t.scope := by
  unfold check.Checker.named_const at h
  obtain ⟨r, _, h⟩ := bind_eq_ok h
  cases r with
  | Err _ => cases Result.ok_injective h
  | Ok val =>
    obtain ⟨r1, _, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => cases Result.ok_injective h
    | Ok _ =>
      obtain ⟨⟨i, t1⟩, hconst, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      obtain ⟨hExt1, hi1⟩ := terms_constant_priv_ext
        (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1) hconst
      exact ⟨checkerPrivExt_set_t hCk hExt1, hi1⟩

/-- `named_const` keeps `CheckerPrivExt` on every return; a refusal returns its input checker. -/
theorem checker_named_const_priv_ext_any {t₀ : term.Terms} {ck ck' : check.Checker}
    {n : Str} {us : Slice U32} {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hCk : CheckerPrivExt t₀ ck)
    (h : check.Checker.named_const ck n us = Result.ok (r, ck')) : CheckerPrivExt t₀ ck' := by
  cases r with
  | Ok res => exact (checker_named_const_priv_ext hCk h).1
  | Err e =>
    unfold check.Checker.named_const at h
    obtain ⟨r0, _, h⟩ := bind_eq_ok h
    cases r0 with
    | Err _ => cases Result.ok_injective h; exact hCk
    | Ok val =>
      obtain ⟨r1, _, h⟩ := bind_eq_ok h
      cases r1 with
      | Err _ => cases Result.ok_injective h; exact hCk
      | Ok _ =>
        obtain ⟨⟨i, t1⟩, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h

private theorem slice_index_mem {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = Result.ok x) : x ∈ s.val := by
  unfold Slice.index_usize at h
  cases hg : s[i]? with
  | none => rw [hg] at h; exact absurd h (by simp)
  | some y =>
    rw [hg] at h
    cases Result.ok_injective h
    exact List.mem_of_getElem? hg

private theorem bind_loop0_priv_ext {self : check.Checker}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {nativeMode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget}
    {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32} {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o1 : Option U32} {b4 : Bool} {fl : Option nbe.Failure} {o2 : Option inductive.Gadgets}
    {lambda : Bool} {first last first1 last1 lo : U32} {t₀ : term.Terms} :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 nativeMode wanted i1 i2 i3 b2 a b3
        i4 v4 threshold region fps keys closures o1 b4 fl o2 body lambda first last first1 last1 lo = Result.ok res →
      TermsPrivExt t₀ t →
      body.val < termLen t.scope →
      (∀ p ∈ v1.val, p.1.val < termLen t.scope) →
      TermsPrivExt t₀ res.1 ∧ res.2.val < termLen res.1.scope := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body res h hExt hbod hloc
  obtain ⟨⟨o3, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o3 with
  | none => cases Result.ok_injective h; exact ⟨hExt, hbod⟩
  | some i5 =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold nbe.Engine.impl.locals at hs1
    cases Result.ok_injective hs1
    obtain ⟨i6, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨ty, _⟩, hidx, h⟩ := bind_eq_ok h
    have htyLt : ty.val < termLen t.scope :=
      hloc _ (by simpa [alloc.vec.Vec.deref] using slice_index_mem hidx)
    obtain ⟨⟨t3, ty1⟩, htyStep, h⟩ := bind_eq_ok h
    have ht3 : TermsPrivExt t t3 ∧ ty1.val < termLen t3.scope := by
      split at htyStep
      · obtain ⟨_, _, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨⟨ty2, t4⟩, habs, htyStep⟩ := bind_eq_ok htyStep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact terms_abstract_range_priv_ext (TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1) htyLt habs
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htyStep)
        exact ⟨TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1, htyLt⟩
    have hle3 := arenaLen_le_of_extends hExt.1.terms.store.packed ht3.1.1.terms.store.packed ht3.1.2.2.2.2.2.1.packed
    have hbod3 : body.val < termLen t3.scope := Nat.lt_of_lt_of_le hbod hle3
    obtain ⟨nd, hnd, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t4⟩, hnode, h⟩ := bind_eq_ok h
    obtain ⟨rty, hrty⟩ := ht3.1.1.terms.decodes ty1 ht3.2
    obtain ⟨rbod, hrbod⟩ := ht3.1.1.terms.decodes body hbod3
    have hrawNd : ∃ rn, RawOfNode (termCell t3.scope) nd rn := by
      split at hnd
      · cases Result.ok_injective hnd; exact ⟨.lam rty rbod, rty, rbod, rfl, hrty, hrbod⟩
      · cases Result.ok_injective hnd; exact ⟨.pi rty rbod, rty, rbod, rfl, hrty, hrbod⟩
    obtain ⟨rn, hrn⟩ := hrawNd
    obtain ⟨hExt4, hbod4⟩ := terms_node_priv_ext ht3.1 hnode hrn
    have hle4 := arenaLen_le_of_extends hExt.1.terms.store.packed hExt4.1.terms.store.packed hExt4.2.2.2.2.2.1.packed
    exact ih iter1 t4 body1 res h (hExt.trans hExt4) hbod4
      (fun p hp => Nat.lt_of_lt_of_le (hloc p hp) hle4)

private theorem bind_loop1_priv_ext {self : check.Checker}
    {e : env.Environment} {c : synthetic.Context} {s : nbe.Store} {v : alloc.vec.Vec U32}
    {v1 : alloc.vec.Vec (U32 × Option U32)} {v2 : alloc.vec.Vec (U32 × U32)}
    {t1 t2 : table.Table nbe.V} {v3 : alloc.vec.Vec (Option nbe.V)} {i : U32} {b : Bool}
    {k : nbe.Known} {cf : limits.Config} {o : Option Bool} {b1 : Bool} {nativeMode : nbe.Native} {wanted : Option U32} {i1 i2 i3 : U32} {b2 : limits.Budget}
    {a : nbe.reduction.Admission} {b3 : Bool} {i4 : U32} {v4 : alloc.vec.Vec nbe.reduction.Evaluation}
    {threshold : Usize}
    {region : Option nbe.region.RegionFrame}
    {fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global}
    {keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {o1 : Option U32} {b4 : Bool} {fl : Option nbe.Failure} {lambda : Bool} {t₀ : term.Terms} :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32))
      (t : term.Terms) (body : U32) (res : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 nativeMode wanted i1 i2 i3 b2 a b3
        i4 v4 threshold region fps keys closures o1 b4 fl body lambda = Result.ok res →
      TermsPrivExt t₀ t →
      body.val < termLen t.scope →
      (∀ p ∈ v1.val, p.1.val < termLen t.scope) →
      TermsPrivExt t₀ res.1 ∧ res.2.val < termLen res.1.scope := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body res h hExt hbod hloc
  obtain ⟨⟨next, iter1⟩, -, h⟩ := bind_eq_ok h
  cases next with
  | none => cases Result.ok_injective h; exact ⟨hExt, hbod⟩
  | some _ =>
    obtain ⟨store, hstore, h⟩ := bind_eq_ok h
    obtain ⟨view, _, h⟩ := bind_eq_ok h
    cases view <;> try (simp at h; done)
    case Free f =>
      obtain ⟨⟨body1, t3⟩, habs, h⟩ := bind_eq_ok h
      obtain ⟨hExt3, hbod1⟩ := terms_abstract_free_priv_ext
        (TermsPrivExt.of_base hExt.1 hExt.2.1 hExt.2.2.1) hbod habs
      have hle3 := arenaLen_le_of_extends hExt.1.terms.store.packed hExt3.1.terms.store.packed
        hExt3.2.2.2.2.2.1.packed
      obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
      unfold nbe.Engine.impl.locals at hsl
      cases Result.ok_injective hsl
      obtain ⟨idx, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨ty, binding⟩, hidx, h⟩ := bind_eq_ok h
      have hty3 : ty.val < termLen t3.scope :=
        (hloc (ty, binding) (by simpa [alloc.vec.Vec.deref] using slice_index_mem hidx)).trans_le hle3
      obtain ⟨node, hkind, h⟩ := bind_eq_ok h
      obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
      obtain ⟨rty, hrty⟩ := hExt3.1.terms.decodes ty hty3
      obtain ⟨rbody, hrbody⟩ := hExt3.1.terms.decodes body1 hbod1
      have hraw : ∃ raw, RawOfNode (termCell t3.scope) node raw := by
        split at hkind
        · cases Result.ok_injective hkind
          exact ⟨.lam rty rbody, rty, rbody, rfl, hrty, hrbody⟩
        · cases Result.ok_injective hkind
          exact ⟨.pi rty rbody, rty, rbody, rfl, hrty, hrbody⟩
      obtain ⟨raw, hraw⟩ := hraw
      obtain ⟨hExt4, hbod2⟩ := terms_node_priv_ext hExt3 hnode hraw
      have hle4 := arenaLen_le_of_extends hExt.1.terms.store.packed hExt4.1.terms.store.packed
        hExt4.2.2.2.2.2.1.packed
      exact ih iter1 t4 body2 res h (hExt.trans hExt4) hbod2
        (fun p hp => (hloc p hp).trans_le hle4)

theorem checker_bind_priv_ext {t₀ : term.Terms} {ck ck' : check.Checker}
    {vars : Slice U32} {body r : U32} {lambda : Bool}
    (hCk : CheckerPrivExt t₀ ck) (hbod : body.val < termLen ck.en.t.scope)
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) :
    CheckerPrivExt t₀ ck' ∧ r.val < termLen ck'.en.t.scope := by
  unfold check.Checker.bind at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  have hInr : ∀ p, sm = Sum.inr p → CheckerPrivExt t₀ p.2 ∧ p.1.val < termLen p.2.en.t.scope := by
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
            obtain ⟨hExt1, hbod1⟩ := terms_abstract_range_priv_ext
              (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1) hbod habs
            have hle1 := arenaLen_le_of_extends hCk.1.1.terms.store.packed hExt1.1.terms.store.packed hExt1.2.2.2.2.2.1.packed
            obtain ⟨hExt2, hbod2⟩ := bind_loop0_priv_ext (t₀ := ck.en.t)
              _ t1 body1 _ hlp0 hExt1 hbod1 (fun q hq => Nat.lt_of_lt_of_le (hCk.2 q hq) hle1)
            exact ⟨checkerPrivExt_set_t hCk hExt2, hbod2⟩
          · cases Result.ok_injective hs1
  cases sm with
  | inl _ =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨iter, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t1, body1⟩, hlp1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hExt1, hbod1⟩ := bind_loop1_priv_ext (t₀ := ck.en.t)
      _ ck.en.t body _ hlp1 (TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1) hbod hCk.2
    exact ⟨checkerPrivExt_set_t hCk hExt1, hbod1⟩
  | inr p =>
    have hp := hInr p rfl
    cases Result.ok_injective h
    exact hp

private theorem lt_of_priv_ext {t₀ t₁ : term.Terms} (hExt : TermsPrivExt t₀ t₁)
    {x : U32} (hx : x.val < termLen t₀.scope)
    (hwf0 : TermStoreWF t₀.scope) :
    x.val < termLen t₁.scope :=
  Nat.lt_of_lt_of_le hx (arenaLen_le_of_extends hwf0.packed hExt.1.terms.store.packed hExt.2.2.2.2.2.1.packed)

private theorem exp_mkLoc {t3 : term.Terms} {c1 c2 : check.Checker} {ty x : U32}
    (hc1 : CheckerPrivExt t3 c1) (hty : ty.val < termLen c1.en.t.scope)
    (hloc : check.Checker.local c1 ty none none = Result.ok (x, c2)) :
    CheckerPrivExt t3 c2 ∧ TermsPrivExt c1.en.t c2.en.t ∧ x.val < termLen c2.en.t.scope := by
  obtain ⟨hc2, hx⟩ := checker_local_priv_ext (t₀ := c1.en.t) ⟨TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1, hc1.2⟩ hty hloc
  exact ⟨⟨hc1.1.trans hc2.1, hc2.2⟩, hc2.1, hx⟩

private theorem exp_mkConst {t3 : term.Terms} {c1 c2 : check.Checker} {s0 : Str} {us : Slice U32} {x : U32}
    (hc1 : CheckerPrivExt t3 c1)
    (hnc : check.Checker.named_const c1 s0 us = Result.ok (.Ok x, c2)) :
    CheckerPrivExt t3 c2 ∧ TermsPrivExt c1.en.t c2.en.t ∧ x.val < termLen c2.en.t.scope := by
  obtain ⟨hc2, hx⟩ := checker_named_const_priv_ext (t₀ := c1.en.t) ⟨TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1, hc1.2⟩ hnc
  exact ⟨⟨hc1.1.trans hc2.1, hc2.2⟩, hc2.1, hx⟩

private theorem exp_mkConstAny {t3 : term.Terms} {c1 c2 : check.Checker} {s0 : Str} {us : Slice U32}
    {r0 : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hc1 : CheckerPrivExt t3 c1) (hnc : check.Checker.named_const c1 s0 us = Result.ok (r0, c2)) :
    CheckerPrivExt t3 c2 := by
  have hc2 := checker_named_const_priv_ext_any (t₀ := c1.en.t)
    ⟨TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1, hc1.2⟩ hnc
  exact ⟨hc1.1.trans hc2.1, hc2.2⟩

private theorem exp_mkBind {t3 : term.Terms} {c1 c2 : check.Checker} {vs : Slice U32} {bd x : U32}
    (hc1 : CheckerPrivExt t3 c1) (hbd : bd.val < termLen c1.en.t.scope)
    (hbn : check.Checker.bind c1 vs bd false = Result.ok (x, c2)) :
    CheckerPrivExt t3 c2 ∧ TermsPrivExt c1.en.t c2.en.t ∧ x.val < termLen c2.en.t.scope := by
  obtain ⟨hc2, hx⟩ := checker_bind_priv_ext (t₀ := c1.en.t) ⟨TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1, hc1.2⟩ hbd hbn
  exact ⟨⟨hc1.1.trans hc2.1, hc2.2⟩, hc2.1, hx⟩

private theorem exp_mkApps {t3 : term.Terms} {c1 : check.Checker} {t' : term.Terms} {f x : U32} {args : Slice U32}
    (hc1 : CheckerPrivExt t3 c1) (hf : f.val < termLen c1.en.t.scope)
    (ha : ∀ a ∈ args.val, a.val < termLen c1.en.t.scope)
    (happ : term.Terms.apps c1.en.t f args = Result.ok (x, t')) :
    CheckerPrivExt t3 { c1 with en := { c1.en with t := t' } } ∧ TermsPrivExt c1.en.t t' ∧ x.val < termLen t'.scope := by
  obtain ⟨hE, hx⟩ := terms_apps_priv_ext (TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1) hf ha happ
  exact ⟨checkerPrivExt_set_t hc1 hE, hE, hx⟩

private theorem exp_mkApp {t3 : term.Terms} {c1 : check.Checker} {t' : term.Terms} {f a x : U32}
    (hc1 : CheckerPrivExt t3 c1) (hf : f.val < termLen c1.en.t.scope)
    (ha : a.val < termLen c1.en.t.scope)
    (happ : term.Terms.app c1.en.t f a = Result.ok (x, t')) :
    CheckerPrivExt t3 { c1 with en := { c1.en with t := t' } } ∧ TermsPrivExt c1.en.t t' ∧ x.val < termLen t'.scope := by
  obtain ⟨hE, hx⟩ := terms_app_priv_ext (TermsPrivExt.of_base hc1.1.1 hc1.1.2.1 hc1.1.2.2.1) hf ha happ
  exact ⟨checkerPrivExt_set_t hc1 hE, hE, hx⟩

#decompose builtins.expected_type ExpC.split
  afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 1 (afterLets (branch 1 (full)))))))))))))) => ExpC.b7Tail

#decompose ExpC.b7Tail ExpC.b7Tail_split
  letAt 1 (branch 1 (afterLets (branch 1 (letAt 1 (branch 1 (afterLets (branch 1 (letAt 1 (branch 1 (afterLets (branch 1 (afterLets (branch 1 (letAt 1 (full))))))))))))))) => ExpC.s3

private theorem expected_type_s3_priv_ext {t₀ t3 : term.Terms} {ck : check.Checker}
    {nm : Str} {u prop sort_u : U32} {b14 : Bool}
    {s3 : term.Terms ⊕ core.result.Result U32 (error_ast.Error error.Diagnostic) × check.Checker}
    (hCk3 : CheckerPrivExt t₀ { ck with en := { ck.en with t := t3 } })
    (hpropLt3 : prop.val < termLen t3.scope)
    (hsortLt3 : sort_u.val < termLen t3.scope)
    (hs3 : ExpC.s3 ck nm u prop sort_u t3 b14 = Result.ok s3) :
    (∀ t4, s3 = Sum.inl t4 → t4 = t3) ∧
    (∀ r' ck', s3 = Sum.inr (r', ck') → CheckerPrivExt t₀ ck') := by
  have hCk3_self : CheckerPrivExt t3 { ck with en := { ck.en with t := t3 } } :=
    ⟨TermsPrivExt.of_base hCk3.1.1 hCk3.1.2.1 hCk3.1.2.2.1, hCk3.2⟩
  have hFinish : ∀ {c : check.Checker}, CheckerPrivExt t3 c → CheckerPrivExt t₀ c :=
    fun hc => ⟨hCk3.1.trans hc.1, hc.2⟩
  let mkLoc := @exp_mkLoc t3
  let mkConst := @exp_mkConst t3
  let mkConstAny := @exp_mkConstAny t3
  let mkBind := @exp_mkBind t3
  let mkApps := @exp_mkApps t3
  let mkApp := @exp_mkApp t3
  have liftLt : ∀ {c1 c2 : check.Checker} {x : U32},
      CheckerPrivExt t3 c1 → TermsPrivExt c1.en.t c2.en.t →
      x.val < termLen c1.en.t.scope → x.val < termLen c2.en.t.scope :=
    fun h1 h12 hx => lt_of_priv_ext h12 hx h1.1.1.terms.store
  unfold ExpC.s3 at hs3
  cases b14 with
  | true => rw [ite_eq_left rfl] at hs3; cases Result.ok_injective hs3; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at hs3
  obtain ⟨b15, _, hs3⟩ := bind_eq_ok hs3
  cases b15 with
  | true => rw [ite_eq_left rfl] at hs3; cases Result.ok_injective hs3; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at hs3
  obtain ⟨b16, _, hs3⟩ := bind_eq_ok hs3
  cases b16 with
  | true => rw [ite_eq_left rfl] at hs3; cases Result.ok_injective hs3; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at hs3
  obtain ⟨b17, _, hs3⟩ := bind_eq_ok hs3
  cases b17 with
  | true =>
    rw [ite_eq_left rfl] at hs3
    -- `Quot.sound` branch (single pass for both `Sum.inl` and `Sum.inr`)!
    obtain ⟨⟨a, ck1⟩, h1, hs3⟩ := bind_eq_ok hs3
    obtain ⟨hCk1, hE1, ha1⟩ := mkLoc hCk3_self hsortLt3 h1
    obtain ⟨⟨x, ck2⟩, h2, hs3⟩ := bind_eq_ok hs3
    obtain ⟨hCk2, hE2, hx2⟩ := mkLoc hCk1 ha1 h2
    obtain ⟨⟨y, ck3⟩, h3, hs3⟩ := bind_eq_ok hs3
    obtain ⟨hCk3', hE3, hy3⟩ := mkLoc hCk2 (liftLt hCk1 hE2 ha1) h3
    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨relTy, ck4⟩, h4, hs3⟩ := bind_eq_ok hs3
    have hprop3' : prop.val < termLen ck3.en.t.scope :=
      liftLt hCk3_self hCk3'.1 hpropLt3
    obtain ⟨hCk4, hE4, hrelTy4⟩ := mkBind hCk3' hprop3' h4
    obtain ⟨⟨rel, ck5⟩, h5, hs3⟩ := bind_eq_ok hs3
    obtain ⟨hCk5, hE5, hrel5⟩ := mkLoc hCk4 hrelTy4 h5
    obtain ⟨s5, hs5, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨rxy, t4⟩, h6, hs3⟩ := bind_eq_ok hs3
    have hxy5 : ∀ z ∈ s5.val, z.val < termLen ck5.en.t.scope := by
      cases Result.ok_injective hs5; intro z hz; simp [Array.val_to_slice, Array.make] at hz; rcases hz with rfl | rfl
      · exact liftLt hCk2 (hE3.trans (hE4.trans hE5)) hx2
      · exact liftLt hCk3' (hE4.trans hE5) hy3
    obtain ⟨hCk5', hE5', hrxy⟩ := mkApps hCk5 hrel5 hxy5 h6
    obtain ⟨⟨hh, ck6⟩, h7, hs3⟩ := bind_eq_ok hs3
    obtain ⟨hCk6, hE6, _⟩ := mkLoc hCk5' hrxy h7
    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨r, ck7⟩, h8, hs3⟩ := bind_eq_ok hs3
    cases r with
    | Err _ =>
      cases Result.ok_injective hs3
      exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq; exact hFinish (mkConstAny hCk6 h8)⟩
    | Ok val =>
      obtain ⟨hCk7, hE7, hval7⟩ := mkConst hCk6 h8
      obtain ⟨s7, hs7, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨q, t5⟩, h9, hs3⟩ := bind_eq_ok hs3
      have har7 : ∀ z ∈ s7.val, z.val < termLen ck7.en.t.scope := by
        cases Result.ok_injective hs7; intro z hz; simp [Array.val_to_slice, Array.make] at hz; rcases hz with rfl | rfl
        · exact liftLt hCk1 (hE2.trans (hE3.trans (hE4.trans (hE5.trans (hE5'.trans (hE6.trans hE7)))))) ha1
        · exact liftLt hCk5 (hE5'.trans (hE6.trans hE7)) hrel5
      obtain ⟨hCk7', hE7', hq7'⟩ := mkApps hCk7 hval7 har7 h9
      obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨r1, ck8⟩, h10, hs3⟩ := bind_eq_ok hs3
      cases r1 with
      | Err _ =>
        cases Result.ok_injective hs3
        exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq; exact hFinish (mkConstAny hCk7' h10)⟩
      | Ok val1 =>
        obtain ⟨hCk8, hE8, hval1_8⟩ := mkConst hCk7' h10
        obtain ⟨s9, hs9, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨qx, t6⟩, h11, hs3⟩ := bind_eq_ok hs3
        have hE1_8 : TermsPrivExt ck1.en.t ck8.en.t :=
          hE2.trans (hE3.trans (hE4.trans (hE5.trans (hE5'.trans (hE6.trans (hE7.trans (hE7'.trans hE8)))))))
        have hE2_8 : TermsPrivExt ck2.en.t ck8.en.t :=
          hE3.trans (hE4.trans (hE5.trans (hE5'.trans (hE6.trans (hE7.trans (hE7'.trans hE8))))))
        have hE3_8 : TermsPrivExt ck3.en.t ck8.en.t :=
          hE4.trans (hE5.trans (hE5'.trans (hE6.trans (hE7.trans (hE7'.trans hE8)))))
        have hE5_8 : TermsPrivExt ck5.en.t ck8.en.t := hE5'.trans (hE6.trans (hE7.trans (hE7'.trans hE8)))
        have har9 : ∀ z ∈ s9.val, z.val < termLen ck8.en.t.scope := by
          cases Result.ok_injective hs9; intro z hz; simp [Array.val_to_slice, Array.make] at hz; rcases hz with rfl | rfl | rfl
          · exact liftLt hCk1 hE1_8 ha1
          · exact liftLt hCk5 hE5_8 hrel5
          · exact liftLt hCk2 hE2_8 hx2
        obtain ⟨hCk8a, hE8a, hqx⟩ := mkApps hCk8 hval1_8 har9 h11
        obtain ⟨s10, hs10, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨qy, t7⟩, h12, hs3⟩ := bind_eq_ok hs3
        have har10 : ∀ z ∈ s10.val, z.val < termLen t6.scope := by
          cases Result.ok_injective hs10; intro z hz; simp [Array.val_to_slice, Array.make] at hz; rcases hz with rfl | rfl | rfl
          · exact lt_of_priv_ext (hE1_8.trans hE8a) ha1 hCk1.1.1.terms.store
          · exact lt_of_priv_ext (hE5_8.trans hE8a) hrel5 hCk5.1.1.terms.store
          · exact lt_of_priv_ext (hE3_8.trans hE8a) hy3 hCk3'.1.1.terms.store
        obtain ⟨hCk8b, hE8b, hqy⟩ := mkApps hCk8a (liftLt hCk8 hE8a hval1_8) har10 h12
        obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
        obtain ⟨⟨r2, ck9⟩, h13, hs3⟩ := bind_eq_ok hs3
        cases r2 with
        | Err _ =>
          cases Result.ok_injective hs3
          exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq; exact hFinish (mkConstAny hCk8b h13)⟩
        | Ok val2 =>
          obtain ⟨hCk9, hE9, hval2_9⟩ := mkConst hCk8b h13
          obtain ⟨s12, hs12, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨eq, t8⟩, h14, hs3⟩ := bind_eq_ok hs3
          have har12 : ∀ z ∈ s12.val, z.val < termLen ck9.en.t.scope := by
            cases Result.ok_injective hs12; intro z hz; simp [Array.val_to_slice, Array.make] at hz; rcases hz with rfl | rfl | rfl
            · exact liftLt hCk7' (hE8.trans (hE8a.trans (hE8b.trans hE9))) hq7'
            · exact liftLt hCk8a (hE8b.trans hE9) hqx
            · exact liftLt hCk8b hE9 hqy
          obtain ⟨hCk9', _, heq9⟩ := mkApps hCk9 hval2_9 har12 h14
          obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
          obtain ⟨⟨_, ck10⟩, h15, hs3⟩ := bind_eq_ok hs3
          cases Result.ok_injective hs3
          exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq; exact hFinish (mkBind hCk9' heq9 h15).1⟩
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hs3
    -- `Lean.trustCompiler` branch
    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, _, hs3⟩ := bind_eq_ok hs3
    obtain ⟨⟨r, ck1⟩, hnc, hs3⟩ := bind_eq_ok hs3
    cases Result.ok_injective hs3
    refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
    cases Sum.inr.inj hq
    exact checker_named_const_priv_ext_any hCk3 hnc

private theorem expected_type_b7Tail_priv_ext {t₀ t3 : term.Terms} {ck ck' : check.Checker}
    {nm : Str} {u one prop sort_u : U32}
    {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hCk3 : CheckerPrivExt t₀ { ck with en := { ck.en with t := t3 } })
    (hpropLt3 : prop.val < termLen t3.scope)
    (hsortLt3 : sort_u.val < termLen t3.scope)
    (h : ExpC.b7Tail ck nm u one prop sort_u t3 = Result.ok (res, ck')) :
    CheckerPrivExt t₀ ck' := by
  have hCk3_self : CheckerPrivExt t3 { ck with en := { ck.en with t := t3 } } :=
    ⟨TermsPrivExt.of_base hCk3.1.1 hCk3.1.2.1 hCk3.1.2.2.1, hCk3.2⟩
  have hFinish : ∀ {c : check.Checker}, CheckerPrivExt t3 c → CheckerPrivExt t₀ c :=
    fun hc => ⟨hCk3.1.trans hc.1, hc.2⟩
  let mkLoc := @exp_mkLoc t3
  let mkConst := @exp_mkConst t3
  let mkConstAny := @exp_mkConstAny t3
  let mkBind := @exp_mkBind t3
  let mkApps := @exp_mkApps t3
  let mkApp := @exp_mkApp t3
  have liftLt : ∀ {c1 c2 : check.Checker} {x : U32},
      CheckerPrivExt t3 c1 → TermsPrivExt c1.en.t c2.en.t →
      x.val < termLen c1.en.t.scope → x.val < termLen c2.en.t.scope :=
    fun h1 h12 hx => lt_of_priv_ext h12 hx h1.1.1.terms.store
  rw [ExpC.b7Tail_split] at h
  obtain ⟨b7, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, hS⟩ := bind_eq_ok h
  -- First handle the outer `match s` for `Bool.false` / `Bool.true` (`Sum.inl t4`) vs `Sum.inr p`:
  have hsPost : (∀ t4, s = Sum.inl t4 → t4 = t3) ∧
      (∀ r' ck', s = Sum.inr (r', ck') → CheckerPrivExt t₀ ck') := by
    cases b7 with
    | true => rw [ite_eq_left rfl] at hs; cases Result.ok_injective hs; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
    | false =>
    rw [ite_eq_right Bool.false_ne_true] at hs
    obtain ⟨b8, _, hs⟩ := bind_eq_ok hs
    cases b8 with
    | true => rw [ite_eq_left rfl] at hs; cases Result.ok_injective hs; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
    | false =>
    rw [ite_eq_right Bool.false_ne_true] at hs
    obtain ⟨b9, _, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hsS1⟩ := bind_eq_ok hs
    have hs1Post : (∀ t4, s1 = Sum.inl t4 → t4 = t3) ∧
        (∀ r' ck', s1 = Sum.inr (r', ck') → CheckerPrivExt t₀ ck') := by
      cases b9 with
      | true => rw [ite_eq_left rfl] at hs1; cases Result.ok_injective hs1; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
      | false =>
      rw [ite_eq_right Bool.false_ne_true] at hs1
      obtain ⟨b10, _, hs1⟩ := bind_eq_ok hs1
      cases b10 with
      | true => rw [ite_eq_left rfl] at hs1; cases Result.ok_injective hs1; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
      | false =>
      rw [ite_eq_right Bool.false_ne_true] at hs1
      obtain ⟨b11, _, hs1⟩ := bind_eq_ok hs1
      obtain ⟨s2, hs2, hs1S2⟩ := bind_eq_ok hs1
      have hs2Post : (∀ t4, s2 = Sum.inl t4 → t4 = t3) ∧
          (∀ r' ck', s2 = Sum.inr (r', ck') → CheckerPrivExt t₀ ck') := by
        cases b11 with
        | true => rw [ite_eq_left rfl] at hs2; cases Result.ok_injective hs2; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
        | false =>
        rw [ite_eq_right Bool.false_ne_true] at hs2
        obtain ⟨b12, _, hs2⟩ := bind_eq_ok hs2
        cases b12 with
        | true => rw [ite_eq_left rfl] at hs2; cases Result.ok_injective hs2; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
        | false =>
        rw [ite_eq_right Bool.false_ne_true] at hs2
        obtain ⟨b13, _, hs2⟩ := bind_eq_ok hs2
        cases b13 with
        | true => rw [ite_eq_left rfl] at hs2; cases Result.ok_injective hs2; exact ⟨fun _ h => Sum.inl.inj h.symm, fun _ _ h => by cases h⟩
        | false =>
        rw [ite_eq_right Bool.false_ne_true] at hs2
        obtain ⟨b14, _, hs2⟩ := bind_eq_ok hs2
        obtain ⟨s3, hs3, hs2S3⟩ := bind_eq_ok hs2
        have hs3Post := expected_type_s3_priv_ext hCk3 hpropLt3 hsortLt3 hs3
        cases s3 with
        | inl t4 =>
          have ht4 := hs3Post.1 t4 rfl; subst ht4
          obtain ⟨⟨a, ck1⟩, h1, hs2⟩ := bind_eq_ok hs2S3
          obtain ⟨hCk1, hE1, ha1⟩ := mkLoc hCk3_self hpropLt3 h1
          obtain ⟨⟨b15, ck2⟩, h2, hs2⟩ := bind_eq_ok hs2
          obtain ⟨hCk2, hE2, hb15⟩ := mkLoc hCk1 (liftLt hCk3_self hE1 hpropLt3) h2
          obtain ⟨compared, _, hs2⟩ := bind_eq_ok hs2
          cases compared with
          | true =>
            rw [ite_eq_left rfl] at hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨_, ck3⟩, h3, hs2⟩ := bind_eq_ok hs2
            cases Result.ok_injective hs2
            refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
            cases Sum.inr.inj hq
            exact hFinish (mkBind hCk2 (liftLt hCk3_self (hE1.trans hE2) hpropLt3) h3).1
          | false =>
            rw [ite_eq_right Bool.false_ne_true] at hs2
            obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
            obtain ⟨⟨r, ck3⟩, h3, hs2⟩ := bind_eq_ok hs2
            cases r with
            | Err _ =>
              cases Result.ok_injective hs2
              exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq; exact hFinish (mkConstAny hCk2 h3)⟩
            | Ok val =>
              obtain ⟨hCk3', hE3, hval3⟩ := mkConst hCk2 h3
              obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
              obtain ⟨⟨iff, t5⟩, h4, hs2⟩ := bind_eq_ok hs2
              have har5 : ∀ z ∈ s5.val, z.val < termLen ck3.en.t.scope := by
                cases Result.ok_injective hs5; intro z hz; simp [Array.val_to_slice, Array.make] at hz; rcases hz with rfl | rfl
                · exact liftLt hCk1 (hE2.trans hE3) ha1
                · exact liftLt hCk2 hE3 hb15
              obtain ⟨hCk3a, hE3a, hiff⟩ := mkApps hCk3' hval3 har5 h4
              obtain ⟨b16, _, hs2⟩ := bind_eq_ok hs2
              cases b16 with
              | true =>
                rw [ite_eq_left rfl] at hs2
                obtain ⟨⟨x, ck4⟩, h5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk4, hE4, _⟩ := mkLoc hCk3a (liftLt hCk1 (hE2.trans (hE3.trans hE3a)) ha1) h5
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨ab, ck5⟩, h6, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk5, hE5, hab5⟩ := mkBind hCk4 (liftLt hCk2 (hE3.trans (hE3a.trans hE4)) hb15) h6
                obtain ⟨⟨y, ck6⟩, h7, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk6, hE6, _⟩ := mkLoc hCk5 (liftLt hCk2 (hE3.trans (hE3a.trans (hE4.trans hE5))) hb15) h7
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨ba, ck7⟩, h8, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk7, hE7, hba7⟩ := mkBind hCk6
                  (liftLt hCk1 (hE2.trans (hE3.trans (hE3a.trans (hE4.trans (hE5.trans hE6))))) ha1) h8
                obtain ⟨⟨hh, ck8⟩, h9, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk8, hE8, _⟩ := mkLoc hCk7 (liftLt hCk5 (hE6.trans hE7) hab5) h9
                obtain ⟨⟨hk, ck9⟩, h10, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk9, hE9, _⟩ := mkLoc hCk8 (liftLt hCk7 hE8 hba7) h10
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨_, ck10⟩, h11, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
                cases Sum.inr.inj hq
                exact hFinish (mkBind hCk9
                  (liftLt hCk3a (hE4.trans (hE5.trans (hE6.trans (hE7.trans (hE8.trans hE9))))) hiff) h11).1
              | false =>
                rw [ite_eq_right Bool.false_ne_true] at hs2
                obtain ⟨⟨hh, ck4⟩, h5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hCk4, hE4, _⟩ := mkLoc hCk3a hiff h5
                obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨r1, ck5⟩, h6, hs2⟩ := bind_eq_ok hs2
                cases r1 with
                | Err _ =>
                  cases Result.ok_injective hs2
                  exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq; exact hFinish (mkConstAny hCk4 h6)⟩
                | Ok val1 =>
                  obtain ⟨hCk5, hE5, hval1_5⟩ := mkConst hCk4 h6
                  obtain ⟨s7, hs7, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨⟨eq, t6⟩, h7, hs2⟩ := bind_eq_ok hs2
                  have har7 : ∀ z ∈ s7.val, z.val < termLen ck5.en.t.scope := by
                    cases Result.ok_injective hs7; intro z hz; simp [Array.val_to_slice, Array.make] at hz; rcases hz with rfl | rfl | rfl
                    · exact liftLt hCk3_self hCk5.1 hpropLt3
                    · exact liftLt hCk1 (hE2.trans (hE3.trans (hE3a.trans (hE4.trans hE5)))) ha1
                    · exact liftLt hCk2 (hE3.trans (hE3a.trans (hE4.trans hE5))) hb15
                  obtain ⟨hCk5a, _, heq5a⟩ := mkApps hCk5 hval1_5 har7 h7
                  obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨⟨_, ck6⟩, h8, hs2⟩ := bind_eq_ok hs2
                  cases Result.ok_injective hs2
                  refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
                  cases Sum.inr.inj hq
                  exact hFinish (mkBind hCk5a heq5a h8).1
        | inr p =>
          cases Result.ok_injective hs2S3
          exact ⟨fun _ hq => (by cases hq), fun r' ck' hq => hs3Post.2 r' ck' hq⟩
      cases s2 with
      | inl t4 =>
        have ht4 := hs2Post.1 t4 rfl; subst ht4
        obtain ⟨⟨a, ck1⟩, h1, hs1⟩ := bind_eq_ok hs1S2
        obtain ⟨hCk1, hE1, ha1⟩ := mkLoc hCk3_self hsortLt3 h1
        obtain ⟨compared, _, hs1⟩ := bind_eq_ok hs1
        cases compared with
        | true =>
          rw [ite_eq_left rfl] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨_, ck2⟩, h2, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
          cases Sum.inr.inj hq
          exact hFinish (mkBind hCk1 (liftLt hCk3_self hE1 hpropLt3) h2).1
        | false =>
          rw [ite_eq_right Bool.false_ne_true] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨⟨r, ck2⟩, h2, hs1⟩ := bind_eq_ok hs1
          cases r with
          | Err _ =>
            cases Result.ok_injective hs1
            exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq; exact hFinish (mkConstAny hCk1 h2)⟩
          | Ok val =>
            obtain ⟨hCk2, hE2, hval2⟩ := mkConst hCk1 h2
            obtain ⟨⟨ne, t5⟩, h3, hs1⟩ := bind_eq_ok hs1
            obtain ⟨hCk2a, hE2a, hne⟩ := mkApp hCk2 hval2 (liftLt hCk1 hE2 ha1) h3
            obtain ⟨b12, _, hs1⟩ := bind_eq_ok hs1
            cases b12 with
            | true =>
              rw [ite_eq_left rfl] at hs1
              obtain ⟨⟨x, ck3⟩, h4, hs1⟩ := bind_eq_ok hs1
              obtain ⟨hCk3', hE3, _⟩ := mkLoc hCk2a (liftLt hCk1 (hE2.trans hE2a) ha1) h4
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨_, ck4⟩, h5, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1
              refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
              cases Sum.inr.inj hq
              exact hFinish (mkBind hCk3' (liftLt hCk2a hE3 hne) h5).1
            | false =>
              rw [ite_eq_right Bool.false_ne_true] at hs1
              obtain ⟨⟨hh, ck3⟩, h4, hs1⟩ := bind_eq_ok hs1
              obtain ⟨hCk3', hE3, _⟩ := mkLoc hCk2a hne h4
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨_, ck4⟩, h5, hs1⟩ := bind_eq_ok hs1
              cases Result.ok_injective hs1
              refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
              cases Sum.inr.inj hq
              exact hFinish (mkBind hCk3' (liftLt hCk1 (hE2.trans (hE2a.trans hE3)) ha1) h5).1
      | inr p =>
        cases Result.ok_injective hs1S2
        exact ⟨fun _ hq => (by cases hq), fun r' ck' hq => hs2Post.2 r' ck' hq⟩
    cases s1 with
    | inl t4 =>
      have ht4 := hs1Post.1 t4 rfl; subst ht4
      obtain ⟨⟨a, ck1⟩, h1, hs⟩ := bind_eq_ok hsS1
      obtain ⟨hCk1, hE1, ha1⟩ := mkLoc hCk3_self hsortLt3 h1
      obtain ⟨⟨x, ck2⟩, h2, hs⟩ := bind_eq_ok hs
      obtain ⟨hCk2, hE2, hx2⟩ := mkLoc hCk1 ha1 h2
      obtain ⟨compared, _, hs⟩ := bind_eq_ok hs
      cases compared with
      | true =>
        rw [ite_eq_left rfl] at hs
        obtain ⟨⟨y, ck3⟩, h3, hs⟩ := bind_eq_ok hs
        obtain ⟨hCk3', hE3, _⟩ := mkLoc hCk2 (liftLt hCk1 hE2 ha1) h3
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨_, ck4⟩, h4, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
        cases Sum.inr.inj hq
        exact hFinish (mkBind hCk3' (liftLt hCk3_self (hE1.trans (hE2.trans hE3)) hpropLt3) h4).1
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hs
        obtain ⟨_, _, hs⟩ := bind_eq_ok hs
        obtain ⟨⟨r, ck3⟩, h3, hs⟩ := bind_eq_ok hs
        cases r with
        | Err _ =>
          cases Result.ok_injective hs
          exact ⟨fun _ hq => (by cases hq), fun _ _ hq => by cases Sum.inr.inj hq; exact hFinish (mkConstAny hCk2 h3)⟩
        | Ok val =>
          obtain ⟨hCk3', hE3, hval3⟩ := mkConst hCk2 h3
          obtain ⟨s3, hs3, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨r1, t5⟩, h4, hs⟩ := bind_eq_ok hs
          have har3 : ∀ z ∈ s3.val, z.val < termLen ck3.en.t.scope := by
            cases Result.ok_injective hs3; intro z hz; simp [Array.val_to_slice, Array.make] at hz; rcases hz with rfl | rfl
            · exact liftLt hCk1 (hE2.trans hE3) ha1
            · exact liftLt hCk2 hE3 hx2
          obtain ⟨hCk3a, _, hr1⟩ := mkApps hCk3' hval3 har3 h4
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨_, ck4⟩, h5, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          refine ⟨fun _ hq => (by cases hq), fun r' ck' hq => ?_⟩
          cases Sum.inr.inj hq
          exact hFinish (mkBind hCk3a hr1 h5).1
    | inr p =>
      cases Result.ok_injective hsS1
      exact ⟨fun _ hq => (by cases hq), fun r' ck' hq => hs1Post.2 r' ck' hq⟩
  cases s with
  | inl t4 =>
    have ht4 := hsPost.1 t4 rfl; subst ht4
    obtain ⟨_, _, h⟩ := bind_eq_ok hS
    exact checker_named_const_priv_ext_any hCk3 h
  | inr p =>
    have hPost := hsPost.2
    cases Result.ok_injective hS
    exact hPost res ck' rfl


/-- `builtins.expected_type` preserves `CheckerPrivExt` on every return. A refusal comes from a failed `named_const`
lookup, which returns its input checker. -/
theorem builtins_expected_type_priv_ext {t₀ : term.Terms} {ck ck' : check.Checker}
    {nm : Str} {u : U32} {res : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hCk : CheckerPrivExt t₀ ck)
    (h : builtins.expected_type ck nm u = Result.ok (res, ck')) :
    CheckerPrivExt t₀ ck' := by
  rw [ExpC.split] at h
  obtain ⟨⟨one, t⟩, hsucc, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, hprop, h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, htype, h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, hsort, h⟩ := bind_eq_ok h
  have hE0 := TermsPrivExt.of_base hCk.1.1 hCk.1.2.1 hCk.1.2.2.1
  have hEt := terms_succ_priv_ext hE0 hsucc
  obtain ⟨hEt1, hpropLt1⟩ := terms_node_priv_ext hEt hprop (r := .sort 0#u32) rfl
  obtain ⟨hEt2, htypeLt2⟩ := terms_node_priv_ext hEt1 htype (r := .sort one) rfl
  obtain ⟨hEt3, hsortLt3⟩ := terms_node_priv_ext hEt2 hsort (r := .sort u) rfl
  obtain ⟨_, hx12, _, _⟩ := terms_node_store_ok hEt1.1 htype
  obtain ⟨_, hx23, _, _⟩ := terms_node_store_ok hEt2.1 hsort
  have hle12 := arenaLen_le_of_extends hEt1.1.terms.store.packed hEt2.1.terms.store.packed hx12.packed
  have hle23 := arenaLen_le_of_extends hEt2.1.terms.store.packed hEt3.1.terms.store.packed hx23.packed
  have hpropLt3 : prop.val < termLen t3.scope :=
    Nat.lt_of_lt_of_le hpropLt1 (hle12.trans hle23)
  have hCk3 : CheckerPrivExt t₀ { ck with en := { ck.en with t := t3 } } :=
    checkerPrivExt_set_t hCk hEt3
  have hGrow : ∀ {cA cB : check.Checker} {x : U32},
      CheckerPrivExt t₀ cA → TermsPrivExt cA.en.t cB.en.t →
      x.val < termLen cA.en.t.scope → x.val < termLen cB.en.t.scope :=
    fun hA hAB hx => lt_of_priv_ext hAB hx hA.1.1.terms.store
  -- Helper: track `CheckerPrivExt t3 c` (which gives both `CheckerPrivExt t₀ c` and `TermsPrivExt t3 c.en.t`!).
  have hCk3_self : CheckerPrivExt t3 { ck with en := { ck.en with t := t3 } } :=
    ⟨TermsPrivExt.of_base hEt3.1 hEt3.2.1 hEt3.2.2.1, hCk3.2⟩
  have hFinish : ∀ {c : check.Checker}, CheckerPrivExt t3 c → CheckerPrivExt t₀ c :=
    fun hc => ⟨hCk3.1.trans hc.1, hc.2⟩
  let mkLoc := @exp_mkLoc t3
  let mkConst := @exp_mkConst t3
  let mkConstAny := @exp_mkConstAny t3
  let mkBind := @exp_mkBind t3
  let mkApps := @exp_mkApps t3
  let mkApp := @exp_mkApp t3
  have liftLt : ∀ {c1 c2 : check.Checker} {x : U32},
      CheckerPrivExt t3 c1 → TermsPrivExt c1.en.t c2.en.t →
      x.val < termLen c1.en.t.scope → x.val < termLen c2.en.t.scope :=
    fun h1 h12 hx => lt_of_priv_ext h12 hx h1.1.1.terms.store
  -- Now walk the branches of `builtins.expected_type`:
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  cases b with
  | true => rw [ite_eq_left rfl] at h; cases Result.ok_injective h; exact hCk3
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨b1, _, h⟩ := bind_eq_ok h
  cases b1 with
  | true => rw [ite_eq_left rfl] at h; cases Result.ok_injective h; exact hCk3
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨b2, _, h⟩ := bind_eq_ok h
  cases b2 with
  | true => rw [ite_eq_left rfl] at h; cases Result.ok_injective h; exact hCk3
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨b3, _, h⟩ := bind_eq_ok h
  cases b3 with
  | true => rw [ite_eq_left rfl] at h; cases Result.ok_injective h; exact hCk3
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨b4, _, h⟩ := bind_eq_ok h
  cases b4 with
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact checker_named_const_priv_ext_any hCk3 h
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨b5, _, h⟩ := bind_eq_ok h
  cases b5 with
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact checker_named_const_priv_ext_any hCk3 h
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  obtain ⟨b6, _, h⟩ := bind_eq_ok h
  cases b6 with
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ck1⟩, hnc, h⟩ := bind_eq_ok h
    cases r with
    | Err _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hFinish (mkConstAny hCk3_self hnc)
    | Ok val =>
      obtain ⟨hCk1, _, hval1⟩ := mkConst hCk3_self hnc
      obtain ⟨⟨x, ck2⟩, hloc, h⟩ := bind_eq_ok h
      obtain ⟨hCk2, h12, _⟩ := mkLoc hCk1 hval1 hloc
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, ck3⟩, hbn, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact hFinish (mkBind hCk2 (liftLt hCk1 h12 hval1) hbn).1
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at h
    exact expected_type_b7Tail_priv_ext hCk3 hpropLt3 hsortLt3 h

#decompose builtins.validate ValC.split
  afterLets (branch 0 (branch 1 (branch 1 (branch 1 (full))))) => ValC.someShape

private theorem builtins_validate_someShape_priv_ext {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} {nm : Str} {p : Usize × builtins.Shape}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : ValC.someShape t ev ctx d nm p = Result.ok (r, t')) :
    TermsPrivExt t t' := by
  have hBase := TermsPrivExt.of_base hok hlw hinst
  unfold ValC.someShape at h
  rcases p with ⟨arity, shape2⟩
  change (if (d.params.len != arity) = true then _ else _) = _ at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hBase
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases s1 with
  | inr p1 =>
    -- Every `Sum.inr` return from the `shape2` match refuses with the original terms:
    have hErr : ∀ r1 t1', p1 = (r1, t1') → t1' = t := by
      intro r1 t1' hEq
      cases shape2 with
      | Inductive np ni expected =>
        dsimp only at hs1
        split at hs1
        · split at hs1
          · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
          split at hs1
          · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
          obtain ⟨bAll, _, hs1⟩ := bind_eq_ok hs1
          cases bAll with
          | true => rw [ite_eq_left rfl] at hs1; rw [hEq] at hs1; cases Result.ok_injective hs1
          | false =>
            rw [ite_eq_right Bool.false_ne_true] at hs1
            iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
        · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
      | Constructor parent np nf =>
        dsimp only at hs1
        split at hs1
        · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
          split at hs1
          · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
          split at hs1
          · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
          · rw [hEq] at hs1; cases Result.ok_injective hs1
        · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
      | Axiom =>
        dsimp only at hs1
        split at hs1
        · rw [hEq] at hs1; cases Result.ok_injective hs1
        · iterate 5 obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          rw [hEq] at hs1; cases Sum.inr.inj (Result.ok_injective hs1); rfl
    have hp1 := hErr p1.1 p1.2 rfl
    cases Result.ok_injective h
    have hp1' : t' = t := hp1
    rw [hp1']
    exact hBase
  | inl _ =>
    obtain ⟨⟨t1, u⟩, ht1, h⟩ := bind_eq_ok h
    have hEt1 : TermsPrivExt t t1 := by
      split at ht1
      · obtain ⟨_, _, ht1⟩ := bind_eq_ok ht1
        obtain ⟨⟨_, t2⟩, hlv, ht1⟩ := bind_eq_ok ht1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht1)
        exact terms_level_priv_ext hBase hlv
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ht1)
        exact hBase
    obtain ⟨⟨t2, _⟩, htake, h⟩ := bind_eq_ok h
    unfold core.mem.take at htake
    obtain ⟨_, _, htake⟩ := bind_eq_ok htake
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective htake)
    obtain ⟨s2, _, h⟩ := bind_eq_ok h
    obtain ⟨v, _, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨ck, hck, h⟩ := bind_eq_ok h
    obtain ⟨⟨r, ck1⟩, hsig, h⟩ := bind_eq_ok h
    obtain ⟨⟨t3, _⟩, hparts, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    unfold check.Checker.into_parts nbe.Engine.into_parts at hparts
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective hparts)
    unfold check.Checker.new check.Checker.with_safety at hck
    obtain ⟨_, _, hck⟩ := bind_eq_ok hck
    obtain ⟨en, hen, hck⟩ := bind_eq_ok hck
    cases Result.ok_injective hck
    have hf := engine_new_fields hen
    have hCk0 : CheckerPrivExt t { en := en, gadgets := none } :=
      ⟨by rw [hf.1]; exact hEt1, fun _ hp => by rw [hf.2.2.2.2.2.2.1] at hp; cases hp⟩
    unfold builtins.check_signature at hsig
    obtain ⟨⟨rExp, ckExp⟩, hexp, hsig⟩ := bind_eq_ok hsig
    cases rExp with
    | Err _ =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsig)
      exact (builtins_expected_type_priv_ext hCk0 hexp).1
    | Ok val =>
      obtain ⟨b, _, hsig⟩ := bind_eq_ok hsig
      cases b with
      | true =>
        rw [ite_eq_left rfl] at hsig
        cases Result.ok_injective hsig
        exact (builtins_expected_type_priv_ext hCk0 hexp).1
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hsig
        iterate 5 obtain ⟨_, _, hsig⟩ := bind_eq_ok hsig
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hsig)
        exact (builtins_expected_type_priv_ext hCk0 hexp).1


/-- `builtins.validate` preserves `TermsPrivExt t t'` on every return, for ALL
declarations (including prelude reserved axioms `propext`, `Classical.choice`, `Quot.sound`,
`Lean.trustCompiler`, and reserved inductives/constructors). -/
theorem builtins_validate_priv_ext {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) :
    TermsPrivExt t t' := by
  have hBase := TermsPrivExt.of_base hok hlw hinst
  rw [ValC.split] at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨quotient1, _, h⟩ := bind_eq_ok h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have hsEq : ∀ p, s = Sum.inr p → p.2 = t := by
    intro p hp
    cases quotient1 with
    | true => rw [ite_eq_left rfl] at hs; rw [hp] at hs; cases Result.ok_injective hs
    | false =>
      cases shape with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        rw [hp] at hs; cases Sum.inr.inj (Result.ok_injective hs); rfl
      | some sh =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        rw [hp] at hs; cases Result.ok_injective hs
  cases s with
  | inr p =>
    have hp := hsEq p rfl
    cases Result.ok_injective h
    dsimp only at hp
    rw [hp]; exact hBase
  | inl shape1 =>
    cases hdu : d.unsafe_ with
    | true =>
      simp only [hdu, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hBase
    | false =>
    simp only [hdu, Bool.false_eq_true, ↓reduceIte] at h
    cases hdp : d.partial with
    | true =>
      simp only [hdp, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hBase
    | false =>
    simp only [hdp, Bool.false_eq_true, ↓reduceIte] at h
    cases shape1 with
    | none =>
      obtain ⟨b, _, h⟩ := bind_eq_ok h
      cases b with
      | true => rw [ite_eq_left rfl] at h; cases Result.ok_injective h; exact hBase
      | false => rw [ite_eq_right Bool.false_ne_true] at h; obtain ⟨_, _, h⟩ := bind_eq_ok h; obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hBase
    | some p =>
      exact builtins_validate_someShape_priv_ext hok hlw hinst h

/-! ### 3. `WorldExtends` and `Derives` Arena Restriction (`t₁ → t₀`) -/

private theorem staticWorld_level_eq_of_lt {t₀ t₁ : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    (hlw0 : LevelArenaWF t₀.u.levels) (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {l : U32} (hl : l.val < arenaLen t₀.u.levels) :
    (staticWorld t₁ ev ctx kn).level l = (staticWorld t₀ ev ctx kn).level l := by
  obtain ⟨u, hu0⟩ := lvlEval_exists hlw0 l.val l rfl hl
  have hu1 : LvlEval (arenaCell t₁.u.levels) l u := hu0.mono hxL
  unfold staticWorld; dsimp only
  have h0 : ∃ u', LvlEval (arenaCell t₀.u.levels) l u' := ⟨u, hu0⟩
  have h1 : ∃ u', LvlEval (arenaCell t₁.u.levels) l u' := ⟨u, hu1⟩
  simp only [h0, h1, ↓reduceDIte]
  congr 1
  exact LvlEval.functional h1.choose_spec (h0.choose_spec.mono hxL)

/-- Extending `Terms` privately yields `WorldExtends` on `staticWorld`. -/
theorem staticWorld_extends_of_priv_ext {t₀ t₁ : term.Terms}
    {ev : env.Environment} {ctx : synthetic.Context} {kn : nbe.Known}
    {rows : U32 → Option env.Decl}
    (hExt : TermsPrivExt t₀ t₁)
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows) :
    WorldExtends (staticWorld t₀ ev ctx kn) (staticWorld t₁ ev ctx kn) := by
  have hxN : TermArenasExtend t₀.scope t₁.scope := hExt.2.2.2.2.2.1
  have hxL : ArenaExtends t₀.u.levels t₁.u.levels := hExt.2.2.2.2.2.2.1
  have hAuth : ∀ n, (staticWorld t₀ ev ctx kn).authorized n ↔ (staticWorld t₁ ev ctx kn).authorized n := by
    intro n
    unfold staticWorld; dsimp only
    exact ⟨fun ⟨a, b⟩ => ⟨a, (nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL).mpr b⟩,
           fun ⟨a, b⟩ => ⟨a, (nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL).mp b⟩⟩
  have hNat : ∀ n op, (staticWorld t₀ ev ctx kn).natOp n = some op → (staticWorld t₁ ev ctx kn).natOp n = some op := by
    intro n op h
    have e : (staticWorld t₁ ev ctx kn).natOp n = (staticWorld t₀ ev ctx kn).natOp n := rfl
    rw [e]; exact h
  refine ⟨?node, ?src, ?level, fun _ _ h => h, rfl, hNat, fun n h => (hAuth n).mp h⟩
  case node =>
    intro e n h
    unfold staticWorld at h ⊢
    dsimp only at h ⊢
    exact hxN.cells e.val n h
  case src =>
    intro l u h
    unfold staticWorld at h ⊢
    dsimp only at h ⊢
    exact hxL l.val u h
  case level =>
    intro l u h
    unfold staticWorld at h ⊢
    dsimp only at h ⊢
    by_cases hex0 : ∃ u', LvlEval (arenaCell t₀.u.levels) l u'
    · rw [dite_eq_left hex0] at h
      have hu0 : LvlEval (arenaCell t₀.u.levels) l u := by
        rw [Option.some.injEq] at h; rw [← h]; exact hex0.choose_spec
      have hex1 : ∃ u', LvlEval (arenaCell t₁.u.levels) l u' := ⟨u, hu0.mono hxL⟩
      rw [dite_eq_left hex1]
      congr 1
      exact LvlEval.functional hex1.choose_spec (hu0.mono hxL)
    · rw [dite_eq_right hex0] at h; exact absurd h (by simp)

mutual
def InBaseVal (N : Nat) : CVal → Prop
  | .sort _ => True
  | .nat _ => True
  | .unused => True
  | .str e => e.val < N
  | .lam d σ b => d.val < N ∧ b.val < N ∧ InBaseEnv N σ
  | .pi d σ b => d.val < N ∧ b.val < N ∧ InBaseEnv N σ
  | .lamType D σ b => InBaseVal N D ∧ b.val < N ∧ InBaseEnv N σ
  | .neutral h args => InBaseHead N h ∧ InBaseList N args

def InBaseHead (N : Nat) : CHead → Prop
  | .rigid _ ty => InBaseVal N ty
  | .loc _ _ ty v => InBaseVal N ty ∧ ∀ e, v = some e → e.val < N
  | .const _ _ _ => True
  | .proj _ _ recv => InBaseVal N recv
  | .stuck fn => InBaseVal N fn
  | .letVal v ty => InBaseVal N v ∧ InBaseVal N ty

def InBaseEnv (N : Nat) : CEnv → Prop
  | .mk _ cs => InBaseOptList N cs

def InBaseList (N : Nat) : List CVal → Prop
  | [] => True
  | v :: vs => InBaseVal N v ∧ InBaseList N vs

def InBaseOptList (N : Nat) : List (Option CVal) → Prop
  | [] => True
  | none :: vs => InBaseOptList N vs
  | some v :: vs => InBaseVal N v ∧ InBaseOptList N vs
end

private theorem inBaseList_iff {N : Nat} : ∀ {xs : List CVal},
    InBaseList N xs ↔ ∀ a ∈ xs, InBaseVal N a
  | [] => ⟨fun _ _ h => (by cases h), fun _ => trivial⟩
  | v :: vs =>
    ⟨fun ⟨hv, hvs⟩ a ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hv
      · exact inBaseList_iff.mp hvs a ha,
     fun h => ⟨h v (.head _), inBaseList_iff.mpr fun a ha => h a (.tail _ ha)⟩⟩

private theorem inBaseList_append {N : Nat} {xs ys : List CVal}
    (hx : InBaseList N xs) (hy : InBaseList N ys) : InBaseList N (xs ++ ys) :=
  inBaseList_iff.mpr fun a ha => by
    rcases List.mem_append.mp ha with h | h
    · exact inBaseList_iff.mp hx a h
    · exact inBaseList_iff.mp hy a h

private theorem inBaseList_take {N : Nat} {xs : List CVal} (k : Nat) (hx : InBaseList N xs) :
    InBaseList N (xs.take k) :=
  inBaseList_iff.mpr fun a ha => inBaseList_iff.mp hx a (List.mem_of_mem_take ha)

private theorem inBaseList_drop {N : Nat} {xs : List CVal} (k : Nat) (hx : InBaseList N xs) :
    InBaseList N (xs.drop k) :=
  inBaseList_iff.mpr fun a ha => inBaseList_iff.mp hx a (List.mem_of_mem_drop ha)

private theorem inBaseOptList_get {N : Nat} : ∀ {cs : List (Option CVal)} {i : Nat} {v : CVal},
    InBaseOptList N cs → cs[i]? = some (some v) → InBaseVal N v
  | [], _, _, _, h => by simp at h
  | none :: _, 0, _, _, h => by simp at h
  | some w :: _, 0, _, ⟨hw, _⟩, h => by simp at h; subst h; exact hw
  | none :: cs, i + 1, v, hcs, h => inBaseOptList_get (cs := cs) (i := i) hcs (by simpa using h)
  | some _ :: cs, i + 1, v, ⟨_, hcs⟩, h => inBaseOptList_get (cs := cs) (i := i) hcs (by simpa using h)

private theorem inBaseEnv_cell {N : Nat} : ∀ {σ : CEnv} {i : Nat} {v : CVal},
    InBaseEnv N σ → σ.cell i = some v → InBaseVal N v
  | .mk _ cs, i, v, hcs, h => by
    unfold CEnv.cell CEnv.cells at h
    cases hg : cs[i]? with
    | none => rw [hg] at h; cases h
    | some o => rw [hg] at h; cases o <;> simp at h; subst h; exact inBaseOptList_get hcs hg

private theorem inBaseEnv_push {N : Nat} {σ : CEnv} {v : CVal}
    (hσ : InBaseEnv N σ) (hv : InBaseVal N v) : InBaseEnv N (σ.push v) := by
  cases σ with
  | mk s cs => exact ⟨hv, hσ⟩

private theorem inBaseEnv_of_isRoot {N : Nat} {σ : CEnv} {ps : List U32} {us : List Lvl}
    (h : σ.IsRoot ps us) : InBaseEnv N σ := by
  cases σ with
  | mk s cs =>
    have hc : cs = [] := h.1
    subst hc; trivial

private theorem inBaseEnv_restricts {N : Nat} {σ σ' : CEnv}
    (hσ : InBaseEnv N σ) (hr : σ'.Restricts σ) : InBaseEnv N σ' := by
  have hCell : ∀ i v, σ'.cell i = some v → InBaseVal N v := fun i v hc =>
    inBaseEnv_cell hσ (hr.2 i v hc)
  cases σ' with
  | mk s cs =>
    have goL : ∀ (ls : List (Option CVal)),
        (∀ (j : Nat) v, ls[j]? = some (some v) → InBaseVal N v) → InBaseOptList N ls := by
      intro ls
      induction ls with
      | nil => intro _; trivial
      | cons o ls ih =>
        intro h
        cases o with
        | none => exact ih (fun j v hj => h (j + 1) v hj)
        | some x => exact ⟨h 0 x rfl, ih (fun j v hj => h (j + 1) v hj)⟩
    exact goL cs (fun j v hj => hCell j v (by unfold CEnv.cell CEnv.cells; rw [hj]; rfl))

private def InBaseTag (N : Nat) : (k : TagKind) → k.Code → Prop
  | .val => InBaseVal N
  | .head => InBaseHead N
  | .spine => InBaseList N
  | .env => InBaseEnv N
  | .cells => InBaseOptList N

private theorem inBaseTag_tagRel {N : Nat} {P : U32 → nbe.Class → Prop}
    {k : TagKind} {c c' : k.Code} (hr : TagRel P k c c') : InBaseTag N k c → InBaseTag N k c' := by
  induction hr with
  | neutral _ _ ih1 ih2 => intro ⟨ha, hb⟩; exact ⟨ih1 ha, ih2 hb⟩
  | lam _ ih => intro ⟨ha, hb, hc⟩; exact ⟨ha, hb, ih hc⟩
  | pi _ ih => intro ⟨ha, hb, hc⟩; exact ⟨ha, hb, ih hc⟩
  | lamType _ _ ih1 ih2 => intro ⟨ha, hb, hc⟩; exact ⟨ih1 ha, hb, ih2 hc⟩
  | sort | nat | unused | const _ _ | nil | cellsNil => intro _; trivial
  | str => intro h; exact h
  | rigid _ ih | proj _ ih | stuck _ ih | env _ ih | none _ ih => intro h; exact ih h
  | loc _ ih => intro ⟨ha, hb⟩; exact ⟨ih ha, hb⟩
  | letVal _ _ ih1 ih2 => intro ⟨ha, hb⟩; exact ⟨ih1 ha, ih2 hb⟩
  | cons _ _ ih1 ih2 | some _ _ ih1 ih2 => intro ⟨ha, hb⟩; exact ⟨ih1 ha, ih2 hb⟩

private theorem tagRel_imp {P Q : U32 → nbe.Class → Prop} (hPQ : ∀ n c, P n c → Q n c)
    {k : TagKind} {c c' : k.Code} (h : TagRel P k c c') : TagRel Q k c c' := by
  induction h with
  | neutral _ _ ih1 ih2 => exact .neutral ih1 ih2
  | lam _ ih => exact .lam ih
  | pi _ ih => exact .pi ih
  | lamType _ _ ih1 ih2 => exact .lamType ih1 ih2
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused
  | rigid _ ih => exact .rigid ih
  | loc _ ih => exact .loc ih
  | const h1 h2 => exact .const (hPQ _ _ h1) (hPQ _ _ h2)
  | proj _ ih => exact .proj ih
  | stuck _ ih => exact .stuck ih
  | letVal _ _ ihv iht => exact .letVal ihv iht
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | env _ ih => exact .env ih
  | cellsNil => exact .cellsNil
  | none _ ih => exact .none ih
  | some _ _ ih1 ih2 => exact .some ih1 ih2

private theorem inBaseVal_tagVariant {N : Nat} {P : U32 → nbe.Class → Prop}
    {c c' : CVal} (h : TagVariant P c c') (hc : InBaseVal N c) : InBaseVal N c' :=
  inBaseTag_tagRel h hc

private theorem inBaseVal_bare {N : Nat} {h : CHead} (hh : InBaseHead N h) :
    InBaseVal N h.bare := by
  unfold CHead.bare; exact ⟨hh, trivial⟩

private theorem inBaseVal_snocApp {N : Nat} {c a : CVal}
    (hc : InBaseVal N c) (ha : InBaseVal N a) : InBaseVal N (c.snocApp a) := by
  unfold CVal.snocApp
  cases c with
  | neutral h args =>
    exact ⟨hc.1, inBaseList_append hc.2 ⟨ha, trivial⟩⟩
  | sort _ | nat _ | unused | str _ | lam _ _ _ | pi _ _ _ | lamType _ _ _ => exact hc

private theorem inBaseVal_rigidVar {N k : Nat} {ty : CVal} (h : InBaseVal N ty) :
    InBaseVal N (.rigidVar k ty) := ⟨h, trivial⟩

private theorem inBaseVal_natPredV {N : Nat} {W : Nbe.World}
    {x px : CVal} (h : NatPredV W x px) (hx : InBaseVal N x) : InBaseVal N px := by
  cases x with
  | nat k =>
    cases k with
    | zero => exact False.elim h
    | succ _ => rw [h]; trivial
  | neutral hd sp =>
    cases hd with
    | const _ _ cls =>
      cases cls with
      | Constructor =>
        cases sp with
        | nil => exact False.elim h
        | cons a tl =>
          cases tl with
          | nil => rw [h.2]; exact hx.2.1
          | cons _ _ => exact False.elim h
      | _ => exact False.elim h
    | _ => exact False.elim h
  | _ => exact False.elim h

/-- Context locals have handles `< N`. -/
def LocalsInBase (N : Nat) (Δ : Ctx) : Prop :=
  ∀ lid l, Δ.locals lid = some l → InBaseVal N l.ty ∧ ∀ e, l.value = some e → e.val < N

private theorem localsInBase_rescope {N : Nat} {Δ : Ctx} {ps : List U32} {sc : Nat} {u p : Bool}
    (h : LocalsInBase N Δ) : LocalsInBase N (Δ.rescope ps sc u p) := h

/-- Input positions of a `Form` lie in `t₀` (`< N`). -/
def FormInBase (N : Nat) : Form → Prop
  | .eval σ e _ => InBaseEnv N σ ∧ e.val < N
  | .apply f a _ => InBaseVal N f ∧ InBaseVal N a
  | .applySpine f args _ => InBaseVal N f ∧ InBaseList N args
  | .project s _ _ _ => InBaseVal N s
  | .strList _ _ _ => True
  | .strCtor s _ => InBaseVal N s
  | .stringType _ s _ => InBaseVal N s
  | .asNat v _ => InBaseVal N v
  | .whnf v _ => InBaseVal N v
  | .step v _ => InBaseVal N v
  | .iotaK _ _ _ m _ => InBaseVal N m
  | .iotaEta _ m _ => InBaseVal N m
  | .iotaLit m _ => InBaseVal N m
  | .iotaCheck _ _ _ _ pre m => InBaseList N pre ∧ InBaseVal N m
  | .quotCheck _ _ pre m => InBaseList N pre ∧ InBaseVal N m
  | .kCtor _ _ m _ => InBaseVal N m
  | .structEta _ m _ => InBaseVal N m
  | .etaProp ty _ _ targs _ => InBaseVal N ty ∧ InBaseList N targs
  | .etaFields m _ _ _ acc _ => InBaseVal N m ∧ InBaseVal N acc
  | .proofOnly _ _ targs => InBaseList N targs
  | .fieldsProofs T => InBaseVal N T
  | .instMany T args _ => InBaseVal N T ∧ InBaseList N args
  | .majorPremise _ _ pre _ => InBaseList N pre
  | .sameFamily a e => InBaseVal N a ∧ InBaseVal N e
  | .convArgs xs ys => InBaseList N xs ∧ InBaseList N ys
  | .conv x y => InBaseVal N x ∧ InBaseVal N y
  | .cong x y => InBaseVal N x ∧ InBaseVal N y
  | .congBody x y => InBaseVal N x ∧ InBaseVal N y
  | .congArgs xs ys => InBaseList N xs ∧ InBaseList N ys
  | .spines h xs ys => InBaseHead N h ∧ InBaseList N xs ∧ InBaseList N ys
  | .sigArg _ _ => True
  | .teleArg T _ _ => InBaseVal N T
  | .etaConv x y => InBaseVal N x ∧ InBaseVal N y
  | .etaConvFields x _ _ args => InBaseVal N x ∧ InBaseList N args
  | .etaConvUnder x y t => InBaseVal N x ∧ InBaseVal N y ∧ InBaseVal N t
  | .dom v _ => InBaseVal N v
  | .constType _ _ _ => True
  | .headTy _ h _ => InBaseHead N h
  | .infer _ σ e _ => InBaseEnv N σ ∧ e.val < N
  | .vtype _ v _ => InBaseVal N v
  | .inst p a _ => InBaseVal N p ∧ InBaseVal N a
  | .spine _ c T args _ => InBaseVal N c ∧ InBaseVal N T ∧ InBaseList N args
  | .level T _ => InBaseVal N T
  | .isProp T _ => InBaseVal N T
  | .propGuard _ D => InBaseVal N D
  | .projProp _ st _ => InBaseVal N st
  | .projType _ s st _ _ _ => InBaseVal N s ∧ InBaseVal N st
  | .projFields s _ _ _ _ T _ => InBaseVal N s ∧ InBaseVal N T
  | .checkValue _ σ v t => InBaseEnv N σ ∧ v.val < N ∧ t.val < N

/-- Output positions of a `Form` lie in `t₀` (`< N`). -/
def FormOutInBase (N : Nat) : Form → Prop
  | .eval _ _ v => InBaseVal N v
  | .apply _ _ r => InBaseVal N r
  | .applySpine _ _ r => InBaseVal N r
  | .project _ _ _ r => InBaseVal N r
  | .strList _ _ r => InBaseVal N r
  | .strCtor _ r => InBaseVal N r
  | .stringType _ _ τ => InBaseVal N τ
  | .whnf _ r => InBaseVal N r
  | .step _ r => InBaseVal N r
  | .iotaK _ _ _ _ m' => InBaseVal N m'
  | .iotaEta _ _ m' => InBaseVal N m'
  | .iotaLit _ m' => InBaseVal N m'
  | .kCtor _ _ _ c => InBaseVal N c
  | .structEta _ _ r => InBaseVal N r
  | .etaFields _ _ _ _ _ r => InBaseVal N r
  | .instMany _ _ R => InBaseVal N R
  | .majorPremise _ _ _ D => InBaseVal N D
  | .dom _ D => InBaseVal N D
  | .constType _ _ T => InBaseVal N T
  | .headTy _ _ τ => InBaseVal N τ
  | .infer _ _ _ τ => InBaseVal N τ
  | .vtype _ _ τ => InBaseVal N τ
  | .inst _ _ τ => InBaseVal N τ
  | .spine _ _ _ _ τ => InBaseVal N τ
  | .projType _ _ _ _ _ τ => InBaseVal N τ
  | .projFields _ _ _ _ _ _ R => InBaseVal N R
  | _ => True

/-- Every child of a decoded node has a handle in the term store. -/
theorem children_lt_of_storeOK {t : term.Terms} (hok : StoreOK t.u.levels t.scope)
    {e : U32} {nd : expr_ast.Node} (hc : termCell t.scope e.val = some nd) :
    match nd with
    | .App f a => f.val < termLen t.scope ∧ a.val < termLen t.scope
    | .Lam d b => d.val < termLen t.scope ∧ b.val < termLen t.scope
    | .Pi d b => d.val < termLen t.scope ∧ b.val < termLen t.scope
    | .Let ty v b => ty.val < termLen t.scope ∧ v.val < termLen t.scope ∧ b.val < termLen t.scope
    | .Proj _ _ s => s.val < termLen t.scope
    | _ => True := by
  have hlt := termCell_some_lt hok.terms.store.packed hc
  obtain ⟨raw, hraw⟩ := hok.terms.decodes e hlt
  cases hraw with
  | app hc' hf ha => rw [hc] at hc'; cases hc'; exact ⟨rawTermDenotes_lt hok.terms.store hf, rawTermDenotes_lt hok.terms.store ha⟩
  | lam hc' hd hb => rw [hc] at hc'; cases hc'; exact ⟨rawTermDenotes_lt hok.terms.store hd, rawTermDenotes_lt hok.terms.store hb⟩
  | pi hc' hd hb => rw [hc] at hc'; cases hc'; exact ⟨rawTermDenotes_lt hok.terms.store hd, rawTermDenotes_lt hok.terms.store hb⟩
  | letE hc' ht hv hb =>
    rw [hc] at hc'; cases hc'
    exact ⟨rawTermDenotes_lt hok.terms.store ht, rawTermDenotes_lt hok.terms.store hv, rawTermDenotes_lt hok.terms.store hb⟩
  | proj hc' hs => rw [hc] at hc'; cases hc'; exact rawTermDenotes_lt hok.terms.store hs
  | bound hc' | free hc' | sort hc' | const hc' | natLit hc' | strLit hc' => rw [hc] at hc'; cases hc'; trivial

/-- A node read at the extended store below the old store's length is the old store's node. The old store decodes:
`TermStoreWF` alone does not make a packed cell decode against its side arenas. Route: `hok0.decodes e he` gives the
cell at `t₀`, `hxN.cells` carries it to `t₁`, and `h1` fixes it. -/
private theorem node_down {L : verified_arena.Arena level_ast.Univ} {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hok0 : TermStoreOK L t₀.scope) (hxN : TermArenasExtend t₀.scope t₁.scope)
    {e : U32} {nd : expr_ast.Node} (he : e.val < termLen t₀.scope)
    (h1 : (staticWorld t₁ ev ctx kn).node e = some nd) :
    (staticWorld t₀ ev ctx kn).node e = some nd := by
  obtain ⟨raw, hr⟩ := hok0.decodes e he
  have hy : termCell t₀.scope e.val = some nd := by
    change termCell t₁.scope e.val = some nd at h1
    obtain ⟨y, hy0⟩ : ∃ y, termCell t₀.scope e.val = some y := by
      cases hr <;> exact ⟨_, ‹termCell t₀.scope ↑e = some _›⟩
    have hy1 := hxN.cells e.val y hy0
    rw [hy1] at h1
    rw [Option.some.inj h1] at hy0
    exact hy0
  exact hy

private theorem srcLevel_down {t₀ t₁ : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known}
    (hwf0 : ArenaWF t₀.u.levels) (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {l : U32} {u : level_ast.Univ} (hl : l.val < arenaLen t₀.u.levels)
    (h1 : (staticWorld t₁ ev ctx kn).srcLevel l = some u) :
    (staticWorld t₀ ev ctx kn).srcLevel l = some u := by
  obtain ⟨u0, h0⟩ := arenaCell_of_lt hwf0 hl
  have h1' := hxL l.val u0 h0
  change arenaCell t₁.u.levels l.val = some u at h1
  rw [h1'] at h1; cases h1; exact h0

private theorem levelUsesOnly_down {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hlw0 : LevelArenaWF t₀.u.levels) (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {ps : List U32} {l : U32} (h : (staticWorld t₁ ev ctx kn).LevelUsesOnly l ps)
    (hl : l.val < arenaLen t₀.u.levels) :
    (staticWorld t₀ ev ctx kn).LevelUsesOnly l ps := by
  induction h with
  | zero hc => exact .zero (srcLevel_down hlw0.mem hxL hl hc)
  | param hc hp => exact .param (srcLevel_down hlw0.mem hxL hl hc) hp
  | succ hc _ ih =>
    have hc0 := srcLevel_down hlw0.mem hxL hl hc
    have hear : _ < _ := hlw0.earlier _ _ hc0
    exact .succ hc0 (ih (by omega))
  | max hc _ _ iha ihb =>
    have hc0 := srcLevel_down hlw0.mem hxL hl hc
    obtain ⟨ha, hb⟩ : _ ∧ _ := hlw0.earlier _ _ hc0
    exact .max hc0 (iha (by omega)) (ihb (by omega))
  | imax hc _ _ iha ihb =>
    have hc0 := srcLevel_down hlw0.mem hxL hl hc
    obtain ⟨ha, hb⟩ : _ ∧ _ := hlw0.earlier _ _ hc0
    exact .imax hc0 (iha (by omega)) (ihb (by omega))

private theorem list_mapM_option_congr {α β : Type} {f g : α → Option β} :
    ∀ {xs : List α} {ys : List β},
      (∀ x ∈ xs, f x = g x) → xs.mapM f = some ys → xs.mapM g = some ys
  | [], _, _, h => h
  | x :: xs, ys, hfg, h => by
    rw [List.mapM_cons, hfg x (.head _)] at h
    rw [List.mapM_cons]
    cases hx : g x with
    | none => rw [hx] at h; cases h
    | some u =>
      rw [hx] at h
      cases hr : xs.mapM f with
      | none => rw [hr] at h; cases h
      | some us' =>
        rw [hr] at h
        have hih := list_mapM_option_congr (fun l hl => hfg l (.tail _ hl)) hr
        rw [hih]
        exact h

private theorem args_down {t₀ t₁ : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known}
    (hlw0 : LevelArenaWF t₀.u.levels) (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {us : expr_ast.universe_args.UniverseArgs} {ls : List Lvl}
    (hus : ∀ l ∈ UniverseArgs.toList us, l.val < arenaLen t₀.u.levels)
    (h : (staticWorld t₁ ev ctx kn).args us = some ls) :
    (staticWorld t₀ ev ctx kn).args us = some ls :=
  list_mapM_option_congr (fun l hl => staticWorld_level_eq_of_lt hlw0 hxL (hus l hl)) h

private theorem avoids_iff_of_lt {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hxN : TermArenasExtend t₀.scope t₁.scope)
    {e : U32} {i : Nat} (he : e.val < termLen t₀.scope) :
    Avoids (staticWorld t₀ ev ctx kn) e i ↔ Avoids (staticWorld t₁ ev ctx kn) e i := by
  constructor
  · intro h
    induction h with
    | bound hc hne => exact .bound (hxN.cells _ _ hc) hne
    | free hc => exact .free (hxN.cells _ _ hc)
    | sort hc => exact .sort (hxN.cells _ _ hc)
    | const hc => exact .const (hxN.cells _ _ hc)
    | nat hc => exact .nat (hxN.cells _ _ hc)
    | str hc => exact .str (hxN.cells _ _ hc)
    | app hc _ _ ih1 ih2 =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .app (hxN.cells _ _ hc) (ih1 hch.1) (ih2 hch.2)
    | lam hc _ _ ih1 ih2 =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .lam (hxN.cells _ _ hc) (ih1 hch.1) (ih2 hch.2)
    | pi hc _ _ ih1 ih2 =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .pi (hxN.cells _ _ hc) (ih1 hch.1) (ih2 hch.2)
    | letE hc _ _ _ ih1 ih2 ih3 =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .letE (hxN.cells _ _ hc) (ih1 hch.1) (ih2 hch.2.1) (ih3 hch.2.2)
    | proj hc _ ih =>
      have hch := children_lt_of_storeOK hok0 hc
      exact .proj (hxN.cells _ _ hc) (ih hch)
  · intro h
    induction h with
    | bound hc hne => exact .bound (node_down hok0.terms hxN he hc) hne
    | free hc => exact .free (node_down hok0.terms hxN he hc)
    | sort hc => exact .sort (node_down hok0.terms hxN he hc)
    | const hc => exact .const (node_down hok0.terms hxN he hc)
    | nat hc => exact .nat (node_down hok0.terms hxN he hc)
    | str hc => exact .str (node_down hok0.terms hxN he hc)
    | app hc _ _ ih1 ih2 =>
      have hc0 := node_down hok0.terms hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .app hc0 (ih1 hch.1) (ih2 hch.2)
    | lam hc _ _ ih1 ih2 =>
      have hc0 := node_down hok0.terms hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .lam hc0 (ih1 hch.1) (ih2 hch.2)
    | pi hc _ _ ih1 ih2 =>
      have hc0 := node_down hok0.terms hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .pi hc0 (ih1 hch.1) (ih2 hch.2)
    | letE hc _ _ _ ih1 ih2 ih3 =>
      have hc0 := node_down hok0.terms hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .letE hc0 (ih1 hch.1) (ih2 hch.2.1) (ih3 hch.2.2)
    | proj hc _ ih =>
      have hc0 := node_down hok0.terms hxN he hc
      have hch := children_lt_of_storeOK hok0 hc0
      exact .proj hc0 (ih hch)

private theorem lamsTo_down {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hxN : TermArenasExtend t₀.scope t₁.scope)
    {e b : U32} {k : Nat} (h : LamsTo (staticWorld t₁ ev ctx kn) e k b)
    (he : e.val < termLen t₀.scope) :
    LamsTo (staticWorld t₀ ev ctx kn) e k b ∧ b.val < termLen t₀.scope := by
  induction h with
  | zero => exact ⟨.zero, he⟩
  | succ hc _ ih =>
    have hc0 := node_down hok0.terms hxN he hc
    have hch := children_lt_of_storeOK hok0 hc0
    obtain ⟨hl, hb⟩ := ih hch.2
    exact ⟨.succ hc0 hl, hb⟩

private theorem pisTo_down {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hxN : TermArenasExtend t₀.scope t₁.scope)
    {e b : U32} {k : Nat} (h : PisTo (staticWorld t₁ ev ctx kn) e k b)
    (he : e.val < termLen t₀.scope) :
    PisTo (staticWorld t₀ ev ctx kn) e k b ∧ b.val < termLen t₀.scope := by
  induction h with
  | zero => exact ⟨.zero, he⟩
  | succ hc _ ih =>
    have hc0 := node_down hok0.terms hxN he hc
    have hch := children_lt_of_storeOK hok0 hc0
    obtain ⟨hl, hb⟩ := ih hch.2
    exact ⟨.succ hc0 hl, hb⟩

private theorem decl_to_rows {t : term.Terms} {ev : env.Environment} {ctx : synthetic.Context}
    {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hE : EnvOK t ev ctx rows) {n : U32} {d : DeclInfo}
    (hd : (staticWorld t ev ctx kn).decl n = some d) :
    ∃ r : env.Decl, rows n = some r ∧ d = declInfo r := by
  have hg := env_get_opt_rows hE.table n
  unfold staticWorld at hd
  dsimp only at hd
  by_cases hex : ∃ d : env.Decl, env.Environment.get_opt ev n = Result.ok (some d)
  · rw [dite_eq_left hex] at hd
    have hc : rows n = some hex.choose := Result.ok_injective (hg.symm.trans hex.choose_spec)
    exact ⟨hex.choose, hc, (Option.some.inj hd).symm⟩
  · rw [dite_eq_right hex] at hd
    cases hd

/-- Downward arena restriction for `AbsentArg` when `t₁` extends `t₀` on `nodes`. -/
theorem absentArg_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : TermArenasExtend t₀.scope t₁.scope)
    {n : U32} {i : Nat} (h : AbsentArg (staticWorld t₁ ev ctx kn) n i) :
    AbsentArg (staticWorld t₀ ev ctx kn) n i := by
  obtain ⟨d, val, hints, k, body, t, dom, rest, hd, hdk, hsafe, hlams, hik, havB, hpis, hpi, havR⟩ := h
  have hd0 : (staticWorld t₀ ev ctx kn).decl n = some d := hd
  have hDeclTyLt : d.ty.val < termLen t₀.scope := by
    obtain ⟨r, hr, rfl⟩ := decl_to_rows hE0 hd0
    obtain ⟨raw, hraw, _⟩ := hE0.tyClosed n r hr
    exact rawTermDenotes_lt hok0.terms.store hraw
  have hDeclValLt : val.val < termLen t₀.scope := by
    obtain ⟨r, hr, rfl⟩ := decl_to_rows hE0 hd0
    obtain ⟨raw, hraw, _⟩ := hE0.valueClosed n r val hints hr hdk
    exact rawTermDenotes_lt hok0.terms.store hraw
  obtain ⟨hlams0, hbodLt⟩ := lamsTo_down hok0 hxN hlams hDeclValLt
  obtain ⟨hpis0, htLt⟩ := pisTo_down hok0 hxN hpis hDeclTyLt
  have hpi0 := node_down hok0.terms hxN htLt hpi
  have hch := children_lt_of_storeOK hok0 hpi0
  exact ⟨d, val, hints, k, body, t, dom, rest, hd0, hdk, hsafe, hlams0, hik,
    (avoids_iff_of_lt hok0 hxN hbodLt).mpr havB, hpis0, hpi0, (avoids_iff_of_lt hok0 hxN hch.2).mpr havR⟩

private theorem restrict_named {W₁ : Nbe.World}
    {nd₀ : U32 → Option expr_ast.Node} {sl₀ : U32 → Option level_ast.Univ} {lv₀ : U32 → Option Lvl}
    {N : Nat} {n : U32} {ls : List Lvl} {v : CVal}
    (h : W₁.Named n ls v) :
    ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).Named n ls v ∧ InBaseVal N v := by
  obtain ⟨c, hf, hv⟩ := h
  exact ⟨⟨c, hf, hv⟩, by rw [hv]; exact ⟨trivial, trivial⟩⟩

private theorem restrict_natCtor {W₁ : Nbe.World}
    {nd₀ : U32 → Option expr_ast.Node} {sl₀ : U32 → Option level_ast.Univ} {lv₀ : U32 → Option Lvl}
    {N : Nat} {k : Nat} {c : CVal}
    (h : NatCtor W₁ k c) :
    NatCtor ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) k c ∧ InBaseVal N c := by
  cases k with
  | zero =>
    obtain ⟨z, hr, hn⟩ := h
    obtain ⟨hn0, hb⟩ := restrict_named (nd₀ := nd₀) (sl₀ := sl₀) (lv₀ := lv₀) (N := N) hn
    exact ⟨⟨z, hr, hn0⟩, hb⟩
  | succ k' =>
    obtain ⟨s, hr, cls, hf, hc⟩ := h
    exact ⟨⟨s, hr, cls, hf, hc⟩, by rw [hc]; exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩

private theorem restrict_natRes {W₁ : Nbe.World}
    {nd₀ : U32 → Option expr_ast.Node} {sl₀ : U32 → Option level_ast.Univ} {lv₀ : U32 → Option Lvl}
    {N : Nat} {op : native.Op} {x y : Nat} {r : CVal}
    (h : NativeResult W₁ op x y r) :
    NativeResult ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) op x y r ∧ InBaseVal N r := by
  cases op with
  | Beq =>
    unfold NativeResult at h ⊢
    by_cases hcmp : (x == y) = true
    · simp only [hcmp] at h ⊢
      obtain ⟨b, hr, hn⟩ := h
      obtain ⟨hn0, hb⟩ := restrict_named (nd₀ := nd₀) (sl₀ := sl₀) (lv₀ := lv₀) (N := N) hn
      exact ⟨⟨b, hr, hn0⟩, hb⟩
    · simp only [hcmp] at h ⊢
      obtain ⟨b, hr, hn⟩ := h
      obtain ⟨hn0, hb⟩ := restrict_named (nd₀ := nd₀) (sl₀ := sl₀) (lv₀ := lv₀) (N := N) hn
      exact ⟨⟨b, hr, hn0⟩, hb⟩
  | Ble =>
    unfold NativeResult at h ⊢
    by_cases hcmp : x ≤ y
    · simp only [hcmp, ↓reduceIte] at h ⊢
      obtain ⟨b, hr, hn⟩ := h
      obtain ⟨hn0, hb⟩ := restrict_named (nd₀ := nd₀) (sl₀ := sl₀) (lv₀ := lv₀) (N := N) hn
      exact ⟨⟨b, hr, hn0⟩, hb⟩
    · simp only [hcmp, ↓reduceIte] at h ⊢
      obtain ⟨b, hr, hn⟩ := h
      obtain ⟨hn0, hb⟩ := restrict_named (nd₀ := nd₀) (sl₀ := sl₀) (lv₀ := lv₀) (N := N) hn
      exact ⟨⟨b, hr, hn0⟩, hb⟩
  | _ => exact ⟨h, by rw [h]; trivial⟩

private theorem restrict_convEta_arm {W₀ : Nbe.World} {N : Nat}
    {Δ : Ctx} {d : U32} {σ : CEnv} {b : U32} {h : CHead} {args : List CVal}
    {t P dl dt bl bo tl tb : CVal} {k : Nat} {ps : List U32} {sc : Nat} {u pa : Bool}
    {dirD dirT dirB : Bool}
    (hLoc : LocalsInBase N Δ) (hl : InBaseVal N (.lam d σ b)) (hn : InBaseVal N (.neutral h args))
    (ih1 : LocalsInBase N Δ → InBaseVal N (.neutral h args) → Derives W₀ Δ (.vtype .io (.neutral h args) t) ∧ InBaseVal N t)
    (ih2 : LocalsInBase N Δ → InBaseVal N t → Derives W₀ Δ (.whnf t P) ∧ InBaseVal N P)
    (h3 : IsPi P)
    (ih3 : LocalsInBase N Δ → InBaseVal N (.lam d σ b) → Derives W₀ Δ (.dom (.lam d σ b) dl) ∧ InBaseVal N dl)
    (ih4 : LocalsInBase N Δ → InBaseVal N P → Derives W₀ Δ (.dom P dt) ∧ InBaseVal N dt)
    (ih5 : dirD = true → LocalsInBase N Δ → InBaseVal N dl ∧ InBaseVal N dt → Derives W₀ Δ (.conv dl dt) ∧ True)
    (ih6 : dirD = false → LocalsInBase N Δ → InBaseVal N dt ∧ InBaseVal N dl → Derives W₀ Δ (.conv dt dl) ∧ True)
    (h8 : σ.Below k) (h9 : (CVal.neutral h args).Below k) (h10 : P.Below k) (h11 : dl.Below k) (h12 : dt.Below k)
    (ih7 : LocalsInBase N Δ → InBaseVal N (.lam d σ b) ∧ InBaseVal N (.rigidVar k dl) → Derives W₀ Δ (.apply (.lam d σ b) (.rigidVar k dl) bl) ∧ InBaseVal N bl)
    (ih8 : LocalsInBase N Δ → InBaseVal N (.neutral h args) ∧ InBaseVal N (.rigidVar k dl) → Derives W₀ Δ (.apply (.neutral h args) (.rigidVar k dl) bo) ∧ InBaseVal N bo)
    (ih9 : LocalsInBase N (Δ.rescope ps sc u pa) → InBaseEnv N (σ.push (.rigidVar k dl)) ∧ b.val < N → Derives W₀ (Δ.rescope ps sc u pa) (.infer .full (σ.push (.rigidVar k dl)) b tl) ∧ InBaseVal N tl)
    (ih10 : LocalsInBase N (Δ.rescope ps sc u pa) → InBaseVal N bo → Derives W₀ (Δ.rescope ps sc u pa) (.vtype .full bo tb) ∧ InBaseVal N tb)
    (ih11 : dirT = true → LocalsInBase N Δ → InBaseVal N tl ∧ InBaseVal N tb → Derives W₀ Δ (.conv tl tb) ∧ True)
    (ih12 : dirT = false → LocalsInBase N Δ → InBaseVal N tb ∧ InBaseVal N tl → Derives W₀ Δ (.conv tb tl) ∧ True)
    (ih13 : dirB = true → LocalsInBase N Δ → InBaseVal N bl ∧ InBaseVal N bo → Derives W₀ Δ (.conv bl bo) ∧ True)
    (ih14 : dirB = false → LocalsInBase N Δ → InBaseVal N bo ∧ InBaseVal N bl → Derives W₀ Δ (.conv bo bl) ∧ True) :
    Derives W₀ Δ (.conv (.lam d σ b) (.neutral h args)) ∧
    Derives W₀ Δ (.conv (.neutral h args) (.lam d σ b)) := by
  have p_d1 := ih1 hLoc hn
  have p_d2 := ih2 hLoc p_d1.2
  have p_d3 := ih3 hLoc hl
  have p_d4 := ih4 hLoc p_d2.2
  have p_d7 := ih7 hLoc ⟨hl, inBaseVal_rigidVar p_d3.2⟩
  have p_d8 := ih8 hLoc ⟨hn, inBaseVal_rigidVar p_d3.2⟩
  have p_d9 := ih9 (localsInBase_rescope hLoc) ⟨inBaseEnv_push hl.2.2 (inBaseVal_rigidVar p_d3.2), hl.2.1⟩
  have p_d10 := ih10 (localsInBase_rescope hLoc) p_d8.2
  exact ⟨.convEta p_d1.1 p_d2.1 h3 p_d3.1 p_d4.1
      (fun ht => (ih5 ht hLoc ⟨p_d3.2, p_d4.2⟩).1) (fun hf => (ih6 hf hLoc ⟨p_d4.2, p_d3.2⟩).1)
      h8 h9 h10 h11 h12 p_d7.1 p_d8.1 p_d9.1 p_d10.1
      (fun ht => (ih11 ht hLoc ⟨p_d9.2, p_d10.2⟩).1) (fun hf => (ih12 hf hLoc ⟨p_d10.2, p_d9.2⟩).1)
      (fun ht => (ih13 ht hLoc ⟨p_d7.2, p_d8.2⟩).1) (fun hf => (ih14 hf hLoc ⟨p_d8.2, p_d7.2⟩).1),
    .convEtaR p_d1.1 p_d2.1 h3 p_d3.1 p_d4.1
      (fun ht => (ih5 ht hLoc ⟨p_d3.2, p_d4.2⟩).1) (fun hf => (ih6 hf hLoc ⟨p_d4.2, p_d3.2⟩).1)
      h8 h9 h10 h11 h12 p_d7.1 p_d8.1 p_d9.1 p_d10.1
      (fun ht => (ih11 ht hLoc ⟨p_d9.2, p_d10.2⟩).1) (fun hf => (ih12 hf hLoc ⟨p_d10.2, p_d9.2⟩).1)
      (fun ht => (ih13 ht hLoc ⟨p_d7.2, p_d8.2⟩).1) (fun hf => (ih14 hf hLoc ⟨p_d8.2, p_d7.2⟩).1)⟩

private theorem restrict_appFullLamClosed_arm {W₀ : Nbe.World} {N : Nat}
    {Δ : Ctx} {σ : CEnv} {e f dom body a : U32} {dt d bt ta : CVal} {u : Lvl} {k : Nat} {dir : Bool}
    (hLoc : LocalsInBase N Δ) (hσ : InBaseEnv N σ)
    (h10 : W₀.node e = some (.App f a)) (h20 : W₀.node f = some (.Lam dom body))
    (haLt : a.val < N) (hdomLt : dom.val < N) (hbodyLt : body.val < N)
    (ih1 : LocalsInBase N Δ → InBaseEnv N σ ∧ dom.val < N → Derives W₀ Δ (.infer .full σ dom dt) ∧ InBaseVal N dt)
    (ih2 : LocalsInBase N Δ → InBaseVal N dt → Derives W₀ Δ (.whnf dt (.sort u)) ∧ True)
    (ih3 : LocalsInBase N Δ → InBaseEnv N σ ∧ dom.val < N → Derives W₀ Δ (.eval σ dom d) ∧ InBaseVal N d)
    (h6 : σ.Below k) (h7 : d.Below k)
    (ih4 : LocalsInBase N Δ → InBaseEnv N (σ.push (.rigidVar k d)) ∧ body.val < N →
      Derives W₀ Δ (.infer .full (σ.push (.rigidVar k d)) body bt) ∧ InBaseVal N bt)
    (ih5 : LocalsInBase N Δ → InBaseEnv N σ ∧ a.val < N → Derives W₀ Δ (.infer .full σ a ta) ∧ InBaseVal N ta)
    (ih6 : dir = true → LocalsInBase N Δ → InBaseVal N d ∧ InBaseVal N ta → Derives W₀ Δ (.conv d ta) ∧ True)
    (ih7 : dir = false → LocalsInBase N Δ → InBaseVal N ta ∧ InBaseVal N d → Derives W₀ Δ (.conv ta d) ∧ True)
    (h12 : bt.Below 0) :
    Derives W₀ Δ (.infer .full σ e bt) ∧ InBaseVal N bt := by
  have p_d1 := ih1 hLoc ⟨hσ, hdomLt⟩
  have p_d2 := ih2 hLoc p_d1.2
  have p_d3 := ih3 hLoc ⟨hσ, hdomLt⟩
  have p_d4 := ih4 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar p_d3.2), hbodyLt⟩
  have p_d5 := ih5 hLoc ⟨hσ, haLt⟩
  exact ⟨.appFullLamClosed h10 h20 p_d1.1 p_d2.1 p_d3.1 h6 h7 p_d4.1 p_d5.1
    (fun ht => (ih6 ht hLoc ⟨p_d3.2, p_d5.2⟩).1) (fun hf => (ih7 hf hLoc ⟨p_d5.2, p_d3.2⟩).1) h12, p_d4.2⟩

private theorem restrict_checkValueLamDiff_arm {W₀ : Nbe.World} {N : Nat}
    {Δ : Ctx} {allSame dir : Bool} {σ : CEnv} {v t a body b tb : U32} {dt dv bv : CVal} {u : Lvl} {k : Nat}
    (hLoc : LocalsInBase N Δ) (hσ : InBaseEnv N σ)
    (h10' : W₀.node v = some (.Lam a body)) (h20' : W₀.node t = some (.Pi b tb))
    (haLt : a.val < N) (hbodyLt : body.val < N) (hbLt : b.val < N) (htbLt : tb.val < N)
    (h3 : allSame = false ∨ a ≠ b)
    (ih1 : LocalsInBase N Δ → InBaseEnv N σ ∧ a.val < N → Derives W₀ Δ (.infer .full σ a dt) ∧ InBaseVal N dt)
    (ih2 : LocalsInBase N Δ → InBaseVal N dt → Derives W₀ Δ (.whnf dt (.sort u)) ∧ True)
    (ih3 : LocalsInBase N Δ → InBaseEnv N σ ∧ a.val < N → Derives W₀ Δ (.eval σ a dv) ∧ InBaseVal N dv)
    (ih4 : LocalsInBase N Δ → InBaseEnv N σ ∧ b.val < N → Derives W₀ Δ (.eval σ b bv) ∧ InBaseVal N bv)
    (ih5 : dir = true → LocalsInBase N Δ → InBaseVal N dv ∧ InBaseVal N bv → Derives W₀ Δ (.conv dv bv) ∧ True)
    (ih6 : dir = false → LocalsInBase N Δ → InBaseVal N bv ∧ InBaseVal N dv → Derives W₀ Δ (.conv bv dv) ∧ True)
    (h10 : σ.Below k) (h11 : dv.Below k)
    (ih7 : LocalsInBase N Δ → InBaseEnv N (σ.push (.rigidVar k dv)) ∧ body.val < N ∧ tb.val < N →
      Derives W₀ Δ (.checkValue false (σ.push (.rigidVar k dv)) body tb) ∧ True) :
    Derives W₀ Δ (.checkValue allSame σ v t) ∧ True := by
  have p_d1 := ih1 hLoc ⟨hσ, haLt⟩
  have p_d2 := ih2 hLoc p_d1.2
  have p_d3 := ih3 hLoc ⟨hσ, haLt⟩
  have p_d4 := ih4 hLoc ⟨hσ, hbLt⟩
  exact ⟨.checkValueLamDiff h10' h20' h3 p_d1.1 p_d2.1 p_d3.1 p_d4.1
    (fun h => (ih5 h hLoc ⟨p_d3.2, p_d4.2⟩).1) (fun h => (ih6 h hLoc ⟨p_d4.2, p_d3.2⟩).1)
    h10 h11 (ih7 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar p_d3.2), hbodyLt, htbLt⟩).1, trivial⟩

private theorem restrict_etaConvPartial_arm {W₁ : Nbe.World} {nd₀ : U32 → Option expr_ast.Node} {sl₀ : U32 → Option level_ast.Univ}
    {lv₀ : U32 → Option Lvl} {N : Nat} {Δ : Ctx}
    {x : CVal} {c : U32} {cus : List Lvl} {yargs : List CVal} {cd : DeclInfo} {induct : U32}
    {params fields : Usize} {tx ty : CVal} {dir : Bool}
    (hLoc : LocalsInBase N Δ)
    (hin : InBaseVal N x ∧ InBaseVal N (.neutral (.const c cus .Constructor) yargs))
    (h1 : ¬ IsTypeV x) (h2 : W₁.decl c = some cd) (h3 : cd.kind = .Constructor induct params fields)
    (h4 : NonrecStructure W₁ induct) (h5 : yargs.length < params.val + fields.val)
    (ih1 : LocalsInBase N Δ → InBaseVal N x → Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.vtype .io x tx) ∧ InBaseVal N tx)
    (ih2 : LocalsInBase N Δ → InBaseVal N (.neutral (.const c cus .Constructor) yargs) →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.vtype .io (.neutral (.const c cus .Constructor) yargs) ty) ∧ InBaseVal N ty)
    (ih3 : dir = true → LocalsInBase N Δ → InBaseVal N tx ∧ InBaseVal N ty → Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.conv tx ty) ∧ True)
    (ih4 : dir = false → LocalsInBase N Δ → InBaseVal N ty ∧ InBaseVal N tx → Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.conv ty tx) ∧ True)
    (ih5 : LocalsInBase N Δ →
      InBaseVal N x ∧ InBaseVal N (.neutral (.const c cus .Constructor) yargs) ∧ InBaseVal N ty →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.etaConvUnder x (.neutral (.const c cus .Constructor) yargs) ty) ∧ True) :
    Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.etaConv x (.neutral (.const c cus .Constructor) yargs)) := by
  have p_d1 := ih1 hLoc hin.1
  have p_d2 := ih2 hLoc hin.2
  exact .etaConvPartial h1 h2 h3 h4 h5 p_d1.1 p_d2.1 (fun ht => (ih3 ht hLoc ⟨p_d1.2, p_d2.2⟩).1)
    (fun hf => (ih4 hf hLoc ⟨p_d2.2, p_d1.2⟩).1) (ih5 hLoc ⟨hin.1, hin.2, p_d2.2⟩).1

private theorem restrict_etaConvUnderStep_arm {W₁ : Nbe.World} {nd₀ : U32 → Option expr_ast.Node} {sl₀ : U32 → Option level_ast.Univ}
    {lv₀ : U32 → Option Lvl} {N : Nat} {Δ : Ctx}
    {x y t P D : CVal} {k : Nat} {x' y' t' : CVal}
    (hLoc : LocalsInBase N Δ) (hin : InBaseVal N x ∧ InBaseVal N y ∧ InBaseVal N t)
    (ih1 : LocalsInBase N Δ → InBaseVal N t → Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.whnf t P) ∧ InBaseVal N P)
    (h2 : IsPi P)
    (ih2 : LocalsInBase N Δ → InBaseVal N P → Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.dom P D) ∧ InBaseVal N D)
    (h4 : x.Below k) (h5 : y.Below k) (h6 : t.Below k) (h7 : P.Below k) (h8 : D.Below k)
    (ih3 : LocalsInBase N Δ → InBaseVal N x ∧ InBaseVal N (.rigidVar k D) →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.apply x (.rigidVar k D) x') ∧ InBaseVal N x')
    (ih4 : LocalsInBase N Δ → InBaseVal N y ∧ InBaseVal N (.rigidVar k D) →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.apply y (.rigidVar k D) y') ∧ InBaseVal N y')
    (ih5 : LocalsInBase N Δ → InBaseVal N P ∧ InBaseVal N (.rigidVar k D) →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.inst P (.rigidVar k D) t') ∧ InBaseVal N t')
    (ih6 : LocalsInBase N Δ → InBaseVal N x' ∧ InBaseVal N y' ∧ InBaseVal N t' →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.etaConvUnder x' y' t') ∧ True) :
    Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.etaConvUnder x y t) := by
  have p_d1 := ih1 hLoc hin.2.2
  have p_d2 := ih2 hLoc p_d1.2
  have p_d3 := ih3 hLoc ⟨hin.1, inBaseVal_rigidVar p_d2.2⟩
  have p_d4 := ih4 hLoc ⟨hin.2.1, inBaseVal_rigidVar p_d2.2⟩
  have p_d5 := ih5 hLoc ⟨p_d1.2, inBaseVal_rigidVar p_d2.2⟩
  exact .etaConvUnderStep p_d1.1 h2 p_d2.1 h4 h5 h6 h7 h8 p_d3.1 p_d4.1 p_d5.1
    (ih6 hLoc ⟨p_d3.2, p_d4.2, p_d5.2⟩).1

private theorem restrict_etaConvUnderDone_arm {W₁ : Nbe.World} {nd₀ : U32 → Option expr_ast.Node} {sl₀ : U32 → Option level_ast.Univ}
    {lv₀ : U32 → Option Lvl} {N : Nat} {Δ : Ctx}
    {x : CVal} {c : U32} {cus : List Lvl} {yargs : List CVal} {cd : DeclInfo} {induct : U32}
    {params fields : Usize} {t : CVal}
    (hLoc : LocalsInBase N Δ)
    (hin : InBaseVal N x ∧ InBaseVal N (.neutral (.const c cus .Constructor) yargs) ∧ InBaseVal N t)
    (h1 : W₁.decl c = some cd) (h2 : cd.kind = .Constructor induct params fields)
    (h3 : NonrecStructure W₁ induct) (h4 : yargs.length = params.val + fields.val)
    (ih1 : LocalsInBase N Δ → InBaseVal N x ∧ InBaseList N (yargs.drop params.val) →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.etaConvFields x induct 0 (yargs.drop params.val)) ∧ True) :
    Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ } : Nbe.World) Δ (.etaConvUnder x (.neutral (.const c cus .Constructor) yargs) t) :=
  .etaConvUnderDone h1 h2 h3 h4 (ih1 hLoc ⟨hin.1, inBaseList_drop _ hin.2.1.2⟩).1

/-! `FormInBase` and `FormOutInBase` at each `Form` constructor, so that `derives_restrict_core` rewrites them
by name instead of unfolding the definitions through `Form.rec`. -/

private theorem formIn_eval {N : Nat} {σ e x0} :
    FormInBase N (.eval σ e x0) ↔ (InBaseEnv N σ ∧ e.val < N) := Iff.rfl
private theorem formIn_apply {N : Nat} {f a x0} :
    FormInBase N (.apply f a x0) ↔ (InBaseVal N f ∧ InBaseVal N a) := Iff.rfl
private theorem formIn_applySpine {N : Nat} {f args x0} :
    FormInBase N (.applySpine f args x0) ↔ (InBaseVal N f ∧ InBaseList N args) := Iff.rfl
private theorem formIn_project {N : Nat} {s x0 x1 x2} :
    FormInBase N (.project s x0 x1 x2) ↔ (InBaseVal N s) := Iff.rfl
private theorem formIn_strList {N : Nat} {x0 x1 x2} :
    FormInBase N (.strList x0 x1 x2) ↔ (True) := Iff.rfl
private theorem formIn_strCtor {N : Nat} {s x0} :
    FormInBase N (.strCtor s x0) ↔ (InBaseVal N s) := Iff.rfl
private theorem formIn_stringType {N : Nat} {x0 s x1} :
    FormInBase N (.stringType x0 s x1) ↔ (InBaseVal N s) := Iff.rfl
private theorem formIn_asNat {N : Nat} {v x0} :
    FormInBase N (.asNat v x0) ↔ (InBaseVal N v) := Iff.rfl
private theorem formIn_whnf {N : Nat} {v x0} :
    FormInBase N (.whnf v x0) ↔ (InBaseVal N v) := Iff.rfl
private theorem formIn_step {N : Nat} {v x0} :
    FormInBase N (.step v x0) ↔ (InBaseVal N v) := Iff.rfl
private theorem formIn_iotaK {N : Nat} {x0 x1 x2 m x3} :
    FormInBase N (.iotaK x0 x1 x2 m x3) ↔ (InBaseVal N m) := Iff.rfl
private theorem formIn_iotaEta {N : Nat} {x0 m x1} :
    FormInBase N (.iotaEta x0 m x1) ↔ (InBaseVal N m) := Iff.rfl
private theorem formIn_iotaLit {N : Nat} {m x0} :
    FormInBase N (.iotaLit m x0) ↔ (InBaseVal N m) := Iff.rfl
private theorem formIn_iotaCheck {N : Nat} {x0 x1 x2 x3 pre m} :
    FormInBase N (.iotaCheck x0 x1 x2 x3 pre m) ↔ (InBaseList N pre ∧ InBaseVal N m) := Iff.rfl
private theorem formIn_quotCheck {N : Nat} {x0 x1 pre m} :
    FormInBase N (.quotCheck x0 x1 pre m) ↔ (InBaseList N pre ∧ InBaseVal N m) := Iff.rfl
private theorem formIn_kCtor {N : Nat} {x0 x1 m x2} :
    FormInBase N (.kCtor x0 x1 m x2) ↔ (InBaseVal N m) := Iff.rfl
private theorem formIn_structEta {N : Nat} {x0 m x1} :
    FormInBase N (.structEta x0 m x1) ↔ (InBaseVal N m) := Iff.rfl
private theorem formIn_etaProp {N : Nat} {ty x0 x1 targs x2} :
    FormInBase N (.etaProp ty x0 x1 targs x2) ↔ (InBaseVal N ty ∧ InBaseList N targs) := Iff.rfl
private theorem formIn_etaFields {N : Nat} {m x0 x1 x2 acc x3} :
    FormInBase N (.etaFields m x0 x1 x2 acc x3) ↔ (InBaseVal N m ∧ InBaseVal N acc) := Iff.rfl
private theorem formIn_proofOnly {N : Nat} {x0 x1 targs} :
    FormInBase N (.proofOnly x0 x1 targs) ↔ (InBaseList N targs) := Iff.rfl
private theorem formIn_fieldsProofs {N : Nat} {T} :
    FormInBase N (.fieldsProofs T) ↔ (InBaseVal N T) := Iff.rfl
private theorem formIn_instMany {N : Nat} {T args x0} :
    FormInBase N (.instMany T args x0) ↔ (InBaseVal N T ∧ InBaseList N args) := Iff.rfl
private theorem formIn_majorPremise {N : Nat} {x0 x1 pre x2} :
    FormInBase N (.majorPremise x0 x1 pre x2) ↔ (InBaseList N pre) := Iff.rfl
private theorem formIn_sameFamily {N : Nat} {a e} :
    FormInBase N (.sameFamily a e) ↔ (InBaseVal N a ∧ InBaseVal N e) := Iff.rfl
private theorem formIn_convArgs {N : Nat} {xs ys} :
    FormInBase N (.convArgs xs ys) ↔ (InBaseList N xs ∧ InBaseList N ys) := Iff.rfl
private theorem formIn_conv {N : Nat} {x y} :
    FormInBase N (.conv x y) ↔ (InBaseVal N x ∧ InBaseVal N y) := Iff.rfl
private theorem formIn_cong {N : Nat} {x y} :
    FormInBase N (.cong x y) ↔ (InBaseVal N x ∧ InBaseVal N y) := Iff.rfl
private theorem formIn_congBody {N : Nat} {x y} :
    FormInBase N (.congBody x y) ↔ (InBaseVal N x ∧ InBaseVal N y) := Iff.rfl
private theorem formIn_congArgs {N : Nat} {xs ys} :
    FormInBase N (.congArgs xs ys) ↔ (InBaseList N xs ∧ InBaseList N ys) := Iff.rfl
private theorem formIn_spines {N : Nat} {h xs ys} :
    FormInBase N (.spines h xs ys) ↔ (InBaseHead N h ∧ InBaseList N xs ∧ InBaseList N ys) := Iff.rfl
private theorem formIn_sigArg {N : Nat} {x0 x1} :
    FormInBase N (.sigArg x0 x1) ↔ (True) := Iff.rfl
private theorem formIn_teleArg {N : Nat} {T x0 x1} :
    FormInBase N (.teleArg T x0 x1) ↔ (InBaseVal N T) := Iff.rfl
private theorem formIn_etaConv {N : Nat} {x y} :
    FormInBase N (.etaConv x y) ↔ (InBaseVal N x ∧ InBaseVal N y) := Iff.rfl
private theorem formIn_etaConvFields {N : Nat} {x x0 x1 args} :
    FormInBase N (.etaConvFields x x0 x1 args) ↔ (InBaseVal N x ∧ InBaseList N args) := Iff.rfl
private theorem formIn_etaConvUnder {N : Nat} {x y t} :
    FormInBase N (.etaConvUnder x y t) ↔ (InBaseVal N x ∧ InBaseVal N y ∧ InBaseVal N t) := Iff.rfl
private theorem formIn_dom {N : Nat} {v x0} :
    FormInBase N (.dom v x0) ↔ (InBaseVal N v) := Iff.rfl
private theorem formIn_constType {N : Nat} {x0 x1 x2} :
    FormInBase N (.constType x0 x1 x2) ↔ (True) := Iff.rfl
private theorem formIn_headTy {N : Nat} {x0 h x1} :
    FormInBase N (.headTy x0 h x1) ↔ (InBaseHead N h) := Iff.rfl
private theorem formIn_infer {N : Nat} {x0 σ e x1} :
    FormInBase N (.infer x0 σ e x1) ↔ (InBaseEnv N σ ∧ e.val < N) := Iff.rfl
private theorem formIn_vtype {N : Nat} {x0 v x1} :
    FormInBase N (.vtype x0 v x1) ↔ (InBaseVal N v) := Iff.rfl
private theorem formIn_inst {N : Nat} {p a x0} :
    FormInBase N (.inst p a x0) ↔ (InBaseVal N p ∧ InBaseVal N a) := Iff.rfl
private theorem formIn_spine {N : Nat} {x0 c T args x1} :
    FormInBase N (.spine x0 c T args x1) ↔ (InBaseVal N c ∧ InBaseVal N T ∧ InBaseList N args) := Iff.rfl
private theorem formIn_level {N : Nat} {T x0} :
    FormInBase N (.level T x0) ↔ (InBaseVal N T) := Iff.rfl
private theorem formIn_isProp {N : Nat} {T x0} :
    FormInBase N (.isProp T x0) ↔ (InBaseVal N T) := Iff.rfl
private theorem formIn_propGuard {N : Nat} {x0 D} :
    FormInBase N (.propGuard x0 D) ↔ (InBaseVal N D) := Iff.rfl
private theorem formIn_projProp {N : Nat} {x0 st x1} :
    FormInBase N (.projProp x0 st x1) ↔ (InBaseVal N st) := Iff.rfl
private theorem formIn_projType {N : Nat} {x0 s st x1 x2 x3} :
    FormInBase N (.projType x0 s st x1 x2 x3) ↔ (InBaseVal N s ∧ InBaseVal N st) := Iff.rfl
private theorem formIn_projFields {N : Nat} {s x0 x1 x2 x3 T x4} :
    FormInBase N (.projFields s x0 x1 x2 x3 T x4) ↔ (InBaseVal N s ∧ InBaseVal N T) := Iff.rfl
private theorem formIn_checkValue {N : Nat} {x0 σ v t} :
    FormInBase N (.checkValue x0 σ v t) ↔ (InBaseEnv N σ ∧ v.val < N ∧ t.val < N) := Iff.rfl
private theorem formOut_eval {N : Nat} {x0 x1 v} :
    FormOutInBase N (.eval x0 x1 v) ↔ (InBaseVal N v) := Iff.rfl
private theorem formOut_apply {N : Nat} {x0 x1 r} :
    FormOutInBase N (.apply x0 x1 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_applySpine {N : Nat} {x0 x1 r} :
    FormOutInBase N (.applySpine x0 x1 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_project {N : Nat} {x0 x1 x2 r} :
    FormOutInBase N (.project x0 x1 x2 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_strList {N : Nat} {x0 x1 r} :
    FormOutInBase N (.strList x0 x1 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_strCtor {N : Nat} {x0 r} :
    FormOutInBase N (.strCtor x0 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_stringType {N : Nat} {x0 x1 τ} :
    FormOutInBase N (.stringType x0 x1 τ) ↔ (InBaseVal N τ) := Iff.rfl
private theorem formOut_asNat {N : Nat} {x0 x1} :
    FormOutInBase N (.asNat x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_whnf {N : Nat} {x0 r} :
    FormOutInBase N (.whnf x0 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_step {N : Nat} {x0 r} :
    FormOutInBase N (.step x0 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_iotaK {N : Nat} {x0 x1 x2 x3 m'} :
    FormOutInBase N (.iotaK x0 x1 x2 x3 m') ↔ (InBaseVal N m') := Iff.rfl
private theorem formOut_iotaEta {N : Nat} {x0 x1 m'} :
    FormOutInBase N (.iotaEta x0 x1 m') ↔ (InBaseVal N m') := Iff.rfl
private theorem formOut_iotaLit {N : Nat} {x0 m'} :
    FormOutInBase N (.iotaLit x0 m') ↔ (InBaseVal N m') := Iff.rfl
private theorem formOut_iotaCheck {N : Nat} {x0 x1 x2 x3 x4 x5} :
    FormOutInBase N (.iotaCheck x0 x1 x2 x3 x4 x5) ↔ (True) := Iff.rfl
private theorem formOut_quotCheck {N : Nat} {x0 x1 x2 x3} :
    FormOutInBase N (.quotCheck x0 x1 x2 x3) ↔ (True) := Iff.rfl
private theorem formOut_kCtor {N : Nat} {x0 x1 x2 c} :
    FormOutInBase N (.kCtor x0 x1 x2 c) ↔ (InBaseVal N c) := Iff.rfl
private theorem formOut_structEta {N : Nat} {x0 x1 r} :
    FormOutInBase N (.structEta x0 x1 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_etaProp {N : Nat} {x0 x1 x2 x3 x4} :
    FormOutInBase N (.etaProp x0 x1 x2 x3 x4) ↔ (True) := Iff.rfl
private theorem formOut_etaFields {N : Nat} {x0 x1 x2 x3 x4 r} :
    FormOutInBase N (.etaFields x0 x1 x2 x3 x4 r) ↔ (InBaseVal N r) := Iff.rfl
private theorem formOut_proofOnly {N : Nat} {x0 x1 x2} :
    FormOutInBase N (.proofOnly x0 x1 x2) ↔ (True) := Iff.rfl
private theorem formOut_fieldsProofs {N : Nat} {x0} :
    FormOutInBase N (.fieldsProofs x0) ↔ (True) := Iff.rfl
private theorem formOut_instMany {N : Nat} {x0 x1 R} :
    FormOutInBase N (.instMany x0 x1 R) ↔ (InBaseVal N R) := Iff.rfl
private theorem formOut_majorPremise {N : Nat} {x0 x1 x2 D} :
    FormOutInBase N (.majorPremise x0 x1 x2 D) ↔ (InBaseVal N D) := Iff.rfl
private theorem formOut_sameFamily {N : Nat} {x0 x1} :
    FormOutInBase N (.sameFamily x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_convArgs {N : Nat} {x0 x1} :
    FormOutInBase N (.convArgs x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_conv {N : Nat} {x0 x1} :
    FormOutInBase N (.conv x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_cong {N : Nat} {x0 x1} :
    FormOutInBase N (.cong x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_congBody {N : Nat} {x0 x1} :
    FormOutInBase N (.congBody x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_congArgs {N : Nat} {x0 x1} :
    FormOutInBase N (.congArgs x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_spines {N : Nat} {x0 x1 x2} :
    FormOutInBase N (.spines x0 x1 x2) ↔ (True) := Iff.rfl
private theorem formOut_sigArg {N : Nat} {x0 x1} :
    FormOutInBase N (.sigArg x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_teleArg {N : Nat} {x0 x1 x2} :
    FormOutInBase N (.teleArg x0 x1 x2) ↔ (True) := Iff.rfl
private theorem formOut_etaConv {N : Nat} {x0 x1} :
    FormOutInBase N (.etaConv x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_etaConvFields {N : Nat} {x0 x1 x2 x3} :
    FormOutInBase N (.etaConvFields x0 x1 x2 x3) ↔ (True) := Iff.rfl
private theorem formOut_etaConvUnder {N : Nat} {x0 x1 x2} :
    FormOutInBase N (.etaConvUnder x0 x1 x2) ↔ (True) := Iff.rfl
private theorem formOut_dom {N : Nat} {x0 D} :
    FormOutInBase N (.dom x0 D) ↔ (InBaseVal N D) := Iff.rfl
private theorem formOut_constType {N : Nat} {x0 x1 T} :
    FormOutInBase N (.constType x0 x1 T) ↔ (InBaseVal N T) := Iff.rfl
private theorem formOut_headTy {N : Nat} {x0 x1 τ} :
    FormOutInBase N (.headTy x0 x1 τ) ↔ (InBaseVal N τ) := Iff.rfl
private theorem formOut_infer {N : Nat} {x0 x1 x2 τ} :
    FormOutInBase N (.infer x0 x1 x2 τ) ↔ (InBaseVal N τ) := Iff.rfl
private theorem formOut_vtype {N : Nat} {x0 x1 τ} :
    FormOutInBase N (.vtype x0 x1 τ) ↔ (InBaseVal N τ) := Iff.rfl
private theorem formOut_inst {N : Nat} {x0 x1 τ} :
    FormOutInBase N (.inst x0 x1 τ) ↔ (InBaseVal N τ) := Iff.rfl
private theorem formOut_spine {N : Nat} {x0 x1 x2 x3 τ} :
    FormOutInBase N (.spine x0 x1 x2 x3 τ) ↔ (InBaseVal N τ) := Iff.rfl
private theorem formOut_level {N : Nat} {x0 x1} :
    FormOutInBase N (.level x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_isProp {N : Nat} {x0 x1} :
    FormOutInBase N (.isProp x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_propGuard {N : Nat} {x0 x1} :
    FormOutInBase N (.propGuard x0 x1) ↔ (True) := Iff.rfl
private theorem formOut_projProp {N : Nat} {x0 x1 x2} :
    FormOutInBase N (.projProp x0 x1 x2) ↔ (True) := Iff.rfl
private theorem formOut_projType {N : Nat} {x0 x1 x2 x3 x4 τ} :
    FormOutInBase N (.projType x0 x1 x2 x3 x4 τ) ↔ (InBaseVal N τ) := Iff.rfl
private theorem formOut_projFields {N : Nat} {x0 x1 x2 x3 x4 x5 R} :
    FormOutInBase N (.projFields x0 x1 x2 x3 x4 x5 R) ↔ (InBaseVal N R) := Iff.rfl
private theorem formOut_checkValue {N : Nat} {x0 x1 x2 x3} :
    FormOutInBase N (.checkValue x0 x1 x2 x3) ↔ (True) := Iff.rfl

open Lean in
/-- The constructor lemmas of `FormInBase` and `FormOutInBase`. -/
private def formBaseLemmas : Array Name := #[
  ``formIn_eval,
  ``formIn_apply,
  ``formIn_applySpine,
  ``formIn_project,
  ``formIn_strList,
  ``formIn_strCtor,
  ``formIn_stringType,
  ``formIn_asNat,
  ``formIn_whnf,
  ``formIn_step,
  ``formIn_iotaK,
  ``formIn_iotaEta,
  ``formIn_iotaLit,
  ``formIn_iotaCheck,
  ``formIn_quotCheck,
  ``formIn_kCtor,
  ``formIn_structEta,
  ``formIn_etaProp,
  ``formIn_etaFields,
  ``formIn_proofOnly,
  ``formIn_fieldsProofs,
  ``formIn_instMany,
  ``formIn_majorPremise,
  ``formIn_sameFamily,
  ``formIn_convArgs,
  ``formIn_conv,
  ``formIn_cong,
  ``formIn_congBody,
  ``formIn_congArgs,
  ``formIn_spines,
  ``formIn_sigArg,
  ``formIn_teleArg,
  ``formIn_etaConv,
  ``formIn_etaConvFields,
  ``formIn_etaConvUnder,
  ``formIn_dom,
  ``formIn_constType,
  ``formIn_headTy,
  ``formIn_infer,
  ``formIn_vtype,
  ``formIn_inst,
  ``formIn_spine,
  ``formIn_level,
  ``formIn_isProp,
  ``formIn_propGuard,
  ``formIn_projProp,
  ``formIn_projType,
  ``formIn_projFields,
  ``formIn_checkValue,
  ``formOut_eval,
  ``formOut_apply,
  ``formOut_applySpine,
  ``formOut_project,
  ``formOut_strList,
  ``formOut_strCtor,
  ``formOut_stringType,
  ``formOut_asNat,
  ``formOut_whnf,
  ``formOut_step,
  ``formOut_iotaK,
  ``formOut_iotaEta,
  ``formOut_iotaLit,
  ``formOut_iotaCheck,
  ``formOut_quotCheck,
  ``formOut_kCtor,
  ``formOut_structEta,
  ``formOut_etaProp,
  ``formOut_etaFields,
  ``formOut_proofOnly,
  ``formOut_fieldsProofs,
  ``formOut_instMany,
  ``formOut_majorPremise,
  ``formOut_sameFamily,
  ``formOut_convArgs,
  ``formOut_conv,
  ``formOut_cong,
  ``formOut_congBody,
  ``formOut_congArgs,
  ``formOut_spines,
  ``formOut_sigArg,
  ``formOut_teleArg,
  ``formOut_etaConv,
  ``formOut_etaConvFields,
  ``formOut_etaConvUnder,
  ``formOut_dom,
  ``formOut_constType,
  ``formOut_headTy,
  ``formOut_infer,
  ``formOut_vtype,
  ``formOut_inst,
  ``formOut_spine,
  ``formOut_level,
  ``formOut_isProp,
  ``formOut_propGuard,
  ``formOut_projProp,
  ``formOut_projType,
  ``formOut_projFields,
  ``formOut_checkValue]

open Lean Elab Tactic Meta in
/-- The `formIn_c` / `formOut_c` lemma instance for `e = FormInBase N (.c ..)` / `FormOutInBase N (.c ..)`. -/
private def formBaseLemma? (e : Expr) : Option Expr := do
  let pre ← if e.isAppOfArity ``FormInBase 2 then some "formIn_"
    else if e.isAppOfArity ``FormOutInBase 2 then some "formOut_" else none
  let .const ctor _ := e.appArg!.getAppFn | none
  let n ← formBaseLemmas.find? (·.getString! == pre ++ ctor.getString!)
  return mkAppN (mkConst n) (#[e.appFn!.appArg!] ++ e.appArg!.getAppArgs)

open Lean Elab Tactic Meta in
/-- The lemma instances for the `FormInBase` / `FormOutInBase` occurrences at a constructor in `e`. -/
private partial def formBaseLemmas? (e : Expr) : Array Expr := go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    if let some l := formBaseLemma? e then
      if e.hasLooseBVars || acc.contains l then acc else acc.push l
    else match e with
      | .app f a => go a (go f acc)
      | .forallE _ d b _ | .lam _ d b _ => go b (go d acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ b | .proj _ _ b => go b acc
      | _ => acc

open Lean Elab Tactic Meta in
/-- Rewrites `FormInBase` and `FormOutInBase` at a known `Form` constructor with that constructor's lemma, in the goal
and in the hypotheses that mention them. -/
local elab "form_base" : tactic => withMainContext do
  -- `t` with each `FormInBase` / `FormOutInBase` occurrence at a constructor rewritten by its lemma, and the proof of
  -- `t = t'`: one `congrArg` over the abstracted occurrence per lemma.
  let rewriteAll (t : Expr) : MetaM (Option (Expr × Expr)) := do
    let ls := formBaseLemmas? t
    if ls.isEmpty then return none
    let u1 : List Level := [Level.one]
    let u11 : List Level := [Level.one, Level.one]
    let mut cur := t
    let mut prf := mkApp2 (mkConst ``Eq.refl u1) (mkSort 0) t
    for l in ls do
      let some (lhs, rhs) := (← inferType l).iff? | throwError "form_base: {l} is not an `Iff`"
      let motive ← withLocalDeclD `x (mkSort 0) fun x =>
        mkLambdaFVars #[x] (cur.replace fun e => if e == lhs then some x else none)
      let step := mkApp6 (mkConst ``congrArg u11) (mkSort 0) (mkSort 0) lhs rhs motive
        (mkApp3 (mkConst ``propext) lhs rhs l)
      let next := motive.bindingBody!.instantiate1 rhs
      prf := mkApp6 (mkConst ``Eq.trans u1) (mkSort 0) t cur next prf step
      cur := next
    return some (cur, prf)
  let mentions (e : Expr) := (e.find? fun c => c.isConstOf ``FormInBase || c.isConstOf ``FormOutInBase).isSome
  let mut goal ← getMainGoal
  let u0 : List Level := [Level.zero]
  let mut hyps : Array Hypothesis := #[]
  let mut old : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(d.type.hasExprMVar || mentions d.type) then continue
    let ty ← Core.betaReduce (← instantiateMVars d.type)
    if let some (t, prf) ← rewriteAll ty then
      hyps := hyps.push
        { userName := d.userName, type := t, value := mkApp4 (mkConst ``Eq.mp u0) ty t prf d.toExpr }
      old := old.push d.fvarId
  goal := (← goal.assertHypotheses hyps).2
  goal ← goal.tryClearMany old
  if let some (t, prf) ← rewriteAll (← Core.betaReduce (← instantiateMVars (← goal.getType))) then
    goal ← goal.replaceTargetEq t prf
  replaceMainGoal [goal]

section

attribute [local irreducible] FormInBase FormOutInBase

private theorem restrict_checkValueLamSame_arm {W₀ : Nbe.World} {N : Nat} {Δ : Ctx}
    {σ : CEnv} {v t a body tb : U32} {dv : CVal} {k : Nat}
    (hLoc : LocalsInBase N Δ) (hσ : InBaseEnv N σ)
    (h10 : W₀.node v = some (.Lam a body)) (h20 : W₀.node t = some (.Pi a tb))
    (haLt : a.val < N) (hbodyLt : body.val < N) (htbLt : tb.val < N)
    (ih1 : LocalsInBase N Δ → InBaseEnv N σ ∧ a.val < N →
      Derives W₀ Δ (.eval σ a dv) ∧ InBaseVal N dv)
    (h4 : σ.Below k) (h5 : dv.Below k)
    (ih2 : LocalsInBase N Δ →
      InBaseEnv N (σ.push (.rigidVar k dv)) ∧ body.val < N ∧ tb.val < N →
      Derives W₀ Δ (.checkValue true (σ.push (.rigidVar k dv)) body tb) ∧ True) :
    Derives W₀ Δ (.checkValue true σ v t) ∧ True := by
  have p_d1 := ih1 hLoc ⟨hσ, haLt⟩
  exact ⟨.checkValueLamSame h10 h20 p_d1.1 h4 h5
    (ih2 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar p_d1.2), hbodyLt, htbLt⟩).1, trivial⟩

private theorem restrict_spineAppFull_arm {W₀ : Nbe.World} {N : Nat} {Δ : Ctx}
    {cur T a T' D A R res : CVal} {args : List CVal} {dir : Bool}
    (hLoc : LocalsInBase N Δ) (hc : InBaseVal N cur) (hT : InBaseVal N T)
    (ha : InBaseVal N a) (hargs : InBaseList N args)
    (ih1 : LocalsInBase N Δ → InBaseVal N T → Derives W₀ Δ (.whnf T T') ∧ InBaseVal N T')
    (h2 : IsPi T')
    (ih2 : LocalsInBase N Δ → InBaseVal N T' → Derives W₀ Δ (.dom T' D) ∧ InBaseVal N D)
    (ih3 : LocalsInBase N Δ → InBaseVal N a → Derives W₀ Δ (.vtype .full a A) ∧ InBaseVal N A)
    (ih4 : dir = true → LocalsInBase N Δ → InBaseVal N D ∧ InBaseVal N A → Derives W₀ Δ (.conv D A) ∧ True)
    (ih5 : dir = false → LocalsInBase N Δ → InBaseVal N A ∧ InBaseVal N D → Derives W₀ Δ (.conv A D) ∧ True)
    (ih6 : LocalsInBase N Δ → InBaseVal N T' ∧ InBaseVal N a → Derives W₀ Δ (.inst T' a R) ∧ InBaseVal N R)
    (ih7 : LocalsInBase N Δ → InBaseVal N (cur.snocApp a) ∧ InBaseVal N R ∧ InBaseList N args →
      Derives W₀ Δ (.spine .full (cur.snocApp a) R args res) ∧ InBaseVal N res) :
    Derives W₀ Δ (.spine .full cur T (a :: args) res) ∧ InBaseVal N res := by
  have p_d1 := ih1 hLoc hT
  have p_d2 := ih2 hLoc p_d1.2
  have p_d3 := ih3 hLoc ha
  have p_d6 := ih6 hLoc ⟨p_d1.2, ha⟩
  have p_d7 := ih7 hLoc ⟨inBaseVal_snocApp hc ha, p_d6.2, hargs⟩
  exact ⟨.spineAppFull p_d1.1 h2 p_d2.1 p_d3.1
    (fun ht => (ih4 ht hLoc ⟨p_d2.2, p_d3.2⟩).1)
    (fun hf => (ih5 hf hLoc ⟨p_d3.2, p_d2.2⟩).1) p_d6.1 p_d7.1, p_d7.2⟩

private theorem restrict_projType_arm {W₀ : Nbe.World} {N : Nat} {Δ : Ctx}
    {g : Grade} {s st : CVal} {n : U32} {i : Nat} {τ : CVal}
    {ls : List Lvl} {cs : nbe.Class} {sargs : List CVal}
    {d : DeclInfo} {params indices : Usize} {ctors : alloc.vec.Vec U32} {rec refl : Bool}
    {nst : Usize} {all : alloc.vec.Vec U32} {res idx : U32}
    {ctor : U32} {prop : Bool} {T0 T1 T2 P : CVal}
    (hLoc : LocalsInBase N Δ) (hs : InBaseVal N s) (hst : InBaseVal N st)
    (ih1 : LocalsInBase N Δ → InBaseVal N st →
      Derives W₀ Δ (.whnf st (.neutral (.const n ls cs) sargs)) ∧
      InBaseHead N (.const n ls cs) ∧ InBaseList N sargs)
    (h2 : W₀.decl n = some d) (h3 : g = .full → Δ.unsafe_ = false → d.Safe)
    (h4 : d.kind = .Inductive params indices ctors rec refl nst all res idx)
    (h5 : ctors.val = [ctor]) (h6 : indices = 0#usize ∧ sargs.length = params.val)
    (ih2 : LocalsInBase N Δ → InBaseHead N (.const n ls cs) ∧ InBaseList N sargs →
      Derives W₀ Δ (.projProp g (.neutral (.const n ls cs) sargs) prop) ∧ True)
    (ih3 : LocalsInBase N Δ → True → Derives W₀ Δ (.constType ctor ls T0) ∧ InBaseVal N T0)
    (ih4 : LocalsInBase N Δ → InBaseVal N T0 ∧ InBaseList N (sargs.take params.val) →
      Derives W₀ Δ (.instMany T0 (sargs.take params.val) T1) ∧ InBaseVal N T1)
    (ih5 : LocalsInBase N Δ → InBaseVal N s ∧ InBaseVal N T1 →
      Derives W₀ Δ (.projFields s n prop 0 i T1 T2) ∧ InBaseVal N T2)
    (ih6 : LocalsInBase N Δ → InBaseVal N T2 → Derives W₀ Δ (.whnf T2 P) ∧ InBaseVal N P)
    (h12 : IsPi P)
    (ih7 : LocalsInBase N Δ → InBaseVal N P → Derives W₀ Δ (.dom P τ) ∧ InBaseVal N τ)
    (ih8 : LocalsInBase N Δ → InBaseVal N τ → Derives W₀ Δ (.propGuard prop τ) ∧ True) :
    Derives W₀ Δ (.projType g s st n i τ) ∧ InBaseVal N τ := by
  have p_d1 := ih1 hLoc hst
  have p_d2 := ih2 hLoc p_d1.2
  have p_d3 := ih3 hLoc trivial
  have p_d4 := ih4 hLoc ⟨p_d3.2, inBaseList_take _ p_d1.2.2⟩
  have p_d5 := ih5 hLoc ⟨hs, p_d4.2⟩
  have p_d6 := ih6 hLoc p_d5.2
  have p_d7 := ih7 hLoc p_d6.2
  exact ⟨.projType p_d1.1 h2 h3 h4 h5 h6 p_d2.1 p_d3.1 p_d4.1 p_d5.1 p_d6.1 h12 p_d7.1 (ih8 hLoc p_d7.2).1, p_d7.2⟩

private theorem restrict_projFieldsUses_arm {W₀ : Nbe.World} {N : Nat} {Δ : Ctx}
    {s : CVal} {n : U32} {prop : Bool} {f i : Nat}
    {T P D fv T' R : CVal}
    (hLoc : LocalsInBase N Δ) (hs : InBaseVal N s) (hT : InBaseVal N T)
    (h1 : f < i)
    (ih1 : LocalsInBase N Δ → InBaseVal N T → Derives W₀ Δ (.whnf T P) ∧ InBaseVal N P)
    (h3 : IsPi P)
    (ih2 : prop = true → LocalsInBase N Δ → InBaseVal N P → Derives W₀ Δ (.dom P D) ∧ InBaseVal N D)
    (ih3 : prop = true → LocalsInBase N Δ → InBaseVal N D → Derives W₀ Δ (.propGuard prop D) ∧ True)
    (ih4 : LocalsInBase N Δ → InBaseVal N s → Derives W₀ Δ (.project s n f fv) ∧ InBaseVal N fv)
    (ih5 : LocalsInBase N Δ → InBaseVal N P ∧ InBaseVal N fv → Derives W₀ Δ (.inst P fv T') ∧ InBaseVal N T')
    (ih6 : LocalsInBase N Δ → InBaseVal N s ∧ InBaseVal N T' →
      Derives W₀ Δ (.projFields s n prop (f + 1) i T' R) ∧ InBaseVal N R) :
    Derives W₀ Δ (.projFields s n prop f i T R) ∧ InBaseVal N R := by
  have p_d1 := ih1 hLoc hT
  have p_d4 := ih4 hLoc hs
  have p_d5 := ih5 hLoc ⟨p_d1.2, p_d4.2⟩
  have p_d6 := ih6 hLoc ⟨hs, p_d5.2⟩
  exact ⟨.projFieldsUses h1 p_d1.1 h3
    (fun hp => (ih2 hp hLoc p_d1.2).1)
    (fun hp => (ih3 hp hLoc (ih2 hp hLoc p_d1.2).2).1) p_d4.1 p_d5.1 p_d6.1, p_d6.2⟩

private theorem derives_restrict_core {W₁ : Nbe.World}
    {nd₀ : U32 → Option expr_ast.Node}
    {sl₀ : U32 → Option level_ast.Univ}
    {lv₀ : U32 → Option Lvl} {N L : Nat}
    (hNodeDown : ∀ {e nd}, e.val < N → W₁.node e = some nd → nd₀ e = some nd)
    (hChildren : ∀ {e nd}, nd₀ e = some nd →
      match nd with
      | .App f a => f.val < N ∧ a.val < N
      | .Lam d b => d.val < N ∧ b.val < N
      | .Pi d b => d.val < N ∧ b.val < N
      | .Let ty v b => ty.val < N ∧ v.val < N ∧ b.val < N
      | .Proj _ _ s => s.val < N
      | _ => True)
    (hSortLvl : ∀ {e l}, nd₀ e = some (.«Sort» l) → l.val < L)
    (hConstLvls : ∀ {e n us}, nd₀ e = some (.Const n us) → ∀ j ∈ UniverseArgs.toList us, j.val < L)
    (hLvlDown : ∀ {l}, l.val < L → W₁.level l = lv₀ l)
    (hArgsDown : ∀ {us ls}, (∀ j ∈ UniverseArgs.toList us, j.val < L) →
      W₁.args us = some ls → ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).args us = some ls)
    (hLvlUsesDown : ∀ {l ps}, W₁.LevelUsesOnly l ps → l.val < L →
      ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).LevelUsesOnly l ps)
    (hDeclTyLt : ∀ n d, W₁.decl n = some d → d.ty.val < N)
    (hDeclValLt : ∀ n d val hints, W₁.decl n = some d → d.kind = .Definition val hints → val.val < N)
    (hDeclRhsLt : ∀ n d np ni nm nmin rules k ind rule, W₁.decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k ind → rule ∈ rules.val → rule.rhs.val < N)
    (hDeclResLt : ∀ n d np ni ctors rec refl nst all res idx, W₁.decl n = some d →
      d.kind = .Inductive np ni ctors rec refl nst all res idx → res.val < L)
    (hAgreeDown : ∀ e σ σ', e.val < N → Agree W₁ e σ σ' →
      Agree ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) e σ σ')
    (hPiAvoidsDown : ∀ P, InBaseVal N P → PiAvoids W₁ P →
      PiAvoids ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) P)
    (hSameClosureDown : ∀ x y, InBaseVal N x → InBaseVal N y → SameClosure W₁ x y →
      SameClosure ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) x y)
    (hStrWrapDown : ∀ ol, W₁.StringWrapper ol →
      ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).StringWrapper ol)
    (hStrSchemaDown : ∀ e, e.val < N → W₁.StringTypeSchema e →
      ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }).StringTypeSchema e)
    (hNeverZeroDown : ∀ n, NeverZeroOwner W₁ n →
      NeverZeroOwner ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) n)
    (hProjOwnerDown : ∀ n b, ProjectionOwnerSort W₁ n b →
      ProjectionOwnerSort ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) n b)
    (hAbsentDown : ∀ n i, AbsentArg W₁ n i →
      AbsentArg ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) n i) :
    ∀ {Δ : Ctx} {f : Form},
      Derives W₁ Δ f → LocalsInBase N Δ → FormInBase N f →
      Derives ({ W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }) Δ f ∧ FormOutInBase N f := by
  let W₀ : Nbe.World := { W₁ with node := nd₀, srcLevel := sl₀, level := lv₀ }
  have hNamedP : ∀ n ls v, W₁.Named n ls v → W₀.Named n ls v ∧ InBaseVal N v :=
    fun _ _ _ h => restrict_named h
  have hNatCtorP : ∀ k c, NatCtor W₁ k c → NatCtor W₀ k c ∧ InBaseVal N c :=
    fun _ _ h => restrict_natCtor h
  have hNatResP : ∀ op x y r, NativeResult W₁ op x y r → NativeResult W₀ op x y r ∧ InBaseVal N r :=
    fun _ _ _ _ h => restrict_natRes h
  -- Main structural induction over `Derives W₁ Δ f`:
  intro Δ f hDer
  induction hDer with form_base
  | bound h1 h2 =>
    rintro _ ⟨hσ, he⟩
    exact ⟨.bound (hNodeDown he h1) h2, inBaseEnv_cell hσ h2⟩
  | free h1 h2 h3 =>
    rintro hLoc ⟨_, he⟩
    exact ⟨.free (hNodeDown he h1) h2 h3, ⟨hLoc _ _ h2, trivial⟩⟩
  | sort h1 h2 h3 =>
    rintro _ ⟨_, he⟩
    have h10 := hNodeDown he h1
    have hlvLt : _ < L := hSortLvl h10
    exact ⟨.sort h10 (by change lv₀ _ = _; rw [← hLvlDown hlvLt]; exact h2) h3, by rw [h3]; trivial⟩
  | const h1 h2 h3 h4 =>
    rintro _ ⟨_, he⟩
    have h10 := hNodeDown he h1
    exact ⟨.const h10 (hArgsDown (hConstLvls h10) h2) h3 h4,
      by rw [h4]; exact ⟨trivial, trivial⟩⟩
  | nat h1 =>
    rintro _ ⟨_, he⟩; exact ⟨.nat (hNodeDown he h1), trivial⟩
  | str h1 =>
    rintro _ ⟨_, he⟩; exact ⟨.str (hNodeDown he h1), he⟩
  | lam h1 h2 h3 =>
    rintro _ ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    exact ⟨.lam h10 (hAgreeDown _ _ _ he h2) h3, ⟨hch.1, hch.2, inBaseEnv_restricts hσ h3⟩⟩
  | pi h1 h2 h3 =>
    rintro _ ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    exact ⟨.pi h10 (hAgreeDown _ _ _ he h2) h3, ⟨hch.1, hch.2, inBaseEnv_restricts hσ h3⟩⟩
  | app h1 _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.1⟩
    have p_d2 := ih2 hLoc ⟨hσ, hch.2⟩
    have p_d3 := ih3 hLoc ⟨p_d1.2, p_d2.2⟩
    exact ⟨.app h10 p_d1.1 p_d2.1 p_d3.1, p_d3.2⟩
  | letE h1 _ _ ih1 ih2 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.2.1⟩
    have p_d2 := ih2 hLoc ⟨inBaseEnv_push hσ p_d1.2, hch.2.2⟩
    exact ⟨.letE h10 p_d1.1 p_d2.1, p_d2.2⟩
  | proj h1 _ _ ih1 ih2 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch⟩
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.proj h10 p_d1.1 p_d2.1, p_d2.2⟩
  | beta _ ih =>
    rintro hLoc ⟨hf, ha⟩
    have p_d1 := ih hLoc ⟨inBaseEnv_push hf.2.2 ha, hf.2.1⟩
    exact ⟨.beta p_d1.1, p_d1.2⟩
  | stuckApp h1 =>
    rintro _ ⟨hf, ha⟩
    exact ⟨.stuckApp h1, ⟨hf, ⟨ha, trivial⟩⟩⟩
  | neutralApp h1 =>
    rintro _ ⟨hf, ha⟩
    exact ⟨.neutralApp h1, ⟨hf.1, inBaseList_append hf.2 ⟨ha, trivial⟩⟩⟩
  | applySpineNil => intro _ ⟨hf, _⟩; exact ⟨.applySpineNil, hf⟩
  | applySpineCons _ _ ih1 ih2 =>
    rintro hLoc ⟨hf, ha, hargs⟩
    have p_d1 := ih1 hLoc ⟨hf, ha⟩
    have p_d2 := ih2 hLoc ⟨p_d1.2, hargs⟩
    exact ⟨.applySpineCons p_d1.1 p_d2.1, p_d2.2⟩
  | ctorProjNever h1 h2 h3 h4 h5 =>
    intro _ hs
    exact ⟨.ctorProjNever h1 h2 h3 h4 (hNeverZeroDown _ h5),
      inBaseList_iff.mp hs.2 _ (List.mem_of_getElem? h4)⟩
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    intro hLoc hs
    have p_d1 := ih1 (localsInBase_rescope hLoc) hs
    have p_d2 := ih2 (localsInBase_rescope hLoc) ⟨hs, p_d1.2⟩
    exact ⟨.ctorProjChecked h1 h2 h3 h4 p_d1.1 p_d2.1, inBaseList_iff.mp hs.2 _ (List.mem_of_getElem? h4)⟩
  | neutralProj h1 => intro _ hs; exact ⟨.neutralProj h1, ⟨hs, trivial⟩⟩
  | strProj _ _ _ ih1 ih2 ih3 =>
    intro hLoc hs
    have p_d1 := ih1 hLoc hs
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc p_d2.2
    exact ⟨.strProj p_d1.1 p_d2.1 p_d3.1, p_d3.2⟩
  | strNil h1 h2 h3 h4 h5 h6 h7 _ h9 ih1 ih2 =>
    intro hLoc _
    have p6 := hNamedP _ _ _ h6
    have p7 := hNamedP _ _ _ h7
    have p_d1 := ih1 hLoc ⟨p7.2, p6.2⟩
    exact ⟨.strNil h1 h2 h3 h4 h5 p6.1 p7.1 p_d1.1
      (fun hc => (ih2 hc hLoc p_d1.2).1), p_d1.2⟩
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hLoc _
    have p_d1 := ih1 hLoc trivial
    have p5 := hNamedP _ _ _ h5
    have p6 := hNamedP _ _ _ h6
    have p7 := hNamedP _ _ _ h7
    have p_d2 := ih2 hLoc ⟨p6.2, p5.2⟩
    have p_d3 := ih3 hLoc ⟨p7.2, trivial⟩
    have p_d4 := ih4 hLoc ⟨p_d2.2, p_d3.2⟩
    have p_d5 := ih5 hLoc ⟨p_d4.2, p_d1.2⟩
    exact ⟨.strCons p_d1.1 h2 h3 h4 p5.1 p6.1 p7.1 p_d2.1 p_d3.1 p_d4.1 p_d5.1
      (fun hc => (ih6 hc hLoc p_d5.2).1), p_d5.2⟩
  | strCtor h1 _ h3 h4 _ ih1 ih2 =>
    intro hLoc he
    have p_d1 := ih1 hLoc trivial
    have p4 := hNamedP _ _ _ h4
    have p_d2 := ih2 hLoc ⟨p4.2, p_d1.2⟩
    exact ⟨.strCtor (hNodeDown he h1) p_d1.1 (hStrWrapDown _ h3) p4.1 p_d2.1, p_d2.2⟩
  | stringIO h1 h2 h3 =>
    intro _ he; have p2 := hNamedP _ _ _ h2
    exact ⟨.stringIO h1 p2.1 (hStrSchemaDown _ he h3), p2.2⟩
  | stringFullSchema h1 h2 h3 =>
    intro _ he; have p2 := hNamedP _ _ _ h2
    exact ⟨.stringFullSchema h1 p2.1 (hStrSchemaDown _ he h3), p2.2⟩
  | asNatLit _ ih => intro hLoc hv; exact ⟨.asNatLit (ih hLoc hv).1, trivial⟩
  | asNatZero _ h2 ih => intro hLoc hv; exact ⟨.asNatZero (ih hLoc hv).1 h2, trivial⟩
  | asNatSucc _ h2 _ ih1 ih2 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc hv
    exact ⟨.asNatSucc p_d1.1 h2 (ih2 hLoc p_d1.2.2.1).1, trivial⟩
  | whnfRefl => intro _ hv; exact ⟨.whnfRefl, hv⟩
  | whnfStep _ _ ih1 ih2 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc hv
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.whnfStep p_d1.1 p_d2.1, p_d2.2⟩
  | stepLocal _ _ h3 ih1 ih2 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc ⟨trivial, (hLoc _ _ h3).2 _ rfl⟩
    have p_d2 := ih2 hLoc ⟨p_d1.2, hv.2⟩
    exact ⟨.stepLocal p_d1.1 p_d2.1 h3, p_d2.2⟩
  | stepLet _ ih =>
    intro hLoc hv
    have p_d := ih hLoc ⟨hv.1.1, hv.2⟩
    exact ⟨.stepLet p_d.1, p_d.2⟩
  | stepProj _ _ _ ih1 ih2 ih3 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc hv.1
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨p_d2.2, hv.2⟩
    exact ⟨.stepProj p_d1.1 p_d2.1 p_d3.1, p_d3.2⟩
  | stepSucc h1 h2 h3 h4 h5 _ ih =>
    intro hLoc hv
    exact ⟨.stepSucc h1 h2 h3 h4 h5 (ih hLoc hv.2.1).1, trivial⟩
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc hv.2.1
    have p_d2 := ih2 hLoc hv.2.2.1
    have p6 := hNatResP _ _ _ _ h6
    exact ⟨.stepNative h1 h2 h3 p_d1.1 p_d2.1 p6.1, p6.2⟩
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    intro hLoc hv
    have hvalLt := hDeclValLt _ _ _ _ h1 h2
    have hσ0 : InBaseEnv N _ := inBaseEnv_of_isRoot h5
    have p_d1 := ih1 hLoc ⟨hσ0, hvalLt⟩
    have p_d2 := ih2 hLoc ⟨p_d1.2, hv.2⟩
    exact ⟨.stepDelta h1 h2 h3 h4 h5 p_d1.1 p_d2.1, p_d2.2⟩
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    intro hLoc hv
    have hm0 := inBaseList_iff.mp hv.2 _ (List.mem_of_getElem? h4)
    have p_d1 := ih1 hLoc hm0
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc p_d2.2
    have p_d4 := ih4 hLoc p_d3.2
    have p_d5 := ih5 hLoc ⟨inBaseList_take _ hv.2, p_d4.2⟩
    have hσ0 : InBaseEnv N _ := inBaseEnv_of_isRoot h15
    have hrhsLt := hDeclRhsLt _ _ _ _ _ _ _ _ _ _ h1 h2 (List.mem_of_find?_eq_some h9)
    have p_d6 := ih6 hLoc ⟨hσ0, hrhsLt⟩
    have p_d7 := ih7 hLoc ⟨p_d6.2, inBaseList_append (inBaseList_append (inBaseList_take _ hv.2)
      (inBaseList_drop _ p_d4.2.2)) (inBaseList_drop _ hv.2)⟩
    exact ⟨.stepIota h1 h2 h3 h4 p_d1.1 p_d2.1 p_d3.1 p_d4.1 h9 h10 h11 h12 h13 p_d5.1 h15 p_d6.1 p_d7.1, p_d7.2⟩
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    intro hLoc hv
    have hm0 := inBaseList_iff.mp hv.2 _ (List.mem_of_getElem? h3)
    have p_d1 := ih1 hLoc hm0
    have p_d2 := ih2 hLoc ⟨inBaseList_take _ hv.2, p_d1.2⟩
    have hf := inBaseList_iff.mp hv.2 _ (List.mem_of_getElem? h6)
    have hrep := p_d1.2.2.2.2.1
    have p_d3 := ih3 hLoc ⟨hf, hrep⟩
    have p_d4 := ih4 hLoc ⟨p_d3.2, inBaseList_drop _ hv.2⟩
    exact ⟨.stepQuot h1 h2 h3 p_d1.1 p_d2.1 h6 p_d3.1 p_d4.1 h9, p_d4.2⟩
  | iotaPlain => intro _ hm; exact ⟨.iotaPlain, hm⟩
  | iotaKLike _ ih => intro hLoc hm; have p := ih hLoc hm; exact ⟨.iotaKLike p.1, p.2⟩
  | etaSame => intro _ hm; exact ⟨.etaSame, hm⟩
  | etaExpand h1 _ ih => intro hLoc hm; have p := ih hLoc hm; exact ⟨.etaExpand h1 p.1, p.2⟩
  | litSame => intro _ hm; exact ⟨.litSame, hm⟩
  | litNat h1 => intro _ _; have p := hNatCtorP _ _ h1; exact ⟨.litNat p.1, p.2⟩
  | litStr _ _ ih1 ih2 =>
    intro hLoc hm
    have p_d1 := ih1 hLoc hm
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.litStr p_d1.1 p_d2.1, p_d2.2⟩
  | checkK => intro _ _; exact ⟨.checkK, trivial⟩
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    rintro hLoc ⟨hpre, hm⟩
    have p_d1 := ih1 hLoc hpre
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc p_d2.2
    have p_d4 := ih4 hLoc p_d1.2
    have p_d5 := ih5 hLoc ⟨inBaseList_take _ hm.2, inBaseList_take _ p_d4.2.2⟩
    exact ⟨.checkPositive p_d1.1 p_d2.1 p_d3.1 h4 h5 h6 h7 p_d4.1 h9 p_d5.1, trivial⟩
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    rintro hLoc ⟨hpre, hm⟩
    have p_d1 := ih1 hLoc hpre
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc p_d2.2
    have p_d4 := ih4 (localsInBase_rescope hLoc) hm
    have p_d5 := ih5 hLoc ⟨p_d4.2, p_d1.2⟩
    exact ⟨.checkFamily p_d1.1 p_d2.1 p_d3.1 p_d4.1 p_d5.1, trivial⟩
  | quotPositive h1 h2 h3 _ ih =>
    rintro hLoc ⟨hpre, hm⟩
    have ha := inBaseList_iff.mp hpre _ (List.mem_of_getElem? h2)
    have hrel := inBaseList_iff.mp hpre _ (List.mem_of_getElem? h3)
    have p_d := ih hLoc ⟨⟨hm.2.1, hm.2.2.1, trivial⟩, ⟨ha, hrel, trivial⟩⟩
    exact ⟨.quotPositive h1 h2 h3 p_d.1, trivial⟩
  | quotFamily _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hpre, hm⟩
    have p_d1 := ih1 hLoc hpre
    have p_d2 := ih2 (localsInBase_rescope hLoc) hm
    have p_d3 := ih3 hLoc ⟨p_d2.2, p_d1.2⟩
    exact ⟨.quotFamily p_d1.1 p_d2.1 p_d3.1, trivial⟩
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ h11 h12 ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hLoc hm
    have p_d1 := ih1 hLoc hm
    have p_d2 := ih2 hLoc p_d1.2
    have p8 := hNamedP _ _ _ h8
    have p_d3 := ih3 hLoc ⟨p8.2, inBaseList_take _ p_d2.2.2⟩
    have p_d4 := ih4 hLoc p_d3.2
    exact ⟨.kCtor p_d1.1 p_d2.1 h3 h4 h5 h6 h7 p8.1 p_d3.1 p_d4.1
      (fun ht => (ih5 ht hLoc ⟨p_d4.2, p_d2.2⟩).1) (fun hf => (ih6 hf hLoc ⟨p_d2.2, p_d4.2⟩).1), p_d3.2⟩
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hm
    have p_d1 := ih1 (localsInBase_rescope hLoc) hm
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨p_d2.2, p_d2.2.2⟩
    have p13 := hNamedP _ _ _ h13
    have p_d4 := ih4 hLoc ⟨p13.2, inBaseList_take _ p_d2.2.2⟩
    have p_d5 := ih5 hLoc ⟨hm, p_d4.2⟩
    exact ⟨.structEta h1 h2 p_d1.1 p_d2.1 p_d3.1 h6 h7
      (h8.imp id fun ⟨lv, hlv, hpos⟩ => ⟨lv, by change lv₀ _ = _; rw [← hLvlDown (hDeclResLt _ _ _ _ _ _ _ _ _ _ _ h6 h7)]; exact hlv, hpos⟩)
      h9 h10 h11 h12 p13.1 p_d4.1 p_d5.1, p_d5.2⟩
  | etaNotProp _ ih => intro hLoc ⟨hty, _⟩; exact ⟨.etaNotProp (ih hLoc hty).1, trivial⟩
  | etaProofOnly _ _ ih1 ih2 =>
    rintro hLoc ⟨hty, hta⟩; exact ⟨.etaProofOnly (ih1 hLoc hty).1 (ih2 hLoc hta).1, trivial⟩
  | etaFieldsDone => intro _ ⟨_, hacc⟩; exact ⟨.etaFieldsDone, hacc⟩
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hm, hacc⟩
    have p_d1 := ih1 hLoc hm
    have p_d2 := ih2 hLoc ⟨hacc, p_d1.2⟩
    have p_d3 := ih3 hLoc ⟨hm, p_d2.2⟩
    exact ⟨.etaFieldsNext h1 p_d1.1 p_d2.1 p_d3.1, p_d3.2⟩
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 =>
    intro hLoc hta
    have p_d1 := ih1 hLoc trivial
    have p_d2 := ih2 hLoc ⟨p_d1.2, inBaseList_take _ hta⟩
    have p_d3 := ih3 hLoc p_d2.2
    exact ⟨.proofOnly h1 h2 h3 h4 p_d1.1 p_d2.1 p_d3.1, trivial⟩
  | fieldsEnd _ h2 ih => intro hLoc hT; exact ⟨.fieldsEnd (ih hLoc hT).1 h2, trivial⟩
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hT
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc p_d2.2
    have p_d4 := ih4 hLoc ⟨p_d1.2, inBaseVal_rigidVar p_d2.2⟩
    have p_d5 := ih5 hLoc p_d4.2
    exact ⟨.fieldsStep p_d1.1 h2 p_d2.1 p_d3.1 h5 h6 p_d4.1 p_d5.1, trivial⟩
  | instManyNil => intro _ ⟨hT, _⟩; exact ⟨.instManyNil, hT⟩
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hT, ha, hargs⟩
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc ⟨p_d1.2, ha⟩
    have p_d3 := ih3 hLoc ⟨p_d2.2, hargs⟩
    exact ⟨.instManyCons p_d1.1 h2 p_d2.1 p_d3.1, p_d3.2⟩
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    intro hLoc hpre
    have p_d1 := ih1 hLoc trivial
    have p_d2 := ih2 hLoc ⟨p_d1.2, hpre⟩
    have p_d3 := ih3 hLoc p_d2.2
    have p_d4 := ih4 hLoc p_d3.2
    exact ⟨.majorPremise p_d1.1 p_d2.1 p_d3.1 h4 p_d4.1, p_d4.2⟩
  | sameFamily _ _ h3 _ ih1 ih2 ih3 =>
    rintro hLoc ⟨ha, he⟩
    have p_d1 := ih1 hLoc ha
    have p_d2 := ih2 hLoc he
    have p_d3 := ih3 hLoc ⟨p_d1.2.2, p_d2.2.2⟩
    exact ⟨.sameFamily p_d1.1 p_d2.1 h3 p_d3.1, trivial⟩
  | convArgsNil => intro _ _; exact ⟨.convArgsNil, trivial⟩
  | convArgsCons _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨⟨hx, hxs⟩, ⟨hy, hys⟩⟩
    exact ⟨.convArgsCons (fun ht => (ih1 ht hLoc ⟨hx, hy⟩).1) (fun hf => (ih2 hf hLoc ⟨hy, hx⟩).1)
      (ih3 hLoc ⟨hxs, hys⟩).1, trivial⟩
  | convRefl => intro _ _; exact ⟨.convRefl, trivial⟩
  | convCong _ ih => intro hLoc hxy; exact ⟨.convCong (ih hLoc hxy).1, trivial⟩
  | convStepL _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hx
    exact ⟨.convStepL p_d1.1 (fun ht => (ih2 ht hLoc ⟨p_d1.2, hy⟩).1) (fun hf => (ih3 hf hLoc ⟨hy, p_d1.2⟩).1), trivial⟩
  | convStepR _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hy
    exact ⟨.convStepR p_d1.1 (fun ht => (ih2 ht hLoc ⟨hx, p_d1.2⟩).1) (fun hf => (ih3 hf hLoc ⟨p_d1.2, hx⟩).1), trivial⟩
  | convWhnfL _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hx
    exact ⟨.convWhnfL p_d1.1 (fun ht => (ih2 ht hLoc ⟨p_d1.2, hy⟩).1) (fun hf => (ih3 hf hLoc ⟨hy, p_d1.2⟩).1), trivial⟩
  | convWhnfR _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hy
    exact ⟨.convWhnfR p_d1.1 (fun ht => (ih2 ht hLoc ⟨hx, p_d1.2⟩).1) (fun hf => (ih3 hf hLoc ⟨p_d1.2, hx⟩).1), trivial⟩
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hx
    have p_d2 := ih2 hLoc hy
    have p_d5 := ih5 hLoc ⟨hx, inBaseVal_rigidVar p_d1.2⟩
    have p_d6 := ih6 hLoc ⟨hy, inBaseVal_rigidVar p_d1.2⟩
    exact ⟨.convLam p_d1.1 p_d2.1 (fun ht => (ih3 ht hLoc ⟨p_d1.2, p_d2.2⟩).1) (fun hf => (ih4 hf hLoc ⟨p_d2.2, p_d1.2⟩).1)
      h5 h6 h7 h8 p_d5.1 p_d6.1 (fun ht => (ih7 ht hLoc ⟨p_d5.2, p_d6.2⟩).1) (fun hf => (ih8 hf hLoc ⟨p_d6.2, p_d5.2⟩).1), trivial⟩
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hx
    have p_d2 := ih2 hLoc hy
    have p_d5 := ih5 hLoc ⟨hx, inBaseVal_rigidVar p_d1.2⟩
    have p_d6 := ih6 hLoc ⟨hy, inBaseVal_rigidVar p_d1.2⟩
    exact ⟨.convPi h1 h2 p_d1.1 p_d2.1 (fun ht => (ih3 ht hLoc ⟨p_d1.2, p_d2.2⟩).1) (fun hf => (ih4 hf hLoc ⟨p_d2.2, p_d1.2⟩).1)
      h7 h8 h9 h10 p_d5.1 p_d6.1 (fun ht => (ih7 ht hLoc ⟨p_d5.2, p_d6.2⟩).1) (fun hf => (ih8 hf hLoc ⟨p_d6.2, p_d5.2⟩).1), trivial⟩
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hx
    have p_d2 := ih2 hLoc hy
    have p_d5 := ih5 hLoc ⟨hx, trivial⟩
    have p_d6 := ih6 hLoc ⟨hy, trivial⟩
    exact ⟨.convPiUnused h1 h2 (hPiAvoidsDown _ hx h3) (hPiAvoidsDown _ hy h4) p_d1.1 p_d2.1
      (fun ht => (ih3 ht hLoc ⟨p_d1.2, p_d2.2⟩).1) (fun hf => (ih4 hf hLoc ⟨p_d2.2, p_d1.2⟩).1)
      p_d5.1 p_d6.1 (fun ht => (ih7 ht hLoc ⟨p_d5.2, p_d6.2⟩).1) (fun hf => (ih8 hf hLoc ⟨p_d6.2, p_d5.2⟩).1), trivial⟩
  | convNeutral h1 _ ih =>
    rintro hLoc ⟨hx, hy⟩
    exact ⟨.convNeutral h1 (ih hLoc ⟨hx.1, hx.2, hy.2⟩).1, trivial⟩
  | convProj _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hx, hy⟩
    exact ⟨.convProj (fun ht => (ih1 ht hLoc ⟨hx.1, hy.1⟩).1) (fun hf => (ih2 hf hLoc ⟨hy.1, hx.1⟩).1)
      (ih3 hLoc ⟨hx.1, hx.2, hy.2⟩).1, trivial⟩
  | convStuck _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hx, hy⟩
    exact ⟨.convStuck (fun ht => (ih1 ht hLoc ⟨hx.1, hy.1⟩).1) (fun hf => (ih2 hf hLoc ⟨hy.1, hx.1⟩).1)
      (ih3 hLoc ⟨hx.1, hx.2, hy.2⟩).1, trivial⟩
  | convStrEq h1 h2 =>
    rintro _ ⟨h1lt, h2lt⟩
    exact ⟨.convStrEq (hNodeDown h1lt h1) (hNodeDown h2lt h2), trivial⟩
  | convNatZero h1 h2 => intro _ _; exact ⟨.convNatZero h1 h2, trivial⟩
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    rintro hLoc ⟨hx, hy⟩
    have hpx := inBaseVal_natPredV h1 hx
    have hpy := inBaseVal_natPredV h2 hy
    exact ⟨.convNatPred h1 h2 (fun ht => (ih1 ht hLoc ⟨hpx, hpy⟩).1) (fun hf => (ih2 hf hLoc ⟨hpy, hpx⟩).1), trivial⟩
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hin
    have p_d1 := ih1 hLoc hin.1
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc hin.2
    exact ⟨.convProof h1 h2 p_d1.1 p_d2.1 p_d3.1 (fun ht => (ih4 ht hLoc ⟨p_d1.2, p_d3.2⟩).1)
      (fun hf => (ih5 hf hLoc ⟨p_d3.2, p_d1.2⟩).1), trivial⟩
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    rintro hLoc ⟨hl, hn⟩
    exact ⟨(restrict_convEta_arm hLoc hl hn ih1 ih2 h3 ih3 ih4 ih5 ih6 h8 h9 h10 h11 h12 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14).1, trivial⟩
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    rintro hLoc ⟨hn, hl⟩
    exact ⟨(restrict_convEta_arm hLoc hl hn ih1 ih2 h3 ih3 ih4 ih5 ih6 h8 h9 h10 h11 h12 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14).2, trivial⟩
  | convNatL h1 _ ih =>
    rintro hLoc ⟨_, hn⟩
    have p := hNatCtorP _ _ h1
    exact ⟨.convNatL p.1 (ih hLoc ⟨p.2, hn⟩).1, trivial⟩
  | convNatR h1 _ ih =>
    rintro hLoc ⟨hn, _⟩
    have p := hNatCtorP _ _ h1
    exact ⟨.convNatR p.1 (ih hLoc ⟨hn, p.2⟩).1, trivial⟩
  | convStrL _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hs, hn⟩
    have p_d1 := ih1 hLoc hs
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.convStrL p_d1.1 p_d2.1 (ih3 hLoc ⟨p_d2.2, hn⟩).1, trivial⟩
  | convStrR _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hn, hs⟩
    have p_d1 := ih1 hLoc hs
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.convStrR p_d1.1 p_d2.1 (ih3 hLoc ⟨hn, p_d2.2⟩).1, trivial⟩
  | convStructEta _ ih => intro hLoc hxy; exact ⟨.convStructEta (ih hLoc hxy).1, trivial⟩
  | convStructEtaR _ ih => intro hLoc ⟨hx, hy⟩; exact ⟨.convStructEtaR (ih hLoc ⟨hy, hx⟩).1, trivial⟩
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hin
    have p_d1 := ih1 hLoc hin.1
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc hin.2
    exact ⟨.convUnit h1 h2 p_d1.1 p_d2.1 h5 h6 h7 h8 h9 h10 h11 p_d3.1
      (fun ht => (ih4 ht hLoc ⟨p_d2.2, p_d3.2⟩).1) (fun hf => (ih5 hf hLoc ⟨p_d3.2, p_d2.2⟩).1), trivial⟩
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hin
    have p_d1 := ih1 hLoc hin.1
    have p_d2 := ih2 hLoc hin.2
    exact ⟨.etaConv h1 h2 h3 h4 h5 p_d1.1 p_d2.1 (fun ht => (ih3 ht hLoc ⟨p_d1.2, p_d2.2⟩).1)
      (fun hf => (ih4 hf hLoc ⟨p_d2.2, p_d1.2⟩).1) (ih5 hLoc ⟨hin.1, inBaseList_drop _ hin.2.2⟩).1, trivial⟩
  | etaConvFieldsNil => intro _ _; exact ⟨.etaConvFieldsNil, trivial⟩
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 =>
    rintro hLoc ⟨hx, ha, hrest⟩
    have p_d1 := ih1 hLoc hx
    exact ⟨.etaConvFieldsCons p_d1.1 (fun ht => (ih2 ht hLoc ⟨p_d1.2, ha⟩).1)
      (fun hf => (ih3 hf hLoc ⟨ha, p_d1.2⟩).1) (ih4 hLoc ⟨hx, hrest⟩).1, trivial⟩
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hin
    exact ⟨restrict_etaConvPartial_arm (nd₀ := nd₀) (sl₀ := sl₀) (lv₀ := lv₀) hLoc hin h1 h2 h3 h4 h5 ih1 ih2 ih3 ih4 ih5, trivial⟩
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    intro hLoc hin
    exact ⟨restrict_etaConvUnderStep_arm (nd₀ := nd₀) (sl₀ := sl₀) (lv₀ := lv₀) hLoc hin ih1 h2 ih2 h4 h5 h6 h7 h8 ih3 ih4 ih5 ih6, trivial⟩
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 =>
    intro hLoc hin
    exact ⟨restrict_etaConvUnderDone_arm (nd₀ := nd₀) (sl₀ := sl₀) (lv₀ := lv₀) hLoc hin h1 h2 h3 h4 ih1, trivial⟩
  | spinesNil => intro _ _; exact ⟨.spinesNil, trivial⟩
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hh, hxs, hys⟩
    have hxs' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hxs z (List.mem_append_left _ hz)
    have ha := inBaseList_iff.mp hxs _ (List.mem_append_right _ (.head _))
    have hys' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hys z (List.mem_append_left _ hz)
    have hb := inBaseList_iff.mp hys _ (List.mem_append_right _ (.head _))
    exact ⟨.spinesApp (ih1 hLoc ⟨hh, hxs', hys'⟩).1 (fun ht => (ih2 ht hLoc ⟨ha, hb⟩).1)
      (fun hf => (ih3 hf hLoc ⟨hb, ha⟩).1), trivial⟩
  | spinesProof _ h2 _ ih1 ih2 =>
    rintro hLoc ⟨hh, hxs, hys⟩
    have hxs' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hxs z (List.mem_append_left _ hz)
    have hys' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hys z (List.mem_append_left _ hz)
    exact ⟨.spinesProof (ih1 hLoc ⟨hh, hxs', hys'⟩).1 h2 (ih2 hLoc trivial).1, trivial⟩
  | spinesAbsent _ h2 h3 ih1 =>
    rintro hLoc ⟨hh, hxs, hys⟩
    have hxs' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hxs z (List.mem_append_left _ hz)
    have hys' := inBaseList_iff.mpr fun z hz => inBaseList_iff.mp hys z (List.mem_append_left _ hz)
    exact ⟨.spinesAbsent (ih1 hLoc ⟨hh, hxs', hys'⟩).1 h2 (hAbsentDown _ _ h3), trivial⟩
  | sigArg h1 _ _ ih1 ih2 =>
    intro hLoc _
    have p_d1 := ih1 hLoc trivial
    exact ⟨.sigArg h1 p_d1.1 (ih2 hLoc p_d1.2).1, trivial⟩
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    intro hLoc hT
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.teleHere p_d1.1 h2 p_d2.1 (ih3 hLoc p_d2.2).1 h5, trivial⟩
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    intro hLoc hT
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨p_d1.2, inBaseVal_rigidVar p_d2.2⟩
    exact ⟨.teleNext h1 p_d1.1 h3 p_d2.1 h5 h6 p_d3.1 (ih4 hLoc p_d3.2).1, trivial⟩
  | congRefl => intro _ _; exact ⟨.congRefl, trivial⟩
  | congClosure h1 => intro _ ⟨hx, hy⟩; exact ⟨.congClosure (hSameClosureDown _ _ hx hy h1), trivial⟩
  | congConv _ _ ih1 ih2 =>
    rintro hLoc ⟨hx, hy⟩
    exact ⟨.congConv (fun ht => (ih1 ht hLoc ⟨hx, hy⟩).1) (fun hf => (ih2 hf hLoc ⟨hy, hx⟩).1), trivial⟩
  | congOfBody _ ih => intro hLoc hxy; exact ⟨.congOfBody (ih hLoc hxy).1, trivial⟩
  | congNeutral h1 _ ih =>
    rintro hLoc ⟨hx, hy⟩; exact ⟨.congNeutral h1 (ih hLoc ⟨hx.2, hy.2⟩).1, trivial⟩
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hx
    have p_d2 := ih2 hLoc hy
    have p_d5 := ih5 hLoc ⟨hx, inBaseVal_rigidVar p_d1.2⟩
    have p_d6 := ih6 hLoc ⟨hy, inBaseVal_rigidVar p_d1.2⟩
    exact ⟨.congPi p_d1.1 p_d2.1 (fun ht => (ih3 ht hLoc ⟨p_d1.2, p_d2.2⟩).1) (fun hf => (ih4 hf hLoc ⟨p_d2.2, p_d1.2⟩).1)
      h5 h6 h7 h8 p_d5.1 p_d6.1 (fun ht => (ih7 ht hLoc ⟨p_d5.2, p_d6.2⟩).1) (fun hf => (ih8 hf hLoc ⟨p_d6.2, p_d5.2⟩).1), trivial⟩
  | congArgsNil => intro _ _; exact ⟨.congArgsNil, trivial⟩
  | congArgsCons _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨⟨hx, hxs⟩, ⟨hy, hys⟩⟩
    exact ⟨.congArgsCons (fun ht => (ih1 ht hLoc ⟨hx, hy⟩).1) (fun hf => (ih2 hf hLoc ⟨hy, hx⟩).1)
      (ih3 hLoc ⟨hxs, hys⟩).1, trivial⟩
  | congBodyRefl => intro _ _; exact ⟨.congBodyRefl, trivial⟩
  | congBodyClosure h1 => intro _ ⟨hx, hy⟩; exact ⟨.congBodyClosure (hSameClosureDown _ _ hx hy h1), trivial⟩
  | congBodyNeutral h1 _ ih =>
    rintro hLoc ⟨hx, hy⟩; exact ⟨.congBodyNeutral h1 (ih hLoc ⟨hx.2, hy.2⟩).1, trivial⟩
  | congBodyProj _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hx, hy⟩
    exact ⟨.congBodyProj (fun ht => (ih1 ht hLoc ⟨hx.1, hy.1⟩).1) (fun hf => (ih2 hf hLoc ⟨hy.1, hx.1⟩).1)
      (ih3 hLoc ⟨hx.2, hy.2⟩).1, trivial⟩
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    rintro hLoc ⟨hx, hy⟩
    have p_d1 := ih1 hLoc hx
    have p_d2 := ih2 hLoc hy
    have p_d5 := ih5 hLoc ⟨hx, inBaseVal_rigidVar p_d1.2⟩
    have p_d6 := ih6 hLoc ⟨hy, inBaseVal_rigidVar p_d1.2⟩
    exact ⟨.congBodyLam p_d1.1 p_d2.1 (fun ht => (ih3 ht hLoc ⟨p_d1.2, p_d2.2⟩).1) (fun hf => (ih4 hf hLoc ⟨p_d2.2, p_d1.2⟩).1)
      h5 h6 h7 h8 p_d5.1 p_d6.1 (fun ht => (ih7 ht hLoc ⟨p_d5.2, p_d6.2⟩).1) (fun hf => (ih8 hf hLoc ⟨p_d6.2, p_d5.2⟩).1), trivial⟩
  | congBodyPi _ ih => intro hLoc hxy; exact ⟨.congBodyPi (ih hLoc hxy).1, trivial⟩
  | domLam _ ih =>
    intro hLoc hv; have p := ih hLoc ⟨hv.2.2, hv.1⟩; exact ⟨.domLam p.1, p.2⟩
  | domPi _ ih =>
    intro hLoc hv; have p := ih hLoc ⟨hv.2.2, hv.1⟩; exact ⟨.domPi p.1, p.2⟩
  | domLamType => intro _ hv; exact ⟨.domLamType, hv.1⟩
  | constType h1 h2 h3 _ ih =>
    intro hLoc _
    have hσ0 : InBaseEnv N _ := inBaseEnv_of_isRoot h3
    have p_d := ih hLoc ⟨hσ0, hDeclTyLt _ _ h1⟩
    exact ⟨.constType h1 h2 h3 p_d.1, p_d.2⟩
  | headRigid => intro _ hh; exact ⟨.headRigid, hh⟩
  | headLoc => intro _ hh; exact ⟨.headLoc, hh.1⟩
  | headConst h1 h2 h3 _ ih =>
    intro hLoc _; have p := ih hLoc trivial; exact ⟨.headConst h1 h2 h3 p.1, p.2⟩
  | headProj _ _ ih1 ih2 =>
    intro hLoc hh
    have p_d1 := ih1 hLoc hh
    have p_d2 := ih2 hLoc ⟨hh, p_d1.2⟩
    exact ⟨.headProj p_d1.1 p_d2.1, p_d2.2⟩
  | headStuck _ ih =>
    intro hLoc hh
    have p_d := ih hLoc hh
    exact ⟨.headStuck p_d.1, p_d.2⟩
  | headLet =>
    intro _ hh
    exact ⟨.headLet, hh.2⟩
  | inferBound h1 h2 _ ih =>
    rintro hLoc ⟨hσ, he⟩
    have p_d := ih hLoc (inBaseEnv_cell hσ h2)
    exact ⟨.inferBound (hNodeDown he h1) h2 p_d.1, p_d.2⟩
  | inferFree h1 h2 h3 =>
    rintro hLoc ⟨_, he⟩
    exact ⟨.inferFree (hNodeDown he h1) h2 h3, (hLoc _ _ h2).1⟩
  | inferSort h1 h2 h3 =>
    rintro _ ⟨_, he⟩
    have h10 := hNodeDown he h1
    have hlvLt : _ < L := hSortLvl h10
    exact ⟨.inferSort h10 (by change lv₀ _ = _; rw [← hLvlDown hlvLt]; exact h2)
      (fun hg => ⟨(h3 hg).1, fun hns => hLvlUsesDown ((h3 hg).2 hns) hlvLt⟩), trivial⟩
  | inferConst h1 h2 h3 h4 h5 _ ih =>
    rintro hLoc ⟨_, he⟩
    have h10 := hNodeDown he h1
    have husLt := hConstLvls h10
    have p_d := ih hLoc trivial
    exact ⟨.inferConst h10 (hArgsDown husLt h2) h3 h4
      (fun hg => ⟨(h5 hg).1, (h5 hg).2.1, fun hns j hj => hLvlUsesDown ((h5 hg).2.2 hns j hj) (husLt j hj)⟩)
      p_d.1, p_d.2⟩
  | inferNat h1 h2 h3 =>
    rintro _ ⟨_, he⟩
    have p3 := hNamedP _ _ _ h3
    exact ⟨.inferNat (hNodeDown he h1) h2 p3.1, p3.2⟩
  | inferStr h1 _ ih =>
    rintro hLoc ⟨_, he⟩
    have p_d := ih hLoc he
    exact ⟨.inferStr (hNodeDown he h1) p_d.1, p_d.2⟩
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨hσ, hch.2⟩
    have p_d4 := ih4 hLoc ⟨p_d2.2, p_d3.2⟩
    exact ⟨.appIOUses h10 p_d1.1 p_d2.1 h4 p_d3.1 p_d4.1, p_d4.2⟩
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨p_d2.2, trivial⟩
    exact ⟨.appIOAvoids h10 p_d1.1 p_d2.1 h4 (hPiAvoidsDown _ p_d2.2 h5) p_d3.1, p_d3.2⟩
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc p_d2.2
    have p_d4 := ih4 hLoc ⟨hσ, hch.2⟩
    have p_d7 := ih7 hLoc ⟨hσ, hch.2⟩
    have p_d8 := ih8 hLoc ⟨p_d2.2, p_d7.2⟩
    exact ⟨.appFullUses h10 p_d1.1 p_d2.1 h4 p_d3.1 p_d4.1
      (fun ht => (ih5 ht hLoc ⟨p_d3.2, p_d4.2⟩).1) (fun hf => (ih6 hf hLoc ⟨p_d4.2, p_d3.2⟩).1) p_d7.1 p_d8.1, p_d8.2⟩
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc p_d2.2
    have p_d4 := ih4 hLoc ⟨hσ, hch.2⟩
    have p_d7 := ih7 hLoc ⟨p_d2.2, trivial⟩
    exact ⟨.appFullAvoids h10 p_d1.1 p_d2.1 h4 p_d3.1 p_d4.1
      (fun ht => (ih5 ht hLoc ⟨p_d3.2, p_d4.2⟩).1) (fun hf => (ih6 hf hLoc ⟨p_d4.2, p_d3.2⟩).1)
      (hPiAvoidsDown _ p_d2.2 h9) p_d7.1, p_d7.2⟩
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have h20 := hNodeDown hch.1 h2
    have hch2 := hChildren h20
    exact restrict_appFullLamClosed_arm hLoc hσ h10 h20 hch.2 hch2.1 hch2.2 ih1 ih2 ih3 h6 h7 ih4 ih5 ih6 ih7 h12
  | inferAgree h1 h2 _ ih =>
    rintro hLoc ⟨hσ, he⟩
    have p_d := ih hLoc ⟨inBaseEnv_restricts hσ h2, he⟩
    exact ⟨.inferAgree (hAgreeDown _ _ _ he h1) h2 p_d.1, p_d.2⟩
  | lamIO h1 _ h3 h4 ih =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d := ih hLoc ⟨hσ, hch.1⟩
    exact ⟨.lamIO h10 p_d.1 (hAgreeDown _ _ _ he h3) h4, ⟨p_d.2, hch.2, inBaseEnv_restricts hσ h4⟩⟩
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨hσ, hch.1⟩
    have p_d4 := ih4 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar p_d3.2), hch.2⟩
    exact ⟨.lamFull h10 p_d1.1 p_d2.1 p_d3.1 h5 h6 p_d4.1 (hAgreeDown _ _ _ he h8) h9,
      ⟨p_d3.2, hch.2, inBaseEnv_restricts hσ h9⟩⟩
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨hσ, hch.1⟩
    have p_d4 := ih4 hLoc ⟨inBaseEnv_push hσ (inBaseVal_rigidVar p_d3.2), hch.2⟩
    have p_d5 := ih5 hLoc p_d4.2
    exact ⟨.inferPi h10 p_d1.1 p_d2.1 p_d3.1 h5 h6 p_d4.1 p_d5.1, trivial⟩
  | letIO h1 _ _ ih1 ih2 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.2.1⟩
    have p_d2 := ih2 hLoc ⟨inBaseEnv_push hσ p_d1.2, hch.2.2⟩
    exact ⟨.letIO h10 p_d1.1 p_d2.1, p_d2.2⟩
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨hσ, hch.2.1⟩
    have p_d4 := ih4 hLoc ⟨hσ, hch.1⟩
    have p_d7 := ih7 hLoc ⟨hσ, hch.2.1⟩
    have p_d8 := ih8 hLoc ⟨inBaseEnv_push hσ (by
      split
      · exact ⟨⟨p_d7.2, p_d4.2⟩, trivial⟩
      · exact p_d7.2), hch.2.2⟩
    exact ⟨.letFull h10 p_d1.1 p_d2.1 p_d3.1 p_d4.1
      (fun ht => (ih5 ht hLoc ⟨p_d4.2, p_d3.2⟩).1) (fun hf => (ih6 hf hLoc ⟨p_d3.2, p_d4.2⟩).1) p_d7.1 p_d8.1, p_d8.2⟩
  | inferProj h1 _ _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hσ, he⟩
    have h10 := hNodeDown he h1
    have hch := hChildren h10
    have p_d1 := ih1 hLoc ⟨hσ, hch⟩
    have p_d2 := ih2 hLoc ⟨hσ, hch⟩
    have p_d3 := ih3 hLoc ⟨p_d2.2, p_d1.2⟩
    exact ⟨.inferProj h10 p_d1.1 p_d2.1 p_d3.1, p_d3.2⟩
  | ioOfFull _ ih =>
    intro hLoc h; have p := ih (localsInBase_rescope hLoc) h; exact ⟨.ioOfFull p.1, p.2⟩
  | vSortIO => intro _ _; exact ⟨.vSortIO, trivial⟩
  | vSortFull h1 => intro _ _; exact ⟨.vSortFull h1, trivial⟩
  | vNat h1 h2 =>
    intro _ _; have p2 := hNamedP _ _ _ h2; exact ⟨.vNat h1 p2.1, p2.2⟩
  | vStr _ ih => intro hLoc h; have p := ih hLoc h; exact ⟨.vStr p.1, p.2⟩
  | vLamIO _ ih =>
    intro hLoc hv; have p := ih hLoc hv; exact ⟨.vLamIO p.1, ⟨p.2, hv.2.1, hv.2.2⟩⟩
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc ⟨hv.2.2, hv.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc hv
    have p_d4 := ih4 hLoc ⟨inBaseEnv_push hv.2.2 (inBaseVal_rigidVar p_d3.2), hv.2.1⟩
    exact ⟨.vLamFull p_d1.1 p_d2.1 p_d3.1 h4 h5 p_d4.1, ⟨p_d3.2, hv.2.1, hv.2.2⟩⟩
  | vPiIO h1 _ ih => intro hLoc hv; exact ⟨.vPiIO h1 (ih hLoc hv).1, trivial⟩
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc ⟨hv.2.2, hv.1⟩
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc hv
    have p_d4 := ih4 hLoc ⟨inBaseEnv_push hv.2.2 (inBaseVal_rigidVar p_d3.2), hv.2.1⟩
    have p_d5 := ih5 hLoc p_d4.2
    exact ⟨.vPiFull p_d1.1 p_d2.1 p_d3.1 h4 h5 p_d4.1 p_d5.1, trivial⟩
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc hv.1
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨hv, inBaseVal_rigidVar hv.1⟩
    have p_d4 := ih4 hLoc p_d3.2
    have p_d5 := ih5 hLoc p_d4.2
    exact ⟨.vLamTypeFull p_d1.1 p_d2.1 h3 h4 p_d3.1 p_d4.1 p_d5.1, trivial⟩
  | vNeutral _ _ ih1 ih2 =>
    intro hLoc hv
    have p_d1 := ih1 hLoc hv.1
    have p_d2 := ih2 hLoc ⟨inBaseVal_bare hv.1, p_d1.2, hv.2⟩
    exact ⟨.vNeutral p_d1.1 p_d2.1, p_d2.2⟩
  | vtypeVariant h1 _ ih =>
    intro hLoc hv
    have p_d := ih hLoc (inBaseVal_tagVariant h1 hv)
    exact ⟨.vtypeVariant h1 p_d.1, p_d.2⟩
  | vtypeIOOfFull _ ih =>
    intro hLoc hv; have p := ih (localsInBase_rescope hLoc) hv; exact ⟨.vtypeIOOfFull p.1, p.2⟩
  | spineNil => intro _ ⟨_, hT, _⟩; exact ⟨.spineNil, hT⟩
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hc, hT, ha, hargs⟩
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc ⟨p_d1.2, ha⟩
    have p_d3 := ih3 hLoc ⟨inBaseVal_snocApp hc ha, p_d2.2, hargs⟩
    exact ⟨.spineAppIO p_d1.1 h2 p_d2.1 p_d3.1, p_d3.2⟩
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rintro hLoc ⟨hc, hT, ha, hargs⟩
    exact restrict_spineAppFull_arm hLoc hc hT ha hargs ih1 h2 ih2 ih3 ih4 ih5 ih6 ih7
  | instPi _ ih =>
    rintro hLoc ⟨hp, ha⟩
    have p_d := ih hLoc ⟨inBaseEnv_push hp.2.2 ha, hp.2.1⟩
    exact ⟨.instPi p_d.1, p_d.2⟩
  | instLamType _ ih =>
    rintro hLoc ⟨hp, ha⟩
    have p_d := ih hLoc ⟨inBaseEnv_push hp.2.2 ha, hp.2.1⟩
    exact ⟨.instLamType p_d.1, p_d.2⟩
  | levelSort _ ih => intro hLoc hT; exact ⟨.levelSort (ih hLoc hT).1, trivial⟩
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    intro hLoc hT
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc p_d2.2
    have p_d4 := ih4 hLoc ⟨p_d1.2, inBaseVal_rigidVar p_d2.2⟩
    exact ⟨.levelPi p_d1.1 h2 p_d2.1 p_d3.1 h5 h6 p_d4.1 (ih5 hLoc p_d4.2).1, trivial⟩
  | levelNeutral _ _ _ ih1 ih2 ih3 =>
    intro hLoc hT
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.levelNeutral p_d1.1 p_d2.1 (ih3 hLoc p_d2.2).1, trivial⟩
  | propSort _ ih => intro hLoc hT; exact ⟨.propSort (ih hLoc hT).1, trivial⟩
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    intro hLoc hT
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc p_d1.2
    have p_d3 := ih3 hLoc ⟨p_d1.2, inBaseVal_rigidVar p_d2.2⟩
    exact ⟨.propPi p_d1.1 h2 p_d2.1 h4 h5 p_d3.1 (ih4 hLoc p_d3.2).1, trivial⟩
  | propYes _ _ _ h4 ih1 ih2 ih3 =>
    intro hLoc hT
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.propYes p_d1.1 p_d2.1 (ih3 hLoc p_d2.2).1 h4, trivial⟩
  | propNo _ _ _ h4 ih1 ih2 ih3 =>
    intro hLoc hT
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc p_d1.2
    exact ⟨.propNo p_d1.1 p_d2.1 (ih3 hLoc p_d2.2).1 h4, trivial⟩
  | propGuardSkip => intro _ _; exact ⟨.propGuardSkip, trivial⟩
  | propGuardCheck _ ih => intro hLoc hD; exact ⟨.propGuardCheck (ih hLoc hD).1, trivial⟩
  | projPropIO => intro _ _; exact ⟨.projPropIO, trivial⟩
  | projPropDeclared h1 => intro _ _; exact ⟨.projPropDeclared (hProjOwnerDown _ _ h1), trivial⟩
  | projPropCheck h1 _ ih => intro hLoc hst; exact ⟨.projPropCheck (hProjOwnerDown _ _ h1) (ih hLoc hst).1, trivial⟩
  | projType _ h2 h3 h4 h5 h6 _ _ _ _ _ h12 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    rintro hLoc ⟨hs, hst⟩
    exact restrict_projType_arm hLoc hs hst ih1 h2 h3 h4 h5 h6 ih2 ih3 ih4 ih5 ih6 h12 ih7 ih8
  | projFieldsDone => intro _ ⟨_, hT⟩; exact ⟨.projFieldsDone, hT⟩
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    rintro hLoc ⟨hs, hT⟩
    exact restrict_projFieldsUses_arm hLoc hs hT h1 ih1 h3 ih2 ih3 ih4 ih5 ih6
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    rintro hLoc ⟨hs, hT⟩
    have p_d1 := ih1 hLoc hT
    have p_d2 := ih2 hLoc ⟨p_d1.2, trivial⟩
    have p_d3 := ih3 hLoc ⟨hs, p_d2.2⟩
    exact ⟨.projFieldsAvoids h1 p_d1.1 h3 (hPiAvoidsDown _ p_d1.2 h4) p_d2.1 p_d3.1, p_d3.2⟩
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 =>
    rintro hLoc ⟨hσ, hv, ht⟩
    have p_d1 := ih1 hLoc ⟨hσ, hv⟩
    have p_d2 := ih2 hLoc ⟨hσ, ht⟩
    exact ⟨.checkValueBase p_d1.1 p_d2.1 (fun h => (ih3 h hLoc ⟨p_d1.2, p_d2.2⟩).1) (fun h => (ih4 h hLoc ⟨p_d2.2, p_d1.2⟩).1), trivial⟩
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    rintro hLoc ⟨hσ, hv, ht⟩
    have h10 := hNodeDown hv h1
    have h20 := hNodeDown ht h2
    have hch1 := hChildren h10
    have hch2 := hChildren h20
    exact restrict_checkValueLamSame_arm hLoc hσ h10 h20 hch1.1 hch1.2 hch2.2 ih1 h4 h5 ih2
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rintro hLoc ⟨hσ, hv, ht⟩
    have h10' := hNodeDown hv h1
    have h20' := hNodeDown ht h2
    have hch1 := hChildren h10'
    have hch2 := hChildren h20'
    exact restrict_checkValueLamDiff_arm hLoc hσ h10' h20' hch1.1 hch1.2 hch2.1 hch2.2 h3 ih1 ih2 ih3 ih4 ih5 ih6 h10 h11 ih7

end

private theorem stringTypeSchema_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : TermArenasExtend t₀.scope t₁.scope)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    {e : U32} (he : e.val < termLen t₀.scope)
    (h : (staticWorld t₁ ev ctx kn).StringTypeSchema e) :
    (staticWorld t₀ ev ctx kn).StringTypeSchema e := by
  let W₀ := staticWorld t₀ ev ctx kn
  let W₁ := staticWorld t₁ ev ctx kn
  let N := termLen t₀.scope
  let L := arenaLen t₀.u.levels
  have hDeclTyLt : ∀ n d, W₀.decl n = some d → d.ty.val < N := fun n d hd => by
    obtain ⟨r, hr, rfl⟩ := decl_to_rows hE0 hd
    obtain ⟨raw, hraw, _⟩ := hE0.tyClosed n r hr
    exact rawTermDenotes_lt hok0.terms.store hraw
  obtain ⟨⟨s, hs⟩, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    hk1, hd1, hs1, hk2, hd2, hs2, hk3, hd3, hs3, hk4, hd4, hs4, hk5, hd5, hs5,
    hk6, hd6, hs6, hk7, hd7, hs7, hk8, hd8, hs8, hk9, hd9, hs9, hk10, hd10, hs10,
    hTyStr, hTyOL, hTyCh, hTyON, hTyList, hTyNil, hTyCons⟩ := h
  have hSchemaTypeOne : ∀ {d : DeclInfo}, d.ty.val < N → W₁.SchemaTypeOne d → W₀.SchemaTypeOne d := by
    intro d hty ⟨hp, l, hnd, hlv⟩
    have hnd0 := node_down hok0.terms hxN hty hnd
    have hlvLt : l.val < L := hok0.terms.levelsIn _ _ hnd0
    exact ⟨hp, l, hnd0, by rw [← staticWorld_level_eq_of_lt hlw0 hxL hlvLt]; exact hlv⟩
  have hSchemaDomain : ∀ {a u : U32}, a.val < N → W₁.SchemaDomain a u → W₀.SchemaDomain a u := by
    intro a u ha ⟨l, hnd, hlv⟩
    have hnd0 := node_down hok0.terms hxN ha hnd
    have hlvLt : l.val < L := hok0.terms.levelsIn _ _ hnd0
    exact ⟨l, hnd0, by rw [← staticWorld_level_eq_of_lt hlw0 hxL hlvLt]; exact hlv⟩
  have hSchemaList : ∀ {nL a u : U32} {k : Nat}, a.val < N → W₁.SchemaListType nL a u k → W₀.SchemaListType nL a u k := by
    intro nL a u k ha ⟨f, arg, us, l, bi, hnd, hf, hus, hl, harg, hbi⟩
    have hnd0 := node_down hok0.terms hxN ha hnd
    have hch := children_lt_of_storeOK hok0 hnd0
    have hf0 := node_down hok0.terms hxN hch.1 hf
    have harg0 := node_down hok0.terms hxN hch.2 harg
    have hus0 := args_down hlw0 hxL (hok0.terms.levelsIn _ _ hf0) hus
    exact ⟨f, arg, us, l, bi, hnd0, hf0, hus0, hl, harg0, hbi⟩
  refine ⟨⟨s, node_down hok0.terms hxN he hs⟩,
    nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    hk1, hd1, hs1, hk2, hd2, hs2, hk3, hd3, hs3, hk4, hd4, hs4, hk5, hd5, hs5,
    hk6, hd6, hs6, hk7, hd7, hs7, hk8, hd8, hs8, hk9, hd9, hs9, hk10, hd10, hs10,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hSchemaTypeOne (hDeclTyLt _ _ hd1) hTyStr
  · obtain ⟨hp, a, b, f, ch, usL, usC, usS, hpi, happ, hf, huL, hch, huC, hb, huS⟩ := hTyOL
    have hpi0 := node_down hok0.terms hxN (hDeclTyLt _ _ hd2) hpi
    have hc1 := children_lt_of_storeOK hok0 hpi0
    have happ0 := node_down hok0.terms hxN hc1.1 happ
    have hc2 := children_lt_of_storeOK hok0 happ0
    have hf0 := node_down hok0.terms hxN hc2.1 hf
    have hch0 := node_down hok0.terms hxN hc2.2 hch
    have hb0 := node_down hok0.terms hxN hc1.2 hb
    exact ⟨hp, a, b, f, ch, usL, usC, usS, hpi0, happ0, hf0,
      args_down hlw0 hxL (hok0.terms.levelsIn _ _ hf0) huL,
      hch0, args_down hlw0 hxL (hok0.terms.levelsIn _ _ hch0) huC,
      hb0, args_down hlw0 hxL (hok0.terms.levelsIn _ _ hb0) huS⟩
  · exact hSchemaTypeOne (hDeclTyLt _ _ hd3) hTyCh
  · obtain ⟨hp, a, b, usN, usC, hpi, ha, huN, hb, huC⟩ := hTyON
    have hpi0 := node_down hok0.terms hxN (hDeclTyLt _ _ hd4) hpi
    have hc1 := children_lt_of_storeOK hok0 hpi0
    have ha0 := node_down hok0.terms hxN hc1.1 ha
    have hb0 := node_down hok0.terms hxN hc1.2 hb
    exact ⟨hp, a, b, usN, usC, hpi0, ha0, args_down hlw0 hxL (hok0.terms.levelsIn _ _ ha0) huN,
      hb0, args_down hlw0 hxL (hok0.terms.levelsIn _ _ hb0) huC⟩
  · obtain ⟨u, hp, a, b, hpi, ha, hb⟩ := hTyList
    have hpi0 := node_down hok0.terms hxN (hDeclTyLt _ _ hd5) hpi
    have hc1 := children_lt_of_storeOK hok0 hpi0
    exact ⟨u, hp, a, b, hpi0, hSchemaDomain hc1.1 ha, hSchemaDomain hc1.2 hb⟩
  · obtain ⟨u, hp, a, b, hpi, ha, hb⟩ := hTyNil
    have hpi0 := node_down hok0.terms hxN (hDeclTyLt _ _ hd6) hpi
    have hc1 := children_lt_of_storeOK hok0 hpi0
    exact ⟨u, hp, a, b, hpi0, hSchemaDomain hc1.1 ha, hSchemaList hc1.2 hb⟩
  · obtain ⟨u, hp, a1, b1, a2, b2, a3, b3, hpi1, ha1, hpi2, ha2, hpi3, ha3, hb3⟩ := hTyCons
    have hpi10 := node_down hok0.terms hxN (hDeclTyLt _ _ hd7) hpi1
    have hc1 := children_lt_of_storeOK hok0 hpi10
    have hpi20 := node_down hok0.terms hxN hc1.2 hpi2
    have hc2 := children_lt_of_storeOK hok0 hpi20
    have ha20 := node_down hok0.terms hxN hc2.1 ha2
    have hpi30 := node_down hok0.terms hxN hc2.2 hpi3
    have hc3 := children_lt_of_storeOK hok0 hpi30
    exact ⟨u, hp, a1, b1, a2, b2, a3, b3, hpi10, hSchemaDomain hc1.1 ha1, hpi20, ha20, hpi30,
      hSchemaList hc3.1 ha3, hSchemaList hc3.2 hb3⟩

/-- **Downward arena restriction for `Derives`:** if `t₁` extends `t₀` on `nodes` and `levels`
while keeping `(ev, ctx, kn)` fixed (as after `builtins.validate`), every `Derives` derivation in
`staticWorld t₁ ev ctx kn` whose input handles lie in `t₀` restricts directly to
`staticWorld t₀ ev ctx kn` with all output handles also in `t₀`. -/
theorem derives_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : TermArenasExtend t₀.scope t₁.scope)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels) :
    ∀ {Δ : Ctx} {f : Form},
      Derives (staticWorld t₁ ev ctx kn) Δ f →
      LocalsInBase (termLen t₀.scope) Δ →
      FormInBase (termLen t₀.scope) f →
      Derives (staticWorld t₀ ev ctx kn) Δ f ∧ FormOutInBase (termLen t₀.scope) f := by
  have hW0Eq : staticWorld t₀ ev ctx kn =
      { staticWorld t₁ ev ctx kn with
        node := (staticWorld t₀ ev ctx kn).node
        srcLevel := (staticWorld t₀ ev ctx kn).srcLevel
        level := (staticWorld t₀ ev ctx kn).level } := by
    unfold staticWorld; dsimp only
    congr 1; funext n; apply propext
    rw [nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL]
  have hDeclTyLt : ∀ n d, (staticWorld t₁ ev ctx kn).decl n = some d → d.ty.val < termLen t₀.scope :=
    fun n d hd => by
      obtain ⟨r, hr, rfl⟩ := decl_to_rows (t := t₀) (kn := kn) hE0 hd
      obtain ⟨raw, hraw, _⟩ := hE0.tyClosed n r hr
      exact rawTermDenotes_lt hok0.terms.store hraw
  have hDeclValLt : ∀ n d val hints, (staticWorld t₁ ev ctx kn).decl n = some d →
      d.kind = .Definition val hints → val.val < termLen t₀.scope := fun n d val hints hd hk => by
    obtain ⟨r, hr, rfl⟩ := decl_to_rows (t := t₀) (kn := kn) hE0 hd
    obtain ⟨raw, hraw, _⟩ := hE0.valueClosed n r val hints hr hk
    exact rawTermDenotes_lt hok0.terms.store hraw
  have hDeclRhsLt : ∀ n d np ni nm nmin rules k ind rule, (staticWorld t₁ ev ctx kn).decl n = some d →
      d.kind = .Recursor np ni nm nmin rules k ind → rule ∈ rules.val → rule.rhs.val < termLen t₀.scope :=
    fun n d np ni nm nmin rules k ind rule hd hk hmem => by
      obtain ⟨r, hr, rfl⟩ := decl_to_rows (t := t₀) (kn := kn) hE0 hd
      obtain ⟨raw, hraw, _⟩ := hE0.rhsClosed n r np ni nm nmin rules k ind rule hr hk hmem
      exact rawTermDenotes_lt hok0.terms.store hraw
  have hDeclResLt : ∀ n d np ni ctors rec refl nst all res idx, (staticWorld t₁ ev ctx kn).decl n = some d →
      d.kind = .Inductive np ni ctors rec refl nst all res idx → res.val < arenaLen t₀.u.levels :=
    fun n d np ni ctors rec refl nst all res idx hd hk => by
      obtain ⟨r, hr, rfl⟩ := decl_to_rows (t := t₀) (kn := kn) hE0 hd
      exact hE0.resLevel n r np ni ctors rec refl nst all res idx hr hk
  intro Δ f hDer hLoc hForm
  rw [hW0Eq]
  refine derives_restrict_core (W₁ := staticWorld t₁ ev ctx kn)
    (nd₀ := (staticWorld t₀ ev ctx kn).node)
    (sl₀ := (staticWorld t₀ ev ctx kn).srcLevel)
    (lv₀ := (staticWorld t₀ ev ctx kn).level)
    (N := termLen t₀.scope) (L := arenaLen t₀.u.levels)
    (fun he h => node_down hok0.terms hxN he h)
    (fun {e nd} h => by cases nd <;> exact children_lt_of_storeOK hok0 h)
    (fun h => hok0.terms.levelsIn _ _ h)
    (fun h => hok0.terms.levelsIn _ _ h)
    (fun hl => staticWorld_level_eq_of_lt hlw0 hxL hl)
    (fun hus h => by rw [← hW0Eq]; exact args_down hlw0 hxL hus h)
    (fun h hl => by rw [← hW0Eq]; exact levelUsesOnly_down hlw0 hxL h hl)
    hDeclTyLt hDeclValLt hDeclRhsLt hDeclResLt
    (fun e σ σ' he ⟨hs, hc⟩ => by
      rw [← hW0Eq]
      exact ⟨hs, fun i hna => hc i (fun ha => hna ((avoids_iff_of_lt hok0 hxN he).mpr ha))⟩)
    (fun P hP hp => by
      rw [← hW0Eq]
      cases P with
      | pi _ _ b => exact (avoids_iff_of_lt hok0 hxN hP.2.1).mpr hp
      | lamType _ _ b => exact (avoids_iff_of_lt hok0 hxN hP.2.1).mpr hp
      | _ => cases hp)
    (fun x y hx hy hsc => by
      rw [← hW0Eq]
      cases x <;> cases y <;> simp only [SameClosure] at hsc ⊢
      · obtain ⟨hd, hb, h1, h2, h3⟩ := hsc
        exact ⟨hd, hb, fun i hna => h1 i (fun ha => hna ((avoids_iff_of_lt hok0 hxN hx.1).mpr ha)),
          fun i hna => h2 i (fun ha => hna ((avoids_iff_of_lt hok0 hxN hx.2.1).mpr ha)), h3⟩
      · obtain ⟨hd, hb, h1, h2, h3⟩ := hsc
        exact ⟨hd, hb, fun i hna => h1 i (fun ha => hna ((avoids_iff_of_lt hok0 hxN hx.1).mpr ha)),
          fun i hna => h2 i (fun ha => hna ((avoids_iff_of_lt hok0 hxN hx.2.1).mpr ha)), h3⟩)
    (fun ol ⟨hk, d, val, hints, dom, body, hd, hdk, hsafe, hnd⟩ => by
      rw [← hW0Eq]
      exact ⟨hk, d, val, hints, dom, body, hd, hdk, hsafe,
        node_down hok0.terms hxN (hDeclValLt ol d val hints hd hdk) hnd⟩)
    (fun e he h => by rw [← hW0Eq]; exact stringTypeSchema_restrict_arenas hok0 hlw0 hE0 hxN hxL he h)
    (fun n ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk, hlv, hpos⟩ => by
      rw [← hW0Eq]
      exact ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk,
        by rw [← staticWorld_level_eq_of_lt hlw0 hxL (hDeclResLt n d np ni ctors rec refl nst all res idx hd hk)]; exact hlv, hpos⟩)
    (fun n b ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk, hlv, hiff⟩ => by
      rw [← hW0Eq]
      exact ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk,
        by rw [← staticWorld_level_eq_of_lt hlw0 hxL (hDeclResLt n d np ni ctors rec refl nst all res idx hd hk)]; exact hlv, hiff⟩)
    (fun n i h => by rw [← hW0Eq]; exact absentArg_restrict_arenas hok0 hE0 hxN h)
    hDer hLoc hForm

/-! ### 4. Store Reset Arena Restriction (`clear` / `release_values`) -/

private theorem nativeOK_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {s : nbe.Store}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : TermArenasExtend t₀.scope t₁.scope)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hNat1 : NativeOK (staticWorld t₁ ev ctx kn) ⟨s, ev⟩) :
    NativeOK (staticWorld t₀ ev ctx kn) ⟨s, ev⟩ := by
  intro n yes hm
  have h1 := hNat1 n yes hm
  have hAuthEq : (staticWorld t₁ ev ctx kn).authorized n ↔ (staticWorld t₀ ev ctx kn).authorized n := by
    unfold staticWorld; dsimp only
    exact ⟨fun ⟨a, b⟩ => ⟨a, (nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL).mp b⟩,
           fun ⟨a, b⟩ => ⟨a, (nativeAuthorizedFrame t₀ t₁ ev ctx rows n hok0 hlw0 hE0 hxN hxL).mpr b⟩⟩
  exact fun hy op hop => hAuthEq.mp (h1 hy op hop)

private theorem signaturesOK_init_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {s : nbe.Store}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : TermArenasExtend t₀.scope t₁.scope)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hSig1 : SignaturesOK (staticWorld t₁ ev ctx kn) Ghost.init ⟨s, ev⟩) :
    SignaturesOK (staticWorld t₀ ev ctx kn) Ghost.init ⟨s, ev⟩ := by
  intro n sig hm
  obtain ⟨hp, ha⟩ := hSig1 n sig hm
  refine ⟨fun i hi hb => ?_, fun i hi hb => absentArg_restrict_arenas hok0 hE0 hxN (ha i hi hb)⟩
  intro Δ hcur _
  have hLoc : LocalsInBase (termLen t₀.scope) Δ := fun lid l hl => by
    have := hcur lid; rw [hl] at this; cases this
  exact (derives_restrict_arenas hok0 hlw0 hE0 hxN hxL (hp i hi hb Δ hcur trivial) hLoc trivial).1

/-- `Store::clear` restricts `StoreInv` from an extended arena `t₁` back to the base arena `t₀`
while keeping `signatures`, `native`, and `generation`. -/
theorem store_clear_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {G : Ghost} {s s' : nbe.Store}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : TermArenasExtend t₀.scope t₁.scope)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hinv : StoreInv (staticWorld t₁ ev ctx kn) G s ev)
    (h : nbe.Store.clear s = Result.ok s') :
    StoreInv (staticWorld t₀ ev ctx kn) Ghost.init s' ev ∧ s'.context = 0#u32 ∧
      s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  obtain ⟨hinv1, hctx, hsig, hnat, hgen⟩ := store_clear_inv hinv h
  obtain ⟨hpost, _, _, _⟩ := store_clear_spec hinv.clearable h
  exact ⟨storeInv_of_post_init hpost (store_clear_pruned h) hinv1.levels
      (nativeOK_restrict_arenas hok0 hlw0 hE0 hxN hxL hinv1.native)
      (signaturesOK_init_restrict_arenas hok0 hlw0 hE0 hxN hxL hinv1.signatures),
    hctx, hsig, hnat, hgen⟩

/-- `Store::release_values` restricts `StoreInv` from an extended arena `t₁` back to the base
arena `t₀` while keeping `signatures`, `native`, and `generation`. -/
theorem store_release_values_restrict_arenas {t₀ t₁ : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {G : Ghost} {s s' : nbe.Store}
    (hok0 : StoreOK t₀.u.levels t₀.scope) (hlw0 : LevelArenaWF t₀.u.levels)
    (hE0 : EnvOK t₀ ev ctx rows)
    (hxN : TermArenasExtend t₀.scope t₁.scope)
    (hxL : ArenaExtends t₀.u.levels t₁.u.levels)
    (hinv : StoreInv (staticWorld t₁ ev ctx kn) G s ev)
    (h : nbe.Store.release_values s = Result.ok s') :
    StoreInv (staticWorld t₀ ev ctx kn) Ghost.init s' ev ∧ s'.context = 0#u32 ∧
      s'.signatures = s.signatures ∧ s'.native = s.native ∧ s'.generation = s.generation := by
  obtain ⟨hinv1, hctx, hsig, hnat, hgen⟩ := store_release_values_inv hinv h
  unfold nbe.Store.release_values core.mem.take at h
  obtain ⟨hm, _, h⟩ := bind_eq_ok h
  obtain ⟨hm1, _, h⟩ := bind_eq_ok h
  obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨hpost, _, _, _⟩ := store_default_spec hs1
  have hpost' : StorePostInit { s1 with native := hm.1, signatures := hm1.1, generation := s.generation, verdict_known := s.verdict_known } := by
    cases hpost with
    | mk hcl hemp hvals hspines hsa henvs hfv hlists hnats hsubsts hlocals hlids =>
      exact ⟨by cases hcl; constructor <;> assumption,
        by cases hemp; constructor <;> assumption,
        hvals, hspines, hsa, henvs, hfv, hlists, hnats, hsubsts, hlocals, hlids⟩
  exact ⟨storeInv_of_post_init hpost' (fun sl hsl => store_default_pruned_root hs1 sl hsl) hinv1.levels
      (nativeOK_restrict_arenas hok0 hlw0 hE0 hxN hxL hinv1.native)
      (signaturesOK_init_restrict_arenas hok0 hlw0 hE0 hxN hxL hinv1.signatures),
    hctx, hsig, hnat, hgen⟩


end Layered.Check
