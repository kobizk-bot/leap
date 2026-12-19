import Layered.Check.Bind
import Layered.Check.Instantiate
import Layered.Terms.StoreBuilders

/-!
# Building Terms with Checker Locals

`QS t0 t locals rs vs` tracks a term store `t` grown from `t0` by term building alone, with the
invariant `StoreOK`, handles `rs` decoding to raw terms, and bound-variable handles `vs` of the local
context. Each builder step extends it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-! ### `bind` only replaces the term storage -/

theorem bind_loop1_scope (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool)
    (b1 : Bool) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o1 : Option U32) (b4 : Bool) (fl : Option nbe.Failure) (lambda : Bool) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.slice.iter.Iter U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop1 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2 a b3 i4
        v4 threshold region fps keys closures o1 b4 fl body lambda = Result.ok out → ScopeOnly t out.1 := by
  partial_induct check.Checker.bind_loop1
  intro loop ih iter t body out h
  obtain ⟨⟨o2, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o2 with
  | none => cases Result.ok_injective h; exact ScopeOnly.refl t
  | some v5 =>
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs1
    cases Result.ok_injective hs1
    simp only [lift, bind_ok] at h
    obtain ⟨n, _, h⟩ := bind_eq_ok h
    cases n with
    | Free i6 =>
      obtain ⟨⟨body1, t3⟩, haf, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨n1, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨body2, t4⟩, hnode, h⟩ := bind_eq_ok h
      exact ((abstract_free_scope haf).trans (terms_node_scope hnode)).trans (ih _ _ _ _ h)
    | _ => simp at h

theorem bind_loop0_scope (self : check.Checker) (e : env.Environment) (c : synthetic.Context)
    (s : nbe.Store) (v : alloc.vec.Vec U32) (v1 : alloc.vec.Vec (U32 × Option U32))
    (v2 : alloc.vec.Vec (U32 × U32)) (t1 t2 : table.Table nbe.V)
    (v3 : alloc.vec.Vec (Option nbe.V)) (i : U32) (b : Bool) (k : nbe.Known) (cf : limits.Config) (o : Option Bool)
    (b1 : Bool) (mode : nbe.Native) (wanted : Option U32) (i1 i2 i3 : U32) (b2 : limits.Budget) (a : nbe.reduction.Admission) (b3 : Bool)
    (i4 : U32) (v4 : alloc.vec.Vec nbe.reduction.Evaluation)
    (threshold : Usize)
    (region : Option nbe.region.RegionFrame)
    (fps : std.collections.hash.map.HashMap U64 Unit rustc_hash.FxBuildHasher alloc.alloc.Global)
    (keys : std.collections.hash.map.HashMap U32 U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (closures : std.collections.hash.map.HashMap (Bool × U32 × nbe.EnvId × U32) nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global)
    (o1 : Option U32) (b4 : Bool)
    (fl : Option nbe.Failure) (o2 : Option inductive.Gadgets) (lambda : Bool) (first last first1 last1 lo : U32) :
    ∀ (iter : core.iter.adapters.rev.Rev (core.ops.range.Range U32)) (t : term.Terms) (body : U32)
      (out : term.Terms × U32),
      check.Checker.bind_loop0 self iter t e c s v v1 v2 t1 t2 v3 i b k cf o b1 mode wanted i1 i2 i3 b2 a b3 i4
        v4 threshold region fps keys closures o1 b4 fl o2 body lambda first last first1 last1 lo = Result.ok out → ScopeOnly t out.1 := by
  partial_induct check.Checker.bind_loop0
  intro loop ih iter t body out h
  obtain ⟨⟨o3, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o3 with
  | none => cases Result.ok_injective h; exact ScopeOnly.refl t
  | some i5 =>
    obtain ⟨s1, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨t3, ty1⟩, hty1, h⟩ := bind_eq_ok h
    have h3 : ScopeOnly t t3 := by
      split at hty1
      · obtain ⟨⟨ty2, t4⟩, har, hty1⟩ := bind_eq_ok hty1
        cases Result.ok_injective hty1
        exact abstract_range_scope har
      · cases Result.ok_injective hty1; exact ScopeOnly.refl t
    obtain ⟨n1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨body1, t4⟩, hnode, h⟩ := bind_eq_ok h
    exact (h3.trans (terms_node_scope hnode)).trans (ih _ _ _ _ h)

/-- `Checker::bind` replaces only the checker's term storage. -/
theorem checker_bind_scope {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) :
    ∃ t' : term.Terms, ck' = { ck with en := { ck.en with t := t' } } ∧ ScopeOnly ck.en.t t' := by
  unfold check.Checker.bind at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  cases sm with
  | inr p =>
    cases Result.ok_injective h
    split at hsm
    · simp at hsm
    · obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
      split at hsm
      · simp at hsm
      · cases Result.ok_injective hsm
        split at hs1
        · simp at hs1
        · obtain ⟨bc, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · simp only [lift, bind_ok] at hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨body1, t⟩, har, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨⟨t1, body2⟩, hl0, hs1⟩ := bind_eq_ok hs1
            cases Result.ok_injective hs1
            exact ⟨t1, rfl, (abstract_range_scope har).trans
              (bind_loop0_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                hl0)⟩
          · simp at hs1
  | inl _ =>
    obtain ⟨it, hit, h⟩ := bind_eq_ok h
    obtain ⟨rv, hrv, h⟩ := bind_eq_ok h
    obtain ⟨⟨t, body1⟩, hl1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact ⟨t, rfl, bind_loop1_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl1⟩

theorem checker_local_scope {ck ck' : check.Checker} {ty h : U32} {val binder : Option U32}
    (hl : check.Checker.local ck ty val binder = Result.ok (h, ck')) : ScopeOnly ck.en.t ck'.en.t := by
  unfold check.Checker.local at hl
  obtain ⟨⟨i, e⟩, hp, hl⟩ := bind_eq_ok hl
  obtain ⟨_, lv, _, rfl⟩ := push_local_spec hp
  cases binder with
  | none =>
    obtain ⟨⟨i1, t⟩, hn, hl⟩ := bind_eq_ok hl
    cases Result.ok_injective hl
    exact terms_node_scope hn
  | some b =>
    obtain ⟨_, _, hl⟩ := bind_eq_ok hl
    obtain ⟨⟨i1, t⟩, hn, hl⟩ := bind_eq_ok hl
    cases Result.ok_injective hl
    exact terms_node_scope hn

theorem constant_scope {t t' : term.Terms} {n i : U32} {us : Slice U32}
    (h : term.Terms.constant t n us = Result.ok (i, t')) : ScopeOnly t t' := by
  unfold term.Terms.constant at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact terms_node_scope h

/-! ### `check_eq` -/

/-- A term store with decoded handles `rs` and local-variable handles `vs`. -/
structure QS (t0 t : term.Terms) (locals : alloc.vec.Vec (U32 × Option U32))
    (rs : List (U32 × RawTerm)) (vs : List (U32 × (U32 × RawTerm))) : Prop where
  ok : StoreOK t.u.levels t.scope
  raws : ∀ p ∈ rs, RawTermDenotes (termCell t.scope) p.1 p.2
  vars : ∀ p ∈ vs, VarOK t.scope locals p.1 p.2
  ext : TermArenasExtend t0.scope t.scope
  scope : ScopeOnly t0 t

theorem QS.extend {t0 t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {i : U32} {r : RawTerm}
    (hq : QS t0 t locals rs vs) (hok : StoreOK t'.u.levels t'.scope) (hx : TermArenasExtend t.scope t'.scope)
    (hs : ScopeOnly t t') (hr : RawTermDenotes (termCell t'.scope) i r) : QS t0 t' locals ((i, r) :: rs) vs where
  ok := hok
  raws := fun p hp => by
    cases hp with
    | head => exact hr
    | tail _ hp => exact (hq.raws p hp).mono hx.cells
  vars := fun p hp => (hq.vars p hp).mono hx
  ext := hq.ext.trans hx
  scope := hq.scope.trans hs

theorem qs_node {t0 t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {n : expr_ast.Node} {i : U32}
    {r : RawTerm} (hq : QS t0 t locals rs vs) (hn : RawOfNode (termCell t.scope) n r)
    (h : term.Terms.node t n = Result.ok (i, t')) : QS t0 t' locals ((i, r) :: rs) vs := by
  obtain ⟨hok, hx, -, -⟩ := terms_node_store_ok hq.ok h
  obtain ⟨-, -, -, hr⟩ := node_raw hq.ok.terms.store hn h
  exact hq.extend hok hx (terms_node_scope h) hr

theorem qs_app {t0 t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {f a i : U32} {rf ra : RawTerm}
    (hq : QS t0 t locals rs vs) (hf : (f, rf) ∈ rs) (ha : (a, ra) ∈ rs)
    (h : term.Terms.app t f a = Result.ok (i, t')) : QS t0 t' locals ((i, .app rf ra) :: rs) vs := by
  obtain ⟨hok, hx, _, hr⟩ := app_store_ok hq.ok (hq.raws _ hf) (hq.raws _ ha) h
  exact hq.extend hok hx (by unfold term.Terms.app at h; exact terms_node_scope h) hr

theorem qs_apps {t0 t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {f i : U32} {args : Slice U32}
    {rf : RawTerm} {ras : List RawTerm} (hq : QS t0 t locals rs vs) (hf : (f, rf) ∈ rs)
    (hargs : List.Forall₂ (fun h r => (h, r) ∈ rs) args.val ras)
    (h : term.Terms.apps t f args = Result.ok (i, t')) : QS t0 t' locals ((i, ras.foldl .app rf) :: rs) vs := by
  obtain ⟨hok, hx, _, hr⟩ := apps_store_ok hq.ok (hq.raws _ hf)
    (hargs.imp (fun _ _ hm => hq.raws _ hm)) h
  exact hq.extend hok hx (apps_scope h) hr

theorem qs_constant {t0 t t' : term.Terms} {locals : alloc.vec.Vec (U32 × Option U32)}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} {n i : U32} {us : Slice U32}
    (hq : QS t0 t locals rs vs) (h : term.Terms.constant t n us = Result.ok (i, t')) :
    QS t0 t' locals ((i, .const n us.val) :: rs) vs := by
  obtain ⟨hok, hx, _, hr⟩ := constant_store_ok hq.ok h
  exact hq.extend hok hx (constant_scope h) hr

/-- `ck'` extends `ck`'s terms and appends to its local context, keeping everything else. -/
def Grown (ck ck' : check.Checker) : Prop :=
  ∃ (t : term.Terms) (lv : alloc.vec.Vec (U32 × Option U32)) (lb : alloc.vec.Vec (U32 × U32))
    (xs : List (U32 × Option U32)),
    ck' = { ck with en := { ck.en with t := t, locals := lv, local_binders := lb } } ∧
      lv.val = ck.en.locals.val ++ xs

theorem Grown.refl (ck : check.Checker) : Grown ck ck :=
  ⟨ck.en.t, ck.en.locals, ck.en.local_binders, [], rfl, by simp⟩

theorem Grown.trans {a b c : check.Checker} (h1 : Grown a b) (h2 : Grown b c) : Grown a c := by
  obtain ⟨t1, lv1, lb1, xs1, rfl, e1⟩ := h1
  obtain ⟨t2, lv2, lb2, xs2, rfl, e2⟩ := h2
  exact ⟨t2, lv2, lb2, xs1 ++ xs2, rfl, by rw [e2]; change lv1.val ++ xs2 = _; rw [e1]; simp⟩

theorem Grown.withT {a b : check.Checker} (h : Grown a b) (t : term.Terms) :
    Grown a { b with en := { b.en with t := t } } := by
  obtain ⟨t1, lv1, lb1, xs1, rfl, e1⟩ := h
  exact ⟨t, lv1, lb1, xs1, rfl, e1⟩

theorem qs_local {t0 : term.Terms} {ck ck' : check.Checker} {ty h : U32} {T : RawTerm}
    {rs : List (U32 × RawTerm)} {vs : List (U32 × (U32 × RawTerm))} (hq : QS t0 ck.en.t ck.en.locals rs vs)
    (hty : (ty, T) ∈ rs)
    (hl : check.Checker.local ck ty none none = Result.ok (h, ck')) :
    ∃ x : U32, x.val = ck.en.locals.val.length ∧
      ck'.en.locals.val.length = ck.en.locals.val.length + 1 ∧
      QS t0 ck'.en.t ck'.en.locals ((h, .free x) :: rs) ((h, (x, T)) :: vs) ∧ Grown ck ck' ∧
      TermArenasExtend ck.en.t.scope ck'.en.t.scope := by
  have hsc := checker_local_scope hl
  obtain ⟨x, t', lv, lb, rfl, hx, hlv, hok, hext, _, hcell⟩ := checker_local_ok hq.ok hl
  refine ⟨x, hx, by simp [hlv], ⟨hok, fun p hp => ?_, fun p hp => ?_, hq.ext.trans hext, hq.scope.trans hsc⟩,
    ⟨t', lv, lb, _, rfl, hlv⟩, hext⟩
  · cases hp with
    | head => exact .free hcell
    | tail _ hp => exact (hq.raws p hp).mono hext.cells
  · cases hp with
    | head =>
      exact ⟨ty, none, hcell, by rw [hlv, hx]; simp, (hq.raws _ hty).mono hext.cells⟩
    | tail _ hp =>
      obtain ⟨t0', val0, hfc, hget, hr⟩ := hq.vars p hp
      have hlt : p.2.1.val < ck.en.locals.val.length := by
        cases hlt' : ck.en.locals.val[p.2.1.val]? with
        | none => rw [hlt'] at hget; cases hget
        | some _ => exact (List.getElem?_eq_some_iff.mp hlt').1
      exact ⟨t0', val0, hext.cells _ _ hfc, by rw [hlv, List.getElem?_append_left hlt]; exact hget, hr.mono hext.cells⟩

theorem qs_bind {t0 : term.Terms} {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lam : Bool}
    {rb : RawTerm} {xs : List (U32 × RawTerm)} {rs : List (U32 × RawTerm)}
    {vs : List (U32 × (U32 × RawTerm))} (hq : QS t0 ck.en.t ck.en.locals rs vs)
    (hv : List.Forall₂ (fun h p => (h, p) ∈ vs) vars.val xs) (hsmall : vars.val.length < 2 ^ 32)
    (hb : (body, rb) ∈ rs) (h : check.Checker.bind ck vars body lam = Result.ok (r, ck')) :
    ck'.en.locals = ck.en.locals ∧ QS t0 ck'.en.t ck'.en.locals ((r, bindRaw lam xs rb) :: rs) vs ∧
      Grown ck ck' ∧ TermArenasExtend ck.en.t.scope ck'.en.t.scope := by
  obtain ⟨tb, hck, hsc⟩ := checker_bind_scope h
  obtain ⟨t', rfl, hok, hx, _, hr⟩ :=
    checker_bind_ok hq.ok (hv.imp (fun _ _ hm => hq.vars _ hm)) hsmall (hq.raws _ hb) h
  have htb : tb = t' := (congrArg (fun c : check.Checker => c.en.t) hck).symm
  subst htb
  exact ⟨rfl, hq.extend hok hx hsc hr, (Grown.refl ck).withT tb, hx⟩

theorem u32_eq_false {i j : U32} (h : i.val ≠ j.val) : (i = j) = False :=
  eq_false (fun he => h (congrArg UScalar.val he))

end Layered.Check
