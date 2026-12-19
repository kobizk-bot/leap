import Layered.Session.MapKeep
import Layered.Check.QuotientSteps
import Layered.Check.Declarations
import Layered.Check.QuotientDeclare
import Layered.Check.NestedRestoreBasics

/-!
# Validation keeps the level map unpacked

`builtins::validate` builds the expected type of a reserved name in a checker: level interning, scope writes, locals and lookups. On every verdict its terms keep the level map's base unpacked.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint Layered.Check

namespace Layered.Session

theorem checker_local_mapKeep {ck ck' : check.Checker} {ty h : U32} {val binder : Option U32}
    (hl : check.Checker.local ck ty val binder = Result.ok (h, ck')) : MapKeep ck.en.t ck'.en.t :=
  .of_scopeOnly (checker_local_scope hl)

theorem checker_bind_mapKeep {ck ck' : check.Checker} {vars : Slice U32} {body r : U32} {lambda : Bool}
    (h : check.Checker.bind ck vars body lambda = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t :=
  .of_scopeOnly (checker_bind_scopeOnly h)

theorem terms_constant_mapKeep {t t' : term.Terms} {n i : U32} {us : Slice U32}
    (h : term.Terms.constant t n us = Result.ok (i, t')) : MapKeep t t' :=
  .of_scopeOnly (constant_scope h)

theorem terms_apps_mapKeep {t t' : term.Terms} {f i : U32} {args : Slice U32}
    (h : term.Terms.apps t f args = Result.ok (i, t')) : MapKeep t t' :=
  .of_scopeOnly (apps_scope h)

theorem terms_app_mapKeep {t t' : term.Terms} {f a i : U32} (h : term.Terms.app t f a = Result.ok (i, t')) :
    MapKeep t t' :=
  .of_scopeOnly (app_scope h)

/-- A lookup by name writes at most a constant node; a refusal returns its input. -/
theorem named_const_mapKeep {ck ck' : check.Checker} {n : Str} {us : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : check.Checker.named_const ck n us = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t := by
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
      exact terms_constant_mapKeep hconst

theorem mem_take_terms {x y z : term.Terms}
    (h : core.mem.take term.Terms.Insts.CoreDefaultDefault x = Result.ok (y, z)) : y = x := by
  unfold core.mem.take at h
  obtain ⟨d, -, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

open Lean Elab Tactic Meta in
/-- Split the condition of an `if` at the head of `h : e = Result.ok v`, or of the first step of a bind there, by cases on
the condition and rewriting the branch away (no simp traversal of the branches). -/
elab "ite_split " h:ident : tactic => withMainContext do
  let ty ← instantiateMVars (← getLocalDeclFromUserName h.getId).type
  let some (_, lhs, _) := ty.eq? | throwError "ite_split: not an equation"
  let lhs := lhs.consumeMData
  let x := if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
      (lhs.getArg! (lhs.getAppNumArgs - 2)).consumeMData
    else lhs
  unless x.isAppOfArity ``ite 5 do throwError "ite_split: no if"
  let cs ← Term.exprToSyntax (x.getArg! 1)
  let hc := mkIdent (← mkFreshUserName `hc)
  evalTactic (← `(tactic| by_cases $hc:ident : $cs <;>
    first | rw [ite_eq_left $hc:ident] at $h:ident | rw [ite_eq_right $hc:ident] at $h:ident))

private theorem str_eq_false {a b : Str} (h : a ≠ b) :
    Str.Insts.CoreCmpPartialEqStr.eq a b = Result.ok false := by
  simp [Str.Insts.CoreCmpPartialEqStr.eq, h]

private theorem str_eq_true {a : Str} :
    Str.Insts.CoreCmpPartialEqStr.eq a a = Result.ok true := by
  simp [Str.Insts.CoreCmpPartialEqStr.eq]

namespace ValidateHelpers

theorem peel_str_ne {α : Type} {nm s : Str} {t f : Result α} {v : α}
    (hne : nm ≠ s)
    (h : (do let b ← Str.Insts.CoreCmpPartialEqStr.eq nm s; if b then t else f) = Result.ok v) :
    f = Result.ok v := by
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  rw [str_eq_false hne] at hb
  cases Result.ok_injective hb
  rw [ite_eq_right Bool.false_ne_true] at h
  exact h

theorem peel_str_eq {α : Type} {nm : Str} {t f : Result α} {v : α}
    (h : (do let b ← Str.Insts.CoreCmpPartialEqStr.eq nm nm; if b then t else f) = Result.ok v) :
    t = Result.ok v := by
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  rw [str_eq_true] at hb
  cases Result.ok_injective hb
  rw [ite_eq_left rfl] at h
  exact h

theorem peel_str_sum_ne {α β : Type} {nm s : Str} {t f : Result α} {k : α → Result β} {v : β}
    (hne : nm ≠ s)
    (h : (do let b ← Str.Insts.CoreCmpPartialEqStr.eq nm s; let x ← (if b then t else f); k x) = Result.ok v) :
    (do let x ← f; k x) = Result.ok v := by
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  rw [str_eq_false hne] at hb
  cases Result.ok_injective hb
  obtain ⟨x, hx, hk⟩ := bind_eq_ok h
  rw [ite_eq_right Bool.false_ne_true] at hx
  rw [hx, bind_ok]
  exact hk

theorem peel_str_sum_eq {α β : Type} {nm : Str} {t f : Result α} {k : α → Result β} {v : β}
    (h : (do let b ← Str.Insts.CoreCmpPartialEqStr.eq nm nm; let x ← (if b then t else f); k x) = Result.ok v) :
    (do let x ← t; k x) = Result.ok v := by
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  rw [str_eq_true] at hb
  cases Result.ok_injective hb
  obtain ⟨x, hx, hk⟩ := bind_eq_ok h
  rw [ite_eq_left rfl] at hx
  rw [hx, bind_ok]
  exact hk

theorem ite_of_ok {c : Prop} [Decidable c] {α : Type} {t f : Result α} {v : α}
    (h : (if c then t else f) = Result.ok v) : (c ∧ t = Result.ok v) ∨ (¬c ∧ f = Result.ok v) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact .inl ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact .inr ⟨hc, h⟩

theorem err5_eq {α₁ α₂ α₃ α₄ E T R : Type} {f₁ : Result α₁}
    {f₂ : α₁ → Result α₂} {f₃ : α₂ → Result α₃} {f₄ : α₃ → Result α₄} {f₅ : α₄ → Result E}
    {t t' : T} {r : core.result.Result R E}
    (h : (f₁ >>= fun a => f₂ a >>= fun b => f₃ b >>= fun c => f₄ c >>= fun d => f₅ d >>= fun e =>
          Result.ok (Sum.inr (α := Unit) (core.result.Result.Err e, t))) = Result.ok (Sum.inr (r, t'))) :
    t = t' := by
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Sum.inr.inj (Result.ok_injective h))).2

end ValidateHelpers

open ValidateHelpers

private theorem expected_type_head_mapKeep {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : builtins.expected_type ck nm u = Result.ok (r, ck'))
    (hrest : nm ≠ toStr "False" → nm ≠ toStr "True" → nm ≠ toStr "Nat" → nm ≠ toStr "Bool" →
      nm ≠ toStr "True.intro" → nm ≠ toStr "Nat.zero" → nm ≠ toStr "Nat.succ" → MapKeep ck.en.t ck'.en.t) :
    MapKeep ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : MapKeep ck.en.t t3 :=
    ((terms_succ_mapKeep h0).trans (terms_node_mapKeep h1')).trans
      ((terms_node_mapKeep h2').trans (terms_node_mapKeep h3'))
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
  · subst h5; have h := peel_str_eq h; obtain ⟨_, -, h⟩ := bind_eq_ok h; exact ht3.trans (named_const_mapKeep h)
  have h := peel_str_ne h5 h
  by_cases h6 : nm = toStr "Nat.zero"
  · subst h6; have h := peel_str_eq h; obtain ⟨_, -, h⟩ := bind_eq_ok h; exact ht3.trans (named_const_mapKeep h)
  have h := peel_str_ne h6 h
  by_cases h7 : nm = toStr "Nat.succ"
  · subst h7; have h := peel_str_eq h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r0, ck1⟩, hnc, h⟩ := bind_eq_ok h
    have hck1 : MapKeep ck.en.t ck1.en.t := ht3.trans (named_const_mapKeep hnc)
    cases r0 with
    | Err _ => obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck1
    | Ok val =>
      obtain ⟨⟨_, ck2⟩, hl, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, ck3⟩, hb, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact (hck1.trans (checker_local_mapKeep hl)).trans (checker_bind_mapKeep hb)
  exact hrest h1 h2 h3 h4 h5 h6 h7

private theorem expected_type_bool_eq_mapKeep {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h1 : nm ≠ toStr "False") (h2 : nm ≠ toStr "True") (h3 : nm ≠ toStr "Nat") (h4 : nm ≠ toStr "Bool")
    (h5 : nm ≠ toStr "True.intro") (h6 : nm ≠ toStr "Nat.zero") (h7 : nm ≠ toStr "Nat.succ")
    (h : builtins.expected_type ck nm u = Result.ok (r, ck'))
    (hrest : nm ≠ toStr "Bool.false" → nm ≠ toStr "Bool.true" → nm ≠ toStr "Eq" → nm ≠ toStr "Eq.refl" →
      MapKeep ck.en.t ck'.en.t) :
    MapKeep ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : MapKeep ck.en.t t3 :=
    ((terms_succ_mapKeep h0).trans (terms_node_mapKeep h1')).trans
      ((terms_node_mapKeep h2').trans (terms_node_mapKeep h3'))
  have h := peel_str_ne h7 (peel_str_ne h6 (peel_str_ne h5 (peel_str_ne h4 (peel_str_ne h3 (peel_str_ne h2 (peel_str_ne h1 h))))))
  by_cases h8 : nm = toStr "Bool.false"
  · subst h8; have h := peel_str_sum_eq h; rw [bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h; exact ht3.trans (named_const_mapKeep h)
  have h := peel_str_sum_ne h8 h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  by_cases h9 : nm = toStr "Bool.true"
  · subst h9; have hs := peel_str_eq hs; cases Result.ok_injective hs
    obtain ⟨_, -, h⟩ := bind_eq_ok h; exact ht3.trans (named_const_mapKeep h)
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
    exact (((ht3.trans (checker_local_mapKeep hl1)).trans (checker_local_mapKeep hl2)).trans
      (checker_local_mapKeep hl3)).trans (checker_bind_mapKeep hb)
  have hs := peel_str_sum_ne h10 hs
  obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
  by_cases h11 : nm = toStr "Eq.refl"
  · subst h11; have hs1 := peel_str_eq hs1; cases Result.ok_injective hs1
    obtain ⟨⟨_, ck1⟩, hl1, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨_, ck2⟩, hl2, hs⟩ := bind_eq_ok hs
    have hs := peel_str_ne h10 hs
    obtain ⟨_, -, hs⟩ := bind_eq_ok hs
    obtain ⟨⟨r0, ck3⟩, hnc, hs⟩ := bind_eq_ok hs
    have hck3 := ((ht3.trans (checker_local_mapKeep hl1)).trans (checker_local_mapKeep hl2)).trans
      (named_const_mapKeep hnc)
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
      exact (hck3.trans (terms_apps_mapKeep happs)).trans (checker_bind_mapKeep hb)
  exact hrest h8 h9 h10 h11

private theorem expected_type_nonempty_mapKeep {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h1 : nm ≠ toStr "False") (h2 : nm ≠ toStr "True") (h3 : nm ≠ toStr "Nat") (h4 : nm ≠ toStr "Bool")
    (h5 : nm ≠ toStr "True.intro") (h6 : nm ≠ toStr "Nat.zero") (h7 : nm ≠ toStr "Nat.succ")
    (h8 : nm ≠ toStr "Bool.false") (h9 : nm ≠ toStr "Bool.true") (h10 : nm ≠ toStr "Eq")
    (h11 : nm ≠ toStr "Eq.refl")
    (h : builtins.expected_type ck nm u = Result.ok (r, ck'))
    (hrest : nm ≠ toStr "Nonempty" → nm ≠ toStr "Nonempty.intro" → nm ≠ toStr "Classical.choice" →
      MapKeep ck.en.t ck'.en.t) :
    MapKeep ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : MapKeep ck.en.t t3 :=
    ((terms_succ_mapKeep h0).trans (terms_node_mapKeep h1')).trans
      ((terms_node_mapKeep h2').trans (terms_node_mapKeep h3'))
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
    exact (ht3.trans (checker_local_mapKeep hl1)).trans (checker_bind_mapKeep hb)
  have hs1 := peel_str_sum_ne h12 hs1
  obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
  by_cases h13 : nm = toStr "Nonempty.intro"
  · subst h13; have hs2 := peel_str_eq hs2; cases Result.ok_injective hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_ne h12 hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r0, ck2⟩, hnc, hs1⟩ := bind_eq_ok hs1
    have hck2 := (ht3.trans (checker_local_mapKeep hl1)).trans (named_const_mapKeep hnc)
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
      exact ((hck2.trans (terms_app_mapKeep happ)).trans (checker_local_mapKeep hl3)).trans (checker_bind_mapKeep hb)
  have hs2 := peel_str_ne h13 hs2
  by_cases h14 : nm = toStr "Classical.choice"
  · subst h14; have hs2 := peel_str_eq hs2; cases Result.ok_injective hs2
    obtain ⟨⟨_, ck1⟩, hl1, hs1⟩ := bind_eq_ok hs1
    have hs1 := peel_str_ne h12 hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨⟨r0, ck2⟩, hnc, hs1⟩ := bind_eq_ok hs1
    have hck2 := (ht3.trans (checker_local_mapKeep hl1)).trans (named_const_mapKeep hnc)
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
      exact ((hck2.trans (terms_app_mapKeep happ)).trans (checker_local_mapKeep hl3)).trans (checker_bind_mapKeep hb)
  exact hrest h12 h13 h14

private theorem expected_type_iff_mapKeep {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h1 : nm ≠ toStr "False") (h2 : nm ≠ toStr "True") (h3 : nm ≠ toStr "Nat") (h4 : nm ≠ toStr "Bool")
    (h5 : nm ≠ toStr "True.intro") (h6 : nm ≠ toStr "Nat.zero") (h7 : nm ≠ toStr "Nat.succ")
    (h8 : nm ≠ toStr "Bool.false") (h9 : nm ≠ toStr "Bool.true") (h10 : nm ≠ toStr "Eq")
    (h11 : nm ≠ toStr "Eq.refl") (h12 : nm ≠ toStr "Nonempty") (h13 : nm ≠ toStr "Nonempty.intro")
    (h14 : nm ≠ toStr "Classical.choice")
    (h : builtins.expected_type ck nm u = Result.ok (r, ck'))
    (hrest : nm ≠ toStr "Iff" → nm ≠ toStr "Iff.intro" → nm ≠ toStr "propext" → MapKeep ck.en.t ck'.en.t) :
    MapKeep ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : MapKeep ck.en.t t3 :=
    ((terms_succ_mapKeep h0).trans (terms_node_mapKeep h1')).trans
      ((terms_node_mapKeep h2').trans (terms_node_mapKeep h3'))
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
    exact ((ht3.trans (checker_local_mapKeep hl1)).trans (checker_local_mapKeep hl2)).trans (checker_bind_mapKeep hb)
  have hs2 := peel_str_sum_ne h15 hs2
  obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
  by_cases h16 : nm = toStr "Iff.intro"
  · subst h16; have hs3 := peel_str_eq hs3; cases Result.ok_injective hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_ne h15 hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, ck3⟩, hnc, hs2⟩ := bind_eq_ok hs2
    have hck3 := ((ht3.trans (checker_local_mapKeep hl1)).trans (checker_local_mapKeep hl2)).trans
      (named_const_mapKeep hnc)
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
      exact (((((((hck3.trans (terms_apps_mapKeep happs)).trans (checker_local_mapKeep hl4)).trans
        (checker_bind_mapKeep hb5)).trans (checker_local_mapKeep hl6)).trans
        (checker_bind_mapKeep hb7)).trans (checker_local_mapKeep hl8)).trans
        (checker_local_mapKeep hl9)).trans (checker_bind_mapKeep hb10)
  have hs3 := peel_str_ne h16 hs3
  by_cases h17 : nm = toStr "propext"
  · subst h17; have hs3 := peel_str_eq hs3; cases Result.ok_injective hs3
    obtain ⟨⟨_, ck1⟩, hl1, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨_, ck2⟩, hl2, hs2⟩ := bind_eq_ok hs2
    have hs2 := peel_str_ne h15 hs2
    obtain ⟨_, -, hs2⟩ := bind_eq_ok hs2
    obtain ⟨⟨r0, ck3⟩, hnc, hs2⟩ := bind_eq_ok hs2
    have hck3 := ((ht3.trans (checker_local_mapKeep hl1)).trans (checker_local_mapKeep hl2)).trans
      (named_const_mapKeep hnc)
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
      have hck5 := ((hck3.trans (terms_apps_mapKeep happs)).trans (checker_local_mapKeep hl4)).trans
        (named_const_mapKeep hnc1)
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
        exact (hck5.trans (terms_apps_mapKeep happs1)).trans (checker_bind_mapKeep hb6)
  exact hrest h15 h16 h17

private theorem expected_type_quot_mapKeep {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h1 : nm ≠ toStr "False") (h2 : nm ≠ toStr "True") (h3 : nm ≠ toStr "Nat") (h4 : nm ≠ toStr "Bool")
    (h5 : nm ≠ toStr "True.intro") (h6 : nm ≠ toStr "Nat.zero") (h7 : nm ≠ toStr "Nat.succ")
    (h8 : nm ≠ toStr "Bool.false") (h9 : nm ≠ toStr "Bool.true") (h10 : nm ≠ toStr "Eq")
    (h11 : nm ≠ toStr "Eq.refl") (h12 : nm ≠ toStr "Nonempty") (h13 : nm ≠ toStr "Nonempty.intro")
    (h14 : nm ≠ toStr "Classical.choice") (h15 : nm ≠ toStr "Iff") (h16 : nm ≠ toStr "Iff.intro")
    (h17 : nm ≠ toStr "propext")
    (h : builtins.expected_type ck nm u = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t := by
  unfold builtins.expected_type at h
  obtain ⟨⟨one, t⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨⟨prop, t1⟩, h1', h⟩ := bind_eq_ok h
  obtain ⟨⟨type_, t2⟩, h2', h⟩ := bind_eq_ok h
  obtain ⟨⟨sort_u, t3⟩, h3', h⟩ := bind_eq_ok h
  have ht3 : MapKeep ck.en.t t3 :=
    ((terms_succ_mapKeep h0).trans (terms_node_mapKeep h1')).trans
      ((terms_node_mapKeep h2').trans (terms_node_mapKeep h3'))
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
    have hck7 := (((((((ht3.trans (checker_local_mapKeep hl1)).trans (checker_local_mapKeep hl2)).trans
      (checker_local_mapKeep hl3)).trans (checker_bind_mapKeep hb4)).trans
      (checker_local_mapKeep hl5)).trans (terms_apps_mapKeep ha4)).trans
      (checker_local_mapKeep hl6)).trans (named_const_mapKeep hnc7)
    cases r0 with
    | Err _ =>
      cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hck7
    | Ok val =>
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨_, t5⟩, ha5, hs3⟩ := bind_eq_ok hs3
      obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
      obtain ⟨⟨r1, ck8⟩, hnc8, hs3⟩ := bind_eq_ok hs3
      have hck8 := (hck7.trans (terms_apps_mapKeep ha5)).trans (named_const_mapKeep hnc8)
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
        have hck9 := ((hck8.trans (terms_apps_mapKeep ha6)).trans (terms_apps_mapKeep ha7)).trans
          (named_const_mapKeep hnc9)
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
          exact (hck9.trans (terms_apps_mapKeep ha8)).trans (checker_bind_mapKeep hb10)
  · have hs3 := peel_str_ne h18 hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨_, -, hs3⟩ := bind_eq_ok hs3
    obtain ⟨p, hnc, hs3⟩ := bind_eq_ok hs3
    cases Result.ok_injective hs3; cases Result.ok_injective hs2; cases Result.ok_injective hs1; cases Result.ok_injective hs
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ht3.trans (named_const_mapKeep hnc)

/-- `builtins.expected_type` keeps the level map unpacked on every return. -/
theorem expected_type_mapKeep {ck ck' : check.Checker} {nm : Str} {u : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (h : builtins.expected_type ck nm u = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t :=
  expected_type_head_mapKeep h fun h1 h2 h3 h4 h5 h6 h7 =>
    expected_type_bool_eq_mapKeep h1 h2 h3 h4 h5 h6 h7 h fun h8 h9 h10 h11 =>
      expected_type_nonempty_mapKeep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h fun h12 h13 h14 =>
        expected_type_iff_mapKeep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h fun h15 h16 h17 =>
          expected_type_quot_mapKeep h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h

theorem into_parts_terms {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    (h : check.Checker.into_parts ck = Result.ok (t, s)) : t = ck.en.t := by
  unfold check.Checker.into_parts nbe.Engine.into_parts at h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

/-- `builtins.check_signature` keeps the level map unpacked on every return. -/
theorem check_signature_mapKeep {ck ck' : check.Checker} {nm : Str} {u ty : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.check_signature ck nm u ty = Result.ok (r, ck')) : MapKeep ck.en.t ck'.en.t := by
  unfold builtins.check_signature at h
  obtain ⟨⟨r0, ck1⟩, hexp, h⟩ := bind_eq_ok h
  have hk := expected_type_mapKeep hexp
  cases r0 with
  | Err _ => cases Result.ok_injective h; exact hk
  | Ok val =>
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact hk
    · iterate 5 obtain ⟨_, -, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact hk

/-- `builtins.validate` keeps the level map unpacked on every verdict. -/
theorem validate_mapKeep {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : MapKeep t t' := by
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
        have hmk1 : MapKeep t t1 := by
          ite_split ht1
          · obtain ⟨_, -, ht1⟩ := bind_eq_ok ht1
            obtain ⟨⟨_, _⟩, hlv, ht1⟩ := bind_eq_ok ht1
            obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective ht1)
            exact terms_level_mapKeep hlv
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
        exact hmk1.trans (h1 ▸ h2 ▸ check_signature_mapKeep hsig)

end Layered.Session
