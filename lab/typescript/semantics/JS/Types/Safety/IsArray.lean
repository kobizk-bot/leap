import JS.Types.Safety.Method
import JS.Types.Safety.Tests

/-!
# `Array.isArray`

`Array.isArray(x)`, called on the intrinsic `Array`, tests whether the value of `x` is an array
object, without effects; each branch narrows the current type of `x` to the members whose values
may pass or fail the test (`Ty.narrowArray`).
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

section narrow

variable {W : StoreTy} {s : State}

/-- An object whose storage type is not an array's or a tuple's is not an array. -/
theorem arrayTest_obj {l : Loc} {d : ObjTy} (hs : StoreOK W s) (hd : W.objs l = some d)
    (ha : ∀ e, d ≠ .array e) (ht : ∀ ts, d ≠ .tuple ts) : arrayTest s (.object l) = false := by
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  simp only [arrayTest, ho]
  cases d with
  | record _ => rw [hok.1]
  | array e => exact absurd rfl (ha e)
  | tuple ts => exact absurd rfl (ht ts)
  | function F =>
    have := hok.2
    split at this
    · rename_i hc; rw [hc]
    · exact this.elim
  | builtin _ F => rw [hok.2]
  | intrinsic _ => rw [hok.1]

/-- A value of a member type passes `Array.isArray` as the type's array kind says. -/
theorem ValueHasType.arrayTest_kind {σ : List (String × Ty)} {v : Value} {m : Ty} {b : Bool}
    (hs : StoreOK W s) (hv : ValueHasType W v (m.subst σ)) (hm : ∀ ms, m ≠ .union ms)
    (hk : m.arrayKind = some b) : arrayTest s v = b := by
  have notArr : ∀ {t : Ty} (_ : ∀ d : ObjTy, (∃ e, d = .array e) ∨ (∃ ts, d = .tuple ts) → sub d.view t = false),
      ValueHasType W v t → (∃ e ro, t = .array e ro) ∨ (∃ ts ro, t = .tuple ts ro) ∨ (∃ fs, t = .object fs) ∨
        (∃ a r ps rest res, t = .fn a r ps rest res) ∨ (∃ n c, t = .intrinsic n c) → arrayTest s v = false := by
    intro t hno hvt hshape
    have : ∃ l d, v = .object l ∧ W.objs l = some d ∧ sub d.view t = true := by
      rcases hshape with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hvt
    obtain ⟨l, d, rfl, hd, hview⟩ := this
    exact arrayTest_obj hs hd (fun e he => by rw [hno d (.inl ⟨e, he⟩)] at hview; cases hview)
      (fun ts he => by rw [hno d (.inr ⟨ts, he⟩)] at hview; cases hview)
  cases m with
  | union ms => exact absurd rfl (hm ms)
  | unknown | var => cases hk
  | array e ro =>
    cases hk
    obtain ⟨l, o, t', len, w, rfl, ho, hkd, _⟩ := hv.array_obj hs (.inl ⟨e, ro, rfl⟩)
    simp [arrayTest, ho, hkd]
  | tuple ts ro =>
    cases hk
    obtain ⟨l, o, t', len, w, rfl, ho, hkd, _⟩ := hv.array_obj hs (.inr ⟨ts, ro, rfl⟩)
    simp [arrayTest, ho, hkd]
  | never => rw [Ty.subst_never] at hv; exact hv.elim
  | undefined | null => cases hk; simp only [Ty.subst, ValueHasType] at hv; subst hv; rfl
  | boolean => cases hk; rw [Ty.subst_boolean] at hv; obtain ⟨b, rfl⟩ := hv; rfl
  | number => cases hk; rw [Ty.subst_number] at hv; obtain ⟨n, rfl⟩ := hv; rfl
  | nat => cases hk; rw [Ty.subst_nat] at hv; obtain ⟨n, rfl, _⟩ := hv; rfl
  | string => cases hk; rw [Ty.subst_string] at hv; obtain ⟨str, rfl⟩ := hv; rfl
  | lit l =>
    cases hk
    rw [Ty.subst_lit] at hv
    cases l with
    | bool b => simp only [ValueHasType] at hv; subst hv; rfl
    | num n => obtain ⟨_, rfl, _⟩ := hv; rfl
    | str str => simp only [ValueHasType] at hv; subst hv; rfl
  | object fs =>
    cases hk
    rw [Ty.subst_object] at hv
    exact notArr (fun d hd => by rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ObjTy.view, sub]) hv
      (.inr (.inr (.inl ⟨_, rfl⟩)))
  | fn a r ps rest res =>
    cases hk
    rw [Ty.subst_fn] at hv
    exact notArr (fun d hd => by rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ObjTy.view, sub]) hv
      (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
  | intrinsic n c =>
    cases hk
    rw [Ty.subst_intrinsic] at hv
    exact notArr (fun d hd => by rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ObjTy.view, sub]) hv
      (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))

/-- Each branch of `Array.isArray` keeps the members whose values may give its result. -/
theorem ValueHasType.narrowArray_subst {σ : List (String × Ty)} {v : Value} {t : Ty}
    (hs : StoreOK W s) (hv : ValueHasType W v (t.subst σ)) :
    ValueHasType W v ((t.narrowArray (arrayTest s v)).subst σ) := by
  obtain ⟨m, hm, hvm⟩ := (ValueHasType.subst_members_iff W v σ t).mp hv
  unfold Ty.narrowArray
  rw [ValueHasType.subst_ofMembers_iff]
  refine ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, hvm⟩
  cases hk : m.arrayKind with
  | none => rfl
  | some b => simp [hvm.arrayTest_kind hs (Ty.member_not_union t hm) hk]

end narrow

section safe

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State} {env : EnvLoc}

theorem intrinsicMembers_isArray :
    (intrinsicMembers "Array").lookup "isArray" = some (some "Array.isArray", predicateFn) := rfl

/-- `Array.isArray(x)` on the intrinsic `Array` reads `x` and changes nothing; each branch narrows
`x`. -/
theorem safe_isArray {k : Nat} {a x : String} {va vt : VarTy} {c : Option Ty} {τ : Ty}
    (ha : Γ.lookup a = some va) (hta : Φ.typeOf Γ a = some (.intrinsic "Array" c))
    (hx : Γ.lookup x = some vt) (hτ : Φ.typeOf Γ x = some τ) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.call (.member (.ident a) "isArray") [.expr (.ident x)]).summary []
      (ExprR env Γ σ .boolean (Φ.refine x (τ.narrowArray true)) (Φ.refine x (τ.narrowArray false)))
      (run (evalExpr (k + 1) env (.call (.member (.ident a) "isArray") [.expr (.ident x)])) s) := by
  cases k with
  | zero => simp only [evalExpr, evalRef, run_bind, run_throw]; trivial
  | succ j =>
  rw [run_evalExpr_call_member]
  cases j with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ j =>
  obtain ⟨la, ba, bsa, hba, hbsa, _⟩ := ht.flow.vars a va ha
  rw [evalExpr_ident]
  cases hav : bindingValue s la a ba with
  | none => exact Out.tdz ht hba hbsa hav
  | some av =>
  rw [run_bind, run_getBinding_some ht.store hba hav]
  dsimp only
  have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
  have havt := hf.current_value ha hta hba hav
  rw [Ty.subst_intrinsic] at havt
  obtain ⟨l, o, fv, rfl, ho, hrun, _, hfv, _, hfb⟩ :=
    havt.intrinsic_member (call := callFunction (j + 1)) ht.store intrinsicMembers_isArray
  obtain ⟨f, rfl, hWf⟩ := hfb _ rfl
  obtain ⟨fo, hfo, hfok⟩ := ht.store.objs f _ hWf
  rw [run_bind, hrun]
  dsimp only
  obtain ⟨lx, bx, bsx, hbx, hbsx, _⟩ := ht.flow.vars x vt hx
  simp only [evalArgs, evalElems, bind_assoc, pure_bind]
  cases j with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ j =>
  rw [evalExpr_ident]
  cases hxv : bindingValue s lx x bx with
  | none => exact Out.tdz ht hbx hbsx hxv
  | some xv =>
  rw [run_bind, run_getBinding_some ht.store hbx hxv]
  dsimp only
  simp only [evalElems, run_bind, run_pure, List.singleton_append, List.map_cons, List.map_nil,
    Option.getD_some]
  have hk := hfok.2
  have hcall : run (isCallable (.object f)) s = (.ok true, s) := by
    simp [isCallable, run_bind, run_getObj hfo, hk]
  rw [hcall]
  simp only [↓reduceIte]
  rw [run_callFunction_builtin hfo hk findBuiltin_isArray]
  have hxvv := hbx.valid ht.store hxv
  rw [run_isArray (by simpa using hxvv)]
  simp only [arg, List.getD_cons_zero]
  refine ⟨W, Step.refl ht.store env _ [], trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
  have hn := (hf.current_value hx hτ hbx hxv).narrowArray_subst ht.store
  have hm := hf.refine_value (by simp [hx]) hbx hxv hn.members_nonempty_of_subst hn
  cases hb : arrayTest s xv <;> rw [hb] at hm <;> exact hm

end safe

end JS.Types
