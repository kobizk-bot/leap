import JS.Types.Safety.CallExpr
import JS.Types.Safety.Spread

/-!
# Call arguments

The arguments of a call evaluate in order to values of the parameter types: an expression to its
value, and a spread argument, which fills the rest parameter, to the elements its iteration gives.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

section args

variable {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}

theorem ArgsHaveTypes.append_rest {W : StoreTy} {r : Ty} {vs : List Value} (hv : ArgsHaveTypes W vs [] (some r)) :
    ∀ {xs : List Value}, (∀ x ∈ xs, ValueHasType W x r) → ArgsHaveTypes W (xs ++ vs) [] (some r)
  | [], _ => hv
  | x :: xs, h => ⟨h x (by simp), ArgsHaveTypes.append_rest hv (fun y hy => h y (by simp [hy]))⟩

/-- Argument lists of expressions and spread arguments satisfying `P` are safe with each fuel up
to `n + 1`. -/
theorem safe_elems_args {P : Expr → Prop} {n : Nat} (ih : ∀ j ≤ n, ExprSafe P j) :
    ∀ (args : List ArrayElem) {m : Nat} {ps : List Ty} {rest : Option Ty} {Φ : Flow} {Φa : Fl}
      {W : StoreTy} {s : State}, m ≤ n + 1 → (∀ el ∈ args, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e) →
      HasArgs Γ (some Φ) args ps rest Φa → Γ.Covers (ArrayElem.summaries args) → Typed W s env Γ σ Φ →
      Out W s env (ArrayElem.summaries args) [] (ArgsR env Γ σ ps rest Φa) (run (evalElems m env args) s)
  | [], m, ps, rest, Φ, Φa, W, s, hm, _, hd, _, ht => by
    cases m with
    | zero => simp only [evalElems, run_throw]; trivial
    | succ m =>
      cases hd with
      | nil hu =>
        simp only [evalElems]
        refine Out.pure ht.store ⟨[], rfl, fun p hp => ?_, fun _ h => (by cases h), ht.flow⟩
        obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
        exact ValueHasType.of_subtype (s := .undefined) rfl (by simpa using sub_subst σ _ _ (hu p' hp'))
  | el :: args, m, ps, rest, Φ, Φa, W, s, hm, hP, hd, hc, ht => by
    obtain ⟨e, hel, hPe⟩ := hP el (by simp)
    have hP' : ∀ el ∈ args, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e :=
      fun el h => hP el (List.mem_cons_of_mem _ h)
    cases m with
    | zero => simp only [evalElems, run_throw]; trivial
    | succ m =>
    rcases hel with rfl | rfl
    rotate_left
    · cases hd with
      | spread hde hu hsub hrest =>
        cases m with
        | zero => simp only [evalElems, evalExpr, run_bind, run_throw]; trivial
        | succ m =>
        rw [evalElems_spread]
        simp only [ArrayElem.summaries] at hc ⊢
        refine Out.bind_into (sm₂ := {} ++ (ArrayElem.summaries args ++ {})) ht.store ht.env
          (ih (m + 1) (by omega) hPe hde hc.left ht) (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (by simp) (by simp)
        obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
        rw [heq] at hrest
        have ht₁ := ht.next hst hf₁
        refine Out.bind ht₁.store ht₁.env (out_iterate ht₁.store ht₁.library hty hu m (m + 1) env {} [])
          (fun W₂ xs s₂ hst₂ ⟨hW, hg, hxs⟩ => ?_)
        subst hW
        have ht₂ : Typed _ s₂ env Γ σ Φ₁ := ⟨ht₁.tvars, hst₂.ok, ht₁.library.step hst₂, hg.flowOK ht₁.flow,
          ht₁.closed, hst₂.closures ht₁.closures, ht₁.wf⟩
        refine Out.bind (sm₂ := {}) ht₂.store ht₂.env
          (safe_elems_args (n := n) ih args (m := m + 1) (by omega) hP' hrest hc.right ht₂)
          (fun W₃ vals s₃ hst₃ ⟨vs, hvs, hargs, hvv, hfa⟩ => Out.pure hst₃.ok ?_)
        refine ⟨xs ++ vs, by simp [hvs], ArgsHaveTypes.append_rest hargs (fun x hx =>
          ValueHasType.mono hst₃.ext _ ((hxs x hx).1.of_subtype (sub_subst σ _ _ hsub))), fun w hw => ?_, hfa⟩
        rcases List.mem_append.mp hw with hw | hw
        · exact Value.Valid.mono hst₃.preserves.objs_size (hxs w hw).2
        · exact hvv w hw
    simp only [evalElems, ArrayElem.summaries] at hc ⊢
    cases hd with
    | expr hde hsub hrest =>
      refine Out.bind_into (sm₂ := ArrayElem.summaries args) ht.store ht.env
        (ih m (by omega) hPe hde hc.left ht) (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (fun _ h => h) (fun h => h)
      obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
      rw [heq] at hrest
      have ho := safe_elems_args (n := n) ih args (m := m) (by omega) hP' hrest hc.right (ht.next hst hf₁)
      refine (Out.bind (sm₁ := ArrayElem.summaries args) (sm₂ := {}) hst.ok (ht.next hst hf₁).env ho
        (fun W₂ vals s₂ hst₂ ⟨vs, hvs, hargs, hvv, hfa⟩ => Out.pure hst₂.ok ?_)).mono
          (by simp) (by simp) (fun _ h => h) (fun _ _ _ _ h => h)
      refine ⟨v :: vs, by simp [hvs], ⟨ValueHasType.mono hst₂.ext _ (hty.of_subtype (sub_subst σ _ _ hsub)),
        hargs⟩, fun w hw => ?_, hfa⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Value.Valid.mono hst₂.preserves.objs_size hv
      · exact hvv w hw
    | extra hde hsub hrest =>
      refine Out.bind_into (sm₂ := ArrayElem.summaries args) ht.store ht.env
        (ih m (by omega) hPe hde hc.left ht) (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (fun _ h => h) (fun h => h)
      obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
      rw [heq] at hrest
      have ho := safe_elems_args (n := n) ih args (m := m) (by omega) hP' hrest hc.right (ht.next hst hf₁)
      refine (Out.bind (sm₁ := ArrayElem.summaries args) (sm₂ := {}) hst.ok (ht.next hst hf₁).env ho
        (fun W₂ vals s₂ hst₂ ⟨vs, hvs, hargs, hvv, hfa⟩ => Out.pure hst₂.ok ?_)).mono
          (by simp) (by simp) (fun _ h => h) (fun _ _ _ _ h => h)
      refine ⟨v :: vs, by simp [hvs], ?_, fun w hw => ?_, hfa⟩
      · cases rest with
        | none => exact hargs
        | some r =>
          exact ⟨ValueHasType.mono hst₂.ext _ (hty.of_subtype (sub_subst σ _ _ (hsub r rfl))), hargs⟩
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Value.Valid.mono hst₂.preserves.objs_size hv
        · exact hvv w hw

end args

theorem argsSafe {P : Expr → Prop} {n : Nat} (ih : ∀ j ≤ n, ExprSafe P j) : ArgsSafe P n :=
  fun args => safe_elems_args ih args

end JS.Types
