import JS.Types.Safety.Put
import JS.Types.Safety.Assign

/-!
# Assignments to properties and elements

`o.name = v`, `a[i] = v` within a bounds fact and `o[n] = v` at a literal tuple position: the
target's object and key are evaluated, then the value, then the write, which only changes a
storage object and keeps every flow fact. The object is the one evaluated before the value; the
value's evaluation may grow an array but never shrinks it, so the index stays below the length.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

section assign

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {st : State} {env : EnvLoc}

/-- The outcome of the write that ends an assignment to a property: the expression's value, with
the flow facts before the write. -/
theorem put_then {s₂ : State} {W₂ : StoreTy} {r : Ref} {val res : Value} {sv rt : Ty} {Φv : Fl}
    {pl : Place} (hpl : ∀ Ψ, Place.after Ψ sv pl = Ψ)
    (hput : ∃ s', run (putRef (j + 1) env r val) s₂ = (.ok (), s') ∧
      (∀ sm inits, Step W₂ s₂ W₂ s' env sm inits) ∧
      (∀ Γ σ' Φ, FlowOK W₂ s₂ env Γ σ' Φ → FlowOK W₂ s' env Γ σ' Φ))
    (hrv : res.Valid s₂) (hrt : ValueHasType W₂ res (rt.subst σ))
    (hf : EnvMatches W₂ s₂ env Γ σ Φv) :
    Out W₂ s₂ env {} [] (ExprR env Γ σ rt (Fl.placeAfter Φv sv pl) (Fl.placeAfter Φv sv pl))
      (run (putRef (j + 1) env r val >>= fun _ => pure res) s₂) := by
  obtain ⟨s₃, hrun, hstep, hflow⟩ := hput
  rw [run_bind, hrun]
  obtain ⟨Φ₂, heq, hf₂⟩ := hf.some_of
  refine ⟨W₂, hstep {} [], Value.Valid.of_step (hstep {} []) hrv, hrt, ?_⟩
  rw [heq]
  simp only [Fl.placeAfter, hpl, ite_self]
  exact hflow Γ σ Φ₂ hf₂

theorem safe_assign_prop {j : Nat} {P : Expr → Prop} (ihj : ExprSafe P j) (ihj1 : ExprSafe P (j + 1))
    {o v : Expr} {name : String} (hPo : P o) (hPv : P v) {s w sv : Ty} {t f vt vf : Fl}
    (hdo : HasType Γ (some Φ) o s t f) (hw : s.writeField name = some w)
    (hdv : HasType Γ (Fl.val t f) v sv vt vf) (hsub : sub sv w = true)
    (hc : Γ.Covers (Expr.assign none (.member o name) v).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.assign none (.member o name) v).summary []
      (ExprR env Γ σ sv (Fl.placeAfter (Fl.val vt vf) sv .prop) (Fl.placeAfter (Fl.val vt vf) sv .prop))
      (run (evalExpr (j + 2) env (.assign none (.member o name) v)) st) := by
  simp only [evalExpr, Expr.isPattern, Bool.false_eq_true, ↓reduceIte, evalRef, bind_assoc, pure_bind]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  refine Out.bind_into (sm₂ := v.summary) ht.store ht.env (ihj hPo hdo hc.left ht)
    (fun W₁ b s₁ hst ⟨_, hbt, hbf⟩ => ?_) (fun _ h => h) (fun h => h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hbf.val hst.ok).some_of
  rw [heq] at hdv
  have ht₁ := ht.next hst hf₁
  refine Out.bind_into (sm₂ := {}) ht₁.store ht₁.env (ihj1 hPv hdv hc.right ht₁)
    (fun W₂ val s₂ hst₂ ⟨hvv, hvt, hvf⟩ => ?_) (by simp) (by simp)
  have hb₂ := ValueHasType.mono hst₂.ext _ hbt
  cases s with
  | object fs =>
    exact put_then (fun _ => rfl)
      (put_field hst₂.ok (ht₁.library.step hst₂) hb₂ hw (hvt.of_subtype (sub_subst σ _ _ hsub)) hvv)
      hvv hvt (hvf.val hst₂.ok)
  | _ => simp [Ty.writeField, Ty.field?] at hw

theorem safe_assign_elem {j : Nat} {P : Expr → Prop} (ihj1 : ExprSafe P (j + 1)) {a : String}
    {k v : Expr} {I : Idx} {τ sv : Ty} {vt vf : Fl} (hPv : P v) (hI : idxOf? k = some I)
    (hτ : Φ.typeOf Γ a = some (.array τ false)) (hb : Φ.hasBound I a = true)
    (hdv : HasType Γ (some Φ) v sv vt vf) (hsub : sub sv τ = true)
    (hc : Γ.Covers (Expr.assign none (.index (.ident a) k) v).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.assign none (.index (.ident a) k) v).summary []
      (ExprR env Γ σ sv (Fl.placeAfter (Fl.val vt vf) sv (.elem a I))
        (Fl.placeAfter (Fl.val vt vf) sv (.elem a I)))
      (run (evalExpr (j + 2) env (.assign none (.index (.ident a) k) v)) st) := by
  simp only [evalExpr, Expr.isPattern, Bool.false_eq_true, ↓reduceIte, evalRef, bind_assoc, pure_bind]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  cases j with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ j =>
    obtain ⟨la, ba, loc, len, w, n, hba, hv, hk, hidx, hlt⟩ := ht.flow.hasBound hb
    obtain ⟨vt', hvt'⟩ := ht.flow.typeOf_lookup hτ
    have hf : EnvMatches W st env Γ σ (some Φ) := ht.flow
    have hty := hf.current_value hvt' hτ hba hv
    have hkey : ∃ x, run (evalExpr (j + 1) env k) st = (.ok (.number x), st) ∧ x.toRat? = some (n : Rat) := by
      cases k with
      | ident y =>
        simp only [idxOf?, Option.some.injEq] at hI
        subst hI
        obtain ⟨ly, by', x, hby, hvy, hx⟩ := hidx
        exact ⟨x, by rw [evalExpr_ident]; exact run_getBinding_some ht.store hby hvy, hx⟩
      | num m =>
        obtain ⟨n', rfl, hm⟩ := idxOf?_num hI
        simp only [IdxValue] at hidx
        subst hidx
        exact ⟨m, by simp [evalExpr, run_pure], hm⟩
      | _ => simp [idxOf?] at hI
    obtain ⟨x, hrk, hx⟩ := hkey
    rw [run_bind, evalExpr_ident, run_getBinding_some ht.store hba hv]
    dsimp only
    rw [run_bind, hrk]
    dsimp only
    refine Out.bind_into (sm₂ := {}) ht.store ht.env (ihj1 hPv hdv hc.right ht)
      (fun W₂ val s₂ hst₂ ⟨hvv, hvt, hvf⟩ => ?_) (by simp; exact fun _ h => .inr h)
      (by simp; exact fun h => by simp [h])
    obtain ⟨len₂, w₂, hk₂, hle⟩ := hst₂.preserves.lengths loc len w hk
    exact put_then (fun _ => rfl)
      (put_element hst₂.ok (ht.library.step hst₂) (ValueHasType.mono hst₂.ext _ hty) hk₂ hx (by omega)
        (hvt.of_subtype (sub_subst σ _ _ hsub)) hvv)
      hvv hvt (hvf.val hst₂.ok)

theorem safe_assign_tuple {j : Nat} {P : Expr → Prop} (ihj : ExprSafe P j) (ihj1 : ExprSafe P (j + 1))
    {o v : Expr} {n : Number} {l : Lit} {i : Nat} {ts : List Ty} {τ sv : Ty} {t f vt vf : Fl}
    (hPo : P o) (hPv : P v) (hdo : HasType Γ (some Φ) o (.tuple ts false) t f)
    (hl : Lit.ofNumber? n = some l) (hi : l.toNat? = some i) (hts : ts[i]? = some τ)
    (hdv : HasType Γ (Fl.val t f) v sv vt vf) (hsub : sub sv τ = true)
    (hc : Γ.Covers (Expr.assign none (.index o (.num n)) v).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.assign none (.index o (.num n)) v).summary []
      (ExprR env Γ σ sv (Fl.placeAfter (Fl.val vt vf) sv .prop) (Fl.placeAfter (Fl.val vt vf) sv .prop))
      (run (evalExpr (j + 2) env (.assign none (.index o (.num n)) v)) st) := by
  simp only [evalExpr, Expr.isPattern, Bool.false_eq_true, ↓reduceIte, evalRef, bind_assoc, pure_bind]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  obtain ⟨i', hii, hx⟩ := idxOf?_num (m := n) (I := .lit i) (by simp [idxOf?, hl, hi])
  cases hii
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hts
  refine Out.bind_into (sm₂ := v.summary) ht.store ht.env (ihj hPo hdo hc.left.left ht)
    (fun W₁ b s₁ hst ⟨_, hbt, hbf⟩ => ?_) (by simp) (by simp)
  cases j with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ j =>
    rw [run_bind, show run (evalExpr (j + 1) env (.num n)) s₁ = (.ok (.number n), s₁) by
      simp [evalExpr, run_pure]]
    dsimp only
    obtain ⟨Φ₁, heq, hf₁⟩ := (hbf.val hst.ok).some_of
    rw [heq] at hdv
    have ht₁ := ht.next hst hf₁
    refine Out.bind_into (sm₂ := {}) ht₁.store ht₁.env (ihj1 hPv hdv hc.right ht₁)
      (fun W₂ val s₂ hst₂ ⟨hvv, hvt, hvf⟩ => ?_) (by simp) (by simp)
    exact put_then (fun _ => rfl)
      (put_tuple hst₂.ok (ht₁.library.step hst₂) (ValueHasType.mono hst₂.ext _ hbt) hx hlt
        (hvt.of_subtype (sub_subst σ _ _ hsub)) hvv)
      hvv hvt (hvf.val hst₂.ok)

end assign

end JS.Types
