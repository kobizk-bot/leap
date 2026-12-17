import JS.Types.Safety.PlaceAssign
import JS.Types.Safety.Index
import JS.Types.Safety.Props

/-!
# Compound assignments and updates of properties and elements

`o.name op= v`, `a[i] op= v` within a bounds fact and `o[n] op= v` at a literal tuple position:
the target's object and key are evaluated, the place is read, then the value is evaluated, the
operator applied, and the result written as by a simple assignment. Updates `o.name++`, `a[i]--`
and `o[n]++` read the place, and write the Number one above or below. The read leaves the state as
it is; the key the read converts to is the one the write uses.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- GetValue of a property reference reads as `getMember`, and keeps the converted key. -/
theorem run_getRef_prop {j : Nat} {env : EnvLoc} {b key v : Value} {k : PropertyKey} {s : State}
    (hk : run (toPropertyKey (callFunction j) key) s = (.ok k, s))
    (hv : run (getMember (callFunction j) b key) s = (.ok v, s)) :
    run (getRef (j + 1) env (.prop b key b)) s = (.ok (.prop b k.toValue b, v), s) := by
  have hv' : run (getPropOf (callFunction j) b k b) s = (.ok v, s) := by
    cases b <;> simp_all [getMember, getV, run_bind, run_throwError]
  cases b <;> simp_all [getRef, getMember, run_bind, run_throwError, Logic.run_map]

/-- A write through the string key of a Number is the write through the Number. -/
theorem putRef_toJSString {j : Nat} {env : EnvLoc} {b v : Value} {x : Number} :
    putRef (j + 1) env (.prop b (.string x.toJSString) b) v = putRef (j + 1) env (.prop b (.number x) b) v := by
  have hk : toPropertyKey (callFunction j) (.string x.toJSString) = toPropertyKey (callFunction j) (.number x) :=
    rfl
  simp only [putRef, hk]

section assignOp

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {st : State} {env : EnvLoc}

theorem safe_assignOp_prop {j : Nat} {P : Expr → Prop} (ihj : ExprSafe P j) (ihj1 : ExprSafe P (j + 1))
    {op : BinaryOp} {o v : Expr} {name : String} (hPo : P o) (hPv : P v) {s w r sv τ : Ty}
    {t f vt vf : Fl} (hdo : HasType Γ (some Φ) o s t f) (hw : s.writeField name = some w)
    (hr : s.readField name = some r) (hdv : HasType Γ (Fl.val t f) v sv vt vf)
    (hop : binopTy op r sv = some τ) (hsub : sub τ w = true)
    (hc : Γ.Covers (Expr.assign (some op) (.member o name) v).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.assign (some op) (.member o name) v).summary []
      (ExprR env Γ σ τ (Fl.placeAfter (Fl.val vt vf) τ .prop) (Fl.placeAfter (Fl.val vt vf) τ .prop))
      (run (evalExpr (j + 2) env (.assign (some op) (.member o name) v)) st) := by
  simp only [evalExpr, evalRef, bind_assoc, pure_bind]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  refine Out.bind_into (sm₂ := v.summary) ht.store ht.env (ihj hPo hdo hc.left ht)
    (fun W₁ b s₁ hst ⟨_, hbt, hbf⟩ => ?_) (fun _ h => h) (fun h => h)
  obtain ⟨old, hread, _, hot⟩ := readField_read (call := callFunction j) hst.ok hbt hr
  rw [run_bind, run_getRef_prop run_toPropertyKey_string hread]
  dsimp only
  obtain ⟨Φ₁, heq, hf₁⟩ := (hbf.val hst.ok).some_of
  rw [heq] at hdv
  have ht₁ := ht.next hst hf₁
  refine Out.bind_into (sm₂ := {}) ht₁.store ht₁.env (ihj1 hPv hdv hc.right ht₁)
    (fun W₂ val s₂ hst₂ ⟨_, hvt, hvf⟩ => ?_) (by simp) (by simp)
  obtain ⟨res, hrun, hres, hresv⟩ := run_binaryOp (call := callFunction (j + 1)) (st := s₂) hop
    (ValueHasType.mono hst₂.ext _ hot) hvt
  rw [run_bind, hrun]
  dsimp only
  have hb₂ := ValueHasType.mono hst₂.ext _ hbt
  cases s with
  | object fs =>
    exact put_then (fun _ => rfl)
      (put_field hst₂.ok (ht₁.library.step hst₂) hb₂ hw (hres.of_subtype (sub_subst σ _ _ hsub)) hresv)
      hresv hres (hvf.val hst₂.ok)
  | _ => simp [Ty.writeField, Ty.field?] at hw

theorem safe_assignOp_elem {j : Nat} {P : Expr → Prop} (ihj1 : ExprSafe P (j + 1)) {op : BinaryOp}
    {a : String} {k v : Expr} {I : Idx} {τ sv ρ : Ty} {vt vf : Fl} (hPv : P v) (hI : idxOf? k = some I)
    (hτ : Φ.typeOf Γ a = some (.array τ false)) (hb : Φ.hasBound I a = true)
    (hdv : HasType Γ (some Φ) v sv vt vf) (hop : binopTy op τ sv = some ρ) (hsub : sub ρ τ = true)
    (hc : Γ.Covers (Expr.assign (some op) (.index (.ident a) k) v).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.assign (some op) (.index (.ident a) k) v).summary []
      (ExprR env Γ σ ρ (Fl.placeAfter (Fl.val vt vf) ρ (.elem a I))
        (Fl.placeAfter (Fl.val vt vf) ρ (.elem a I)))
      (run (evalExpr (j + 2) env (.assign (some op) (.index (.ident a) k) v)) st) := by
  simp only [evalExpr, evalRef, bind_assoc, pure_bind]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  cases j with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ j =>
    obtain ⟨la, ba, loc, len, w, n, hba, hv, hk, hidx, hlt⟩ := ht.flow.hasBound hb
    obtain ⟨vt', hvt'⟩ := ht.flow.typeOf_lookup hτ
    have hf : EnvMatches W st env Γ σ (some Φ) := ht.flow
    have hty := hf.current_value hvt' hτ hba hv
    obtain ⟨l, hl, hview⟩ := hty.arrayView ht.store
    cases Value.object.inj hl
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
    obtain ⟨old, hread, _, hot⟩ := hview.read (call := callFunction (j + 1)) ht.store hk hx hlt
    rw [run_bind, evalExpr_ident, run_getBinding_some ht.store hba hv]
    dsimp only
    rw [run_bind, hrk]
    dsimp only
    rw [run_bind, run_getRef_prop (Logic.run_toPropertyKey (v := .number x) rfl) hread]
    dsimp only
    refine Out.bind_into (sm₂ := {}) ht.store ht.env (ihj1 hPv hdv hc.right ht)
      (fun W₂ val s₂ hst₂ ⟨_, hvt, hvf⟩ => ?_) (by simp; exact fun _ h => .inr h)
      (by simp; exact fun h => by simp [h])
    obtain ⟨res, hrun, hres, hresv⟩ := run_binaryOp (call := callFunction (j + 2)) (st := s₂) hop
      (ValueHasType.mono hst₂.ext _ hot) hvt
    rw [run_bind, hrun]
    dsimp only
    obtain ⟨len₂, w₂, hk₂, hle⟩ := hst₂.preserves.lengths loc len w hk
    rw [PropertyKey.toValue, putRef_toJSString]
    exact put_then (fun _ => rfl)
      (put_element hst₂.ok (ht.library.step hst₂) (ValueHasType.mono hst₂.ext _ hty) hk₂ hx (by omega)
        (hres.of_subtype (sub_subst σ _ _ hsub)) hresv)
      hresv hres (hvf.val hst₂.ok)

theorem safe_assignOp_tuple {j : Nat} {P : Expr → Prop} (ihj : ExprSafe P j) (ihj1 : ExprSafe P (j + 1))
    {op : BinaryOp} {o v : Expr} {n : Number} {l : Lit} {i : Nat} {ts : List Ty} {τ sv ρ : Ty}
    {t f vt vf : Fl} (hPo : P o) (hPv : P v) (hdo : HasType Γ (some Φ) o (.tuple ts false) t f)
    (hl : Lit.ofNumber? n = some l) (hi : l.toNat? = some i) (hts : ts[i]? = some τ)
    (hdv : HasType Γ (Fl.val t f) v sv vt vf) (hop : binopTy op τ sv = some ρ) (hsub : sub ρ τ = true)
    (hc : Γ.Covers (Expr.assign (some op) (.index o (.num n)) v).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.assign (some op) (.index o (.num n)) v).summary []
      (ExprR env Γ σ ρ (Fl.placeAfter (Fl.val vt vf) ρ .prop) (Fl.placeAfter (Fl.val vt vf) ρ .prop))
      (run (evalExpr (j + 2) env (.assign (some op) (.index o (.num n)) v)) st) := by
  simp only [evalExpr, evalRef, bind_assoc, pure_bind]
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
    obtain ⟨old, hread, _, hot⟩ := tuple_read (call := callFunction (j + 1)) hst.ok hbt hx hlt
    rw [run_bind, run_getRef_prop (Logic.run_toPropertyKey (v := .number n) rfl) hread]
    dsimp only
    obtain ⟨Φ₁, heq, hf₁⟩ := (hbf.val hst.ok).some_of
    rw [heq] at hdv
    have ht₁ := ht.next hst hf₁
    refine Out.bind_into (sm₂ := {}) ht₁.store ht₁.env (ihj1 hPv hdv hc.right ht₁)
      (fun W₂ val s₂ hst₂ ⟨_, hvt, hvf⟩ => ?_) (by simp) (by simp)
    obtain ⟨res, hrun, hres, hresv⟩ := run_binaryOp (call := callFunction (j + 2)) (st := s₂) hop
      (ValueHasType.mono hst₂.ext _ hot) hvt
    rw [run_bind, hrun]
    dsimp only
    rw [PropertyKey.toValue, putRef_toJSString]
    exact put_then (fun _ => rfl)
      (put_tuple hst₂.ok (ht₁.library.step hst₂) (ValueHasType.mono hst₂.ext _ hbt) hx hlt
        (hres.of_subtype (sub_subst σ _ _ hsub)) hresv)
      hresv hres (hvf.val hst₂.ok)

end assignOp

section update

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {st : State} {env : EnvLoc}

theorem toNumber_number {call : CallFn} {m : Number} {s : State} :
    run (toNumber call (.number m)) s = (.ok m, s) := rfl

/-- The value an update returns: the written Number when prefix, the read one when postfix. -/
theorem update_result {W : StoreTy} {σ : List (String × Ty)} {m new : Number} {r n : Ty} {pre : Bool}
    (hm : ValueHasType W (.number m) (r.subst σ)) (hnew : ValueHasType W (.number new) (n.subst σ)) :
    ValueHasType W (.number (if pre then new else m)) ((if pre then n else r).subst σ) := by
  cases pre
  · exact hm
  · exact hnew

theorem safe_update_prop {j : Nat} {P : Expr → Prop} (ihj : ExprSafe P j) {o : Expr} {name : String}
    (hPo : P o) {s w r n : Ty} {t f : Fl} {incr pre : Bool} (hdo : HasType Γ (some Φ) o s t f)
    (hw : s.writeField name = some w) (hrf : s.readField name = some r) (hr : sub r .number = true)
    (hn : n = (if incr && sub r .nat then Ty.nat else .number)) (hsub : sub n w = true)
    (hc : Γ.Covers (Expr.update incr pre (.member o name)).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.update incr pre (.member o name)).summary []
      (ExprR env Γ σ (if pre then n else r) (Fl.placeAfter (Fl.val t f) n .prop)
        (Fl.placeAfter (Fl.val t f) n .prop))
      (run (evalExpr (j + 2) env (.update incr pre (.member o name))) st) := by
  simp only [evalExpr, evalRef, bind_assoc, pure_bind]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ihj hPo hdo hc ht)
    (fun W₁ b s₁ hst ⟨_, hbt, hbf⟩ => ?_) (by simp) (by simp)
  obtain ⟨old, hread, _, hot⟩ := readField_read (call := callFunction j) hst.ok hbt hrf
  rw [run_bind, run_getRef_prop run_toPropertyKey_string hread]
  dsimp only
  obtain ⟨m, rfl⟩ := hot.number_of_sub hr
  rw [run_bind, toNumber_number]
  dsimp only
  have hnew := update_number hot hn
  cases s with
  | object fs =>
    exact put_then (fun _ => rfl)
      (put_field hst.ok (ht.library.step hst) hbt hw (hnew.of_subtype (sub_subst σ _ _ hsub)) trivial)
      trivial (update_result hot hnew) (hbf.val hst.ok)
  | _ => simp [Ty.writeField, Ty.field?] at hw

theorem safe_update_elem {j : Nat} {a : String} {k : Expr} {I : Idx} {τ n : Ty} {incr pre : Bool}
    (hI : idxOf? k = some I) (hτ : Φ.typeOf Γ a = some (.array τ false)) (hb : Φ.hasBound I a = true)
    (hr : sub τ .number = true) (hn : n = (if incr && sub τ .nat then Ty.nat else .number))
    (hsub : sub n τ = true) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.update incr pre (.index (.ident a) k)).summary []
      (ExprR env Γ σ (if pre then n else τ) (Fl.placeAfter (some Φ) n (.elem a I))
        (Fl.placeAfter (some Φ) n (.elem a I)))
      (run (evalExpr (j + 2) env (.update incr pre (.index (.ident a) k))) st) := by
  simp only [evalExpr, evalRef, bind_assoc, pure_bind]
  cases j with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ j =>
    obtain ⟨la, ba, loc, len, w, n', hba, hv, hk, hidx, hlt⟩ := ht.flow.hasBound hb
    obtain ⟨vt', hvt'⟩ := ht.flow.typeOf_lookup hτ
    have hf : EnvMatches W st env Γ σ (some Φ) := ht.flow
    have hty := hf.current_value hvt' hτ hba hv
    obtain ⟨l, hl, hview⟩ := hty.arrayView ht.store
    cases Value.object.inj hl
    have hkey : ∃ x, run (evalExpr (j + 1) env k) st = (.ok (.number x), st) ∧ x.toRat? = some (n' : Rat) := by
      cases k with
      | ident y =>
        simp only [idxOf?, Option.some.injEq] at hI
        subst hI
        obtain ⟨ly, by', x, hby, hvy, hx⟩ := hidx
        exact ⟨x, by rw [evalExpr_ident]; exact run_getBinding_some ht.store hby hvy, hx⟩
      | num m =>
        obtain ⟨n'', rfl, hm⟩ := idxOf?_num hI
        simp only [IdxValue] at hidx
        subst hidx
        exact ⟨m, by simp [evalExpr, run_pure], hm⟩
      | _ => simp [idxOf?] at hI
    obtain ⟨x, hrk, hx⟩ := hkey
    obtain ⟨old, hread, _, hot⟩ := hview.read (call := callFunction (j + 1)) ht.store hk hx hlt
    rw [run_bind, evalExpr_ident, run_getBinding_some ht.store hba hv]
    dsimp only
    rw [run_bind, hrk]
    dsimp only
    rw [run_bind, run_getRef_prop (Logic.run_toPropertyKey (v := .number x) rfl) hread]
    dsimp only
    obtain ⟨m, rfl⟩ := hot.number_of_sub hr
    rw [run_bind, toNumber_number]
    dsimp only
    have hnew := update_number hot hn
    rw [PropertyKey.toValue, putRef_toJSString]
    exact (put_then (fun _ => rfl)
      (put_element ht.store ht.library hty hk hx hlt (hnew.of_subtype (sub_subst σ _ _ hsub)) trivial)
      (by trivial) (update_result hot hnew) hf).mono (by simp) (by simp) (fun _ h => h) (fun _ _ _ _ h => h)

theorem safe_update_tuple {j : Nat} {P : Expr → Prop} (ihj : ExprSafe P j) {o : Expr} {m : Number}
    {l : Lit} {i : Nat} {ts : List Ty} {τ n : Ty} {t f : Fl} {incr pre : Bool} (hPo : P o)
    (hdo : HasType Γ (some Φ) o (.tuple ts false) t f) (hl : Lit.ofNumber? m = some l)
    (hi : l.toNat? = some i) (hts : ts[i]? = some τ) (hr : sub τ .number = true)
    (hn : n = (if incr && sub τ .nat then Ty.nat else .number)) (hsub : sub n τ = true)
    (hc : Γ.Covers (Expr.update incr pre (.index o (.num m))).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.update incr pre (.index o (.num m))).summary []
      (ExprR env Γ σ (if pre then n else τ) (Fl.placeAfter (Fl.val t f) n .prop)
        (Fl.placeAfter (Fl.val t f) n .prop))
      (run (evalExpr (j + 2) env (.update incr pre (.index o (.num m)))) st) := by
  simp only [evalExpr, evalRef, bind_assoc, pure_bind]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  obtain ⟨i', hii, hx⟩ := idxOf?_num (m := m) (I := .lit i) (by simp [idxOf?, hl, hi])
  cases hii
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hts
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ihj hPo hdo hc.left ht)
    (fun W₁ b s₁ hst ⟨_, hbt, hbf⟩ => ?_) (by simp) (by simp)
  cases j with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ j =>
    rw [run_bind, show run (evalExpr (j + 1) env (.num m)) s₁ = (.ok (.number m), s₁) by
      simp [evalExpr, run_pure]]
    dsimp only
    obtain ⟨old, hread, _, hot⟩ := tuple_read (call := callFunction (j + 1)) hst.ok hbt hx hlt
    rw [run_bind, run_getRef_prop (Logic.run_toPropertyKey (v := .number m) rfl) hread]
    dsimp only
    obtain ⟨u, rfl⟩ := hot.number_of_sub hr
    rw [run_bind, toNumber_number]
    dsimp only
    have hnew := update_number hot hn
    rw [PropertyKey.toValue, putRef_toJSString]
    exact put_then (fun _ => rfl)
      (put_tuple hst.ok (ht.library.step hst) hbt hx hlt (hnew.of_subtype (sub_subst σ _ _ hsub)) trivial)
      trivial (update_result hot hnew) (hbf.val hst.ok)

end update

end JS.Types
