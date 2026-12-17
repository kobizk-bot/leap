import JS.Types.Safety.Induction

/-!
# Bounds tests

`i < a.length`, `a.length > i` and `a.length === 0`: the index and the length are read without
effects, and a true or false test establishes the bounds fact of the judgment.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

theorem Number.lessThan_of_rat {x y : Number} {a b : Rat} (hx : x.toRat? = some a)
    (hy : y.toRat? = some b) : Number.lessThan x y = some (decide (a < b)) := by
  simp [Number.lessThan, Number.isNaN_of_toRat? hx, Number.isNaN_of_toRat? hy, hx, hy]

theorem idxOf?_num {m : Number} {I : Idx} (h : idxOf? (.num m) = some I) :
    ∃ n, I = .lit n ∧ m.toRat? = some (n : Rat) := by
  simp only [idxOf?, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨n, ⟨l, hl, hn⟩, rfl⟩ := h
  refine ⟨n, rfl, ?_⟩
  unfold Lit.ofNumber? at hl
  split at hl
  · cases hl
  · split at hl
    · cases hl
      rename_i hz
      simp only [Lit.toNat?] at hn
      simp only [Number.isNatValued, Number.toRat?_posZero] at hn
      simp at hn
      obtain ⟨_, rfl⟩ := hn
      have := (Number.rat_zero_iff (x := m)).mpr hz
      simpa using this
    · cases hl
      simp only [Lit.toNat?] at hn
      split at hn
      · rename_i hnat
        obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hn
        simp only [Number.isNatValued, hr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnat
        have hnn := Rat.num_nonneg.mpr hnat.1.2
        rw [hr]
        congr 1
        apply Rat.ext
        · simp only [Rat.num_natCast]; omega
        · simpa using hnat.1.1
      · cases hn

section cases

variable {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State}
  {env : EnvLoc}

theorem FlowOK.typeOf_lookup {x : String} {t : Ty} (h : FlowOK W s env Γ σ Φ)
    (hx : Φ.typeOf Γ x = some t) : ∃ vt, Γ.lookup x = some vt := by
  unfold Flow.typeOf at hx
  split at hx
  · rename_i u hu
    exact Option.isSome_iff_exists.mp (h.types x u (lookup_mem hu))
  · obtain ⟨vt, hvt, _⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨vt, hvt⟩

/-- An index expression evaluates without effects to a natural Number it denotes, or throws in
the temporal dead zone. -/
theorem index_out {P : Expr → Prop} (ih : ExprSafe P k) {i : Expr} {I : Idx} {si : Ty} {ti fi : Fl} {α : Type}
    {R : StoreTy → α → State → Prop} {sm : Summary} {d : Value → M α}
    (hPi : P i) (hI : idxOf? i = some I) (hd : HasType Γ (some Φ) i si ti fi) (hsub : sub si .nat = true)
    (ht : Typed W s env Γ σ Φ)
    (hcont : ∀ iv (n : Nat), Number.isNatValued iv = true → iv.toRat? = some (n : Rat) →
      IdxValue s env I n → Out W s env sm [] R (run (d (.number iv)) s)) :
    Out W s env sm [] R (run (evalExpr k env i >>= d) s) := by
  have typed (v : Value) (hr : run (evalExpr k env i) s = (.ok v, s)) :
      ∃ iv, v = .number iv ∧ Number.isNatValued iv = true := by
    have hc : Γ.Covers i.summary := by
      cases i <;> simp [idxOf?] at hI <;> intro y hy <;> simp [Expr.summary] at hy
    have ho := ih hPi hd hc ht
    rw [hr] at ho
    obtain ⟨W', _, _, hty, _⟩ := ho
    exact hty.nat_of_sub hsub
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    cases i with
    | ident y =>
      simp only [idxOf?, Option.some.injEq] at hI
      subst hI
      obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp (hd.ident_inv y rfl rfl)
      obtain ⟨l, b, bs, hb, hbs, _⟩ := ht.flow.vars y vt hvt
      rw [evalExpr_ident]
      cases hv : bindingValue s l y b with
      | none => exact Out.tdz ht hb hbs hv
      | some v =>
        have hr := run_getBinding_some ht.store hb hv
        obtain ⟨iv, rfl, hnat⟩ := typed v (by rw [evalExpr_ident]; exact hr)
        obtain ⟨n, hn⟩ := Number.natural_of_isNatValued hnat
        rw [run_bind, hr]
        exact hcont iv n hnat hn ⟨l, b, iv, hb, hv, hn⟩
    | num m =>
      obtain ⟨n, rfl, hn⟩ := idxOf?_num hI
      have hr : run (evalExpr (k + 1) env (.num m)) s = (.ok (.number m), s) := by
        simp [evalExpr, run_pure]
      have hm : Number.isNatValued m = true := by
        obtain ⟨iv, he, hnat⟩ := typed _ hr
        cases Value.number.inj he
        exact hnat
      rw [run_bind, hr]
      exact hcont m n hm hn rfl
    | _ => simp [idxOf?] at hI

/-- An array variable's length, read without effects. -/
theorem length_out {a : String} {e : Ty} {ro : Bool} {α : Type} {R : StoreTy → α → State → Prop}
    {sm : Summary} {d : Value → M α} (hτ : Φ.typeOf Γ a = some (.array e ro))
    (ht : Typed W s env Γ σ Φ)
    (hcont : ∀ la ba loc len w, BindingAt s env a la ba → bindingValue s la a ba = some (.object loc) →
      (s.obj? loc).map (·.kind) = some (.array len w) → len < 2^32 →
      ValueHasType W (.object loc) ((Ty.array e ro).subst σ) →
      Out W s env sm [] R (run (d (.number (.ofNat len))) s)) :
    Out W s env sm [] R (run (evalExpr k env (.member (.ident a) "length") >>= d) s) := by
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    rw [evalExpr_member]
    cases k with
    | zero => rw [run_bind, run_bind, run_evalExpr_zero]; trivial
    | succ k =>
      obtain ⟨vt, hvt⟩ := ht.flow.typeOf_lookup hτ
      obtain ⟨l, b, bs, hb, hbs, _⟩ := ht.flow.vars a vt hvt
      rw [evalExpr_ident]
      cases hv : bindingValue s l a b with
      | none =>
        rw [run_bind, run_bind, run_getBinding_none ht.store hb hbs hv, run_throwError]
        exact ⟨W, (Grows.push s _).step ht.store (cells_pushError ht.store ht.library.toRealmOK _)
      (ClosuresFrom.push s _ (fun _ h => by simp [errorObj] at h)) env _ [], by simp [Value.Valid]⟩
      | some v =>
        have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
        have hty := hf.current_value hvt hτ hb hv
        obtain ⟨loc, len, rfl, hlen, hkind, hfind⟩ :=
          hty.array_length_finds ht.store (.inl ⟨e, ro, rfl⟩)
        rw [run_bind, run_bind, run_getBinding_some ht.store hb hv]
        dsimp only
        rw [show ofString "length" = lengthKey from rfl, run_getMember_object ht.store hfind,
          run_propertyValue_data]
        exact hcont l b loc len true hb hv hkind hlen hty

theorem safe_boundLt {P : Expr → Prop} (ih : ExprSafe P k) {i : Expr} {I : Idx} {si : Ty} {ti fi : Fl} {a : String}
    {e : Ty} {ro : Bool} (hPi : P i) (hI : idxOf? i = some I) (hd : HasType Γ (some Φ) i si ti fi)
    (hsub : sub si .nat = true) (hτ : Φ.typeOf Γ a = some (.array e ro))
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary .lt i (.member (.ident a) "length")).summary []
      (ExprR env Γ σ .boolean (some (Φ.addBound I a)) (some Φ))
      (run (evalExpr (k + 1) env (.binary .lt i (.member (.ident a) "length"))) s) := by
  rw [Operators.evalExpr_binary (by simp) (by simp)]
  refine index_out ih hPi hI hd hsub ht fun iv n hnat hn hidx => ?_
  refine length_out hτ ht fun la ba loc len w hb hv hkind hlen hty => ?_
  have hlt := Number.lessThan_of_rat (y := .ofNat len) hn (array_length_toRat hlen)
  refine ⟨W, Step.refl ht.store env _ [], trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
  have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
  obtain ⟨vt, hvt⟩ := ht.flow.typeOf_lookup hτ
  have hgi : ∀ y, I = .var y → (Γ.lookup y).isSome = true := by
    intro y hy
    cases i with
    | ident z =>
      simp only [idxOf?, Option.some.injEq] at hI
      rw [← hI] at hy
      cases hy
      exact hd.ident_inv _ rfl rfl
    | num m =>
      obtain ⟨n', h1, _⟩ := idxOf?_num hI
      rw [h1] at hy
      cases hy
    | _ => simp [idxOf?] at hI
  have := hf.boundLt_length ht.store (by simp [hvt]) hgi (by rw [Ty.subst_array] at hty; exact hty)
    hb hv hkind hidx hn hlt
  simp only [hlt, toBoolean]
  by_cases hc : (n : Rat) < len
  · simp only [hc, decide_true, ↓reduceIte] at this ⊢; exact this
  · simp only [hc, decide_false] at this ⊢; simpa using this

theorem idx_scope {i : Expr} {I : Idx} {si : Ty} {ti fi : Fl} (hI : idxOf? i = some I)
    (hd : HasType Γ (some Φ) i si ti fi) : ∀ y, I = .var y → (Γ.lookup y).isSome = true := by
  intro y hy
  cases i with
  | ident z =>
    simp only [idxOf?, Option.some.injEq] at hI
    rw [← hI] at hy
    cases hy
    exact hd.ident_inv _ rfl rfl
  | num m =>
    obtain ⟨n', h1, _⟩ := idxOf?_num hI
    rw [h1] at hy
    cases hy
  | _ => simp [idxOf?] at hI

theorem safe_boundGt {P : Expr → Prop} (ih : ExprSafe P k) {i : Expr} {I : Idx} {si : Ty} {ti fi : Fl} {a : String}
    {e : Ty} {ro : Bool} (hPi : P i) (hI : idxOf? i = some I) (hd : HasType Γ (some Φ) i si ti fi)
    (hsub : sub si .nat = true) (hτ : Φ.typeOf Γ a = some (.array e ro))
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary .gt (.member (.ident a) "length") i).summary []
      (ExprR env Γ σ .boolean (some (Φ.addBound I a)) (some Φ))
      (run (evalExpr (k + 1) env (.binary .gt (.member (.ident a) "length") i)) s) := by
  rw [Operators.evalExpr_binary (by simp) (by simp)]
  refine length_out hτ ht fun la ba loc len w hb hv hkind hlen hty => ?_
  refine index_out ih hPi hI hd hsub ht fun iv n hnat hn hidx => ?_
  have hlt := Number.lessThan_of_rat (y := .ofNat len) hn (array_length_toRat hlen)
  refine ⟨W, Step.refl ht.store env _ [], trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
  have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
  obtain ⟨vt, hvt⟩ := ht.flow.typeOf_lookup hτ
  have := hf.boundLt_length ht.store (by simp [hvt]) (idx_scope hI hd)
    (by rw [Ty.subst_array] at hty; exact hty) hb hv hkind hidx hn hlt
  simp only [hlt, toBoolean]
  by_cases hc : (n : Rat) < len
  · simp only [hc, decide_true, ↓reduceIte] at this ⊢; exact this
  · simp only [hc, decide_false] at this ⊢; simpa using this

theorem safe_lengthZero {op : BinaryOp} {eq : Bool} {z : Number} {a : String} {e : Ty} {ro : Bool}
    (hop : eqSense op = some eq) (hz : Number.isZero z = true)
    (hτ : Φ.typeOf Γ a = some (.array e ro)) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary op (.member (.ident a) "length") (.num z)).summary []
      (ExprR env Γ σ .boolean (if eq then some Φ else some (Φ.addBound (.lit 0) a))
        (if eq then some (Φ.addBound (.lit 0) a) else some Φ))
      (run (evalExpr (k + 1) env (.binary op (.member (.ident a) "length") (.num z))) s) := by
  have hne : op ≠ .instanceof ∧ op ≠ .in := by
    constructor <;> rintro rfl <;> simp [eqSense] at hop
  rw [Operators.evalExpr_binary hne.1 hne.2]
  refine length_out hτ ht fun la ba loc len w hb hv hkind hlen hty => ?_
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    rw [run_bind, show run (evalExpr (k + 1) env (.num z)) s = (.ok (.number z), s) by
      simp [evalExpr, run_pure]]
    dsimp only
    rw [run_binaryOp_eq hop]
    refine ⟨W, Step.refl ht.store env _ [], trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
    have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
    obtain ⟨vt, hvt⟩ := ht.flow.typeOf_lookup hτ
    have := hf.lengthZero_length ht.store (by simp [hvt]) (by rw [Ty.subst_array] at hty; exact hty)
      hb hv hkind hz rfl
    cases hp : isStrictlyEqual (.number (.ofNat len)) (.number z) <;> cases eq <;>
      simp only [hp, toBoolean, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true,
        ↓reduceIte, Bool.false_eq_true] at this ⊢ <;> exact this

end cases

end JS.Types
