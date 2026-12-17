import JS.Types.Safety.Expr

/-!
# Operators

The operators typed code applies, on operands of their types: they run no code, change no state
and give values of the operator's result type.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure)

theorem Number.toRat?_one_of_equal {m : Number} (hm : Number.equal m (.ofNat 1) = true) :
    m.toRat? = some 1 := by
  have h1 : (Number.ofNat 1).toRat? = some 1 := by
    simpa using Number.toRat?_ofNat (n := 1) (by decide)
  unfold Number.equal at hm
  rw [h1] at hm
  split at hm
  · cases hm
  · split at hm
    · rename_i a b ha hb
      cases hb
      simp only [beq_iff_eq] at hm
      rw [ha, hm]
    · rename_i hne
      have : m = .ofNat 1 := by
        cases m; simp only [beq_iff_eq] at hm; cases hm; rfl
      subst this
      exact absurd h1 (hne _ _ rfl)

/-- Adding one to a natural Number gives a natural Number: up to `2^53` the sum is exact, and
`2^53 + 1` rounds to `2^53`. -/
theorem Number.isNatValued_add_one {n m : Number} (hn : Number.isNatValued n = true)
    (hm : Number.equal m (.ofNat 1) = true) : Number.isNatValued (Number.add n m) = true := by
  have hm1 := Number.toRat?_one_of_equal hm
  cases hr : n.toRat? with
  | none => simp [Number.isNatValued, hr] at hn
  | some a =>
  obtain ⟨k, hk⟩ := Number.natural_of_isNatValued hn
  rw [hr] at hk
  cases hk
  have hk53 : k ≤ 2^53 := by
    simp only [Number.isNatValued, hr, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact_mod_cast hn.2
  have hadd : Number.add n m = Number.roundSigned (((k + 1 : Nat) : Int) : Rat) (n.isNegative && m.isNegative) := by
    simp only [Number.add, Number.isNaN_of_toRat? hr, Number.isNaN_of_toRat? hm1,
      Number.isFinite_of_toRat? hr, Number.isFinite_of_toRat? hm1, hr, hm1]
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    norm_cast
  rw [hadd]
  by_cases hlt : k + 1 ≤ 2^53
  · have hs := Number.toRat?_roundSigned_int ((k + 1 : Nat) : Int) (n.isNegative && m.isNegative)
      (by rw [Int.natAbs_natCast]; exact hlt)
    simp only [Number.isNatValued, hs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · norm_cast
    · norm_cast; exact Nat.zero_le _
    · have : (((k + 1 : Nat) : Int) : Rat) = ((k + 1 : Nat) : Rat) := rfl
      rw [this]
      exact_mod_cast hlt
  · have : k = 2^53 := by omega
    subst this
    have hz : ((((2^53 + 1 : Nat) : Int)) : Rat) ≠ 0 := by decide
    have hbig : (Number.ofRat ((((2^53 + 1 : Nat) : Int)) : Rat)).toRat? = some (2^53 : Rat) := by
      decide +kernel
    simp only [Number.roundSigned, beq_iff_eq, hz, ↓reduceIte, Number.isNatValued, hbig]
    decide

section values

variable {W : StoreTy} {σ : List (String × Ty)} {v : Value}

theorem ValueHasType.number_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s .number = true) : ∃ n, v = .number n := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  rw [Ty.subst_number] at this
  exact this

theorem ValueHasType.string_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s .string = true) : ∃ str, v = .string str := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  rw [Ty.subst_string] at this
  exact this

theorem ValueHasType.nat_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s .nat = true) : ∃ n, v = .number n ∧ Number.isNatValued n = true := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  rw [Ty.subst_nat] at this
  exact this

theorem ValueHasType.one_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s (.lit oneLit) = true) : ∃ m, v = .number m ∧ Number.equal m (.ofNat 1) = true := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  rw [Ty.subst_lit] at this
  exact this

/-- A value of a primitive type: undefined, null, a Boolean, a Number or a String. -/
def PrimValue : Value → Prop
  | .undefined | .null | .bool _ | .number _ | .string _ => True
  | _ => False

theorem ValueHasType.prim_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : s.isPrimitive = true) : PrimValue v := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  simp only [primitive, Ty.subst_union, List.map_cons, List.map_nil, Ty.subst_undefined,
    Ty.subst_null, Ty.subst_boolean, Ty.subst_number, Ty.subst_string] at this
  simp only [ValueHasType, AnyHasType] at this
  rcases this with rfl | rfl | ⟨b, rfl⟩ | ⟨n, rfl⟩ | ⟨str, rfl⟩ | h
  all_goals first | trivial | exact h.elim

theorem ValueHasType.nullish_of_sub {s : Ty} (hv : ValueHasType W v (s.subst σ))
    (h : sub s nullishTy = true) : v = .undefined ∨ v = .null := by
  have := hv.of_subtype (sub_subst σ _ _ h)
  simp only [nullishTy, Ty.subst_union, List.map_cons, List.map_nil, Ty.subst_undefined,
    Ty.subst_null, ValueHasType, AnyHasType] at this
  rcases this with h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim

end values

/-- Loose equality with `null` or `undefined` compares without converting. -/
theorem run_looselyEqual_nullish {call : CallFn} {x y : Value} {st : State}
    (h : (x = .undefined ∨ x = .null) ∨ (y = .undefined ∨ y = .null)) :
    ∃ b, run (isLooselyEqual call x y) st = (.ok b, st) := by
  rcases h with (rfl | rfl) | (rfl | rfl)
  all_goals first | (cases y <;> exact ⟨_, rfl⟩) | (cases x <;> exact ⟨_, rfl⟩)

theorem run_toPrimitive_prim {call : CallFn} {v : Value} {hint : Hint} {s : State}
    (hv : PrimValue v) : run (toPrimitive call v hint) s = (.ok v, s) := by
  cases v <;> first | rfl | exact hv.elim

theorem run_primitiveToString {v : Value} {s : State} (hv : PrimValue v) :
    ∃ str, run (primitiveToString v) s = (.ok str, s) := by
  cases v <;> first | exact ⟨_, rfl⟩ | exact hv.elim

theorem run_toNumber_prim {call : CallFn} {v : Value} {s : State} (hv : PrimValue v) :
    ∃ n, run (toNumber call v) s = (.ok n, s) := by
  cases v <;> first | exact ⟨_, rfl⟩ | exact hv.elim

theorem run_add_string {call : CallFn} {x y : Value} {st : State} (px : PrimValue x)
    (py : PrimValue y) (h : (∃ a, x = .string a) ∨ (∃ b, y = .string b)) :
    ∃ str, run (binaryOp call .add x y) st = (.ok (.string str), st) := by
  rcases h with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · cases y <;> first | exact py.elim |
      simp [binaryOp, toPrimitive, primitiveToString]
  · cases x <;> first | exact px.elim |
      simp [binaryOp, toPrimitive, primitiveToString]

/-- A typed binary operator runs no code and gives a value of its result type. -/
theorem run_binaryOp {W : StoreTy} {σ : List (String × Ty)} {call : CallFn} {op : BinaryOp}
    {s t τ : Ty} {x y : Value} {st : State} (hop : binopTy op s t = some τ)
    (hx : ValueHasType W x (s.subst σ)) (hy : ValueHasType W y (t.subst σ)) :
    ∃ v, run (binaryOp call op x y) st = (.ok v, st) ∧ ValueHasType W v (τ.subst σ) ∧
      v.Valid st := by
  cases op <;> simp only [binopTy, Option.ite_none_right_eq_some, Option.some.injEq,
    reduceCtorEq] at hop
  case add =>
    split at hop
    · rename_i h
      simp only [Bool.and_eq_true] at h
      cases hop
      obtain ⟨n, rfl, hn⟩ := hx.nat_of_sub h.1
      obtain ⟨m, rfl, hm⟩ := hy.one_of_sub h.2
      refine ⟨.number (n.add m), by simp [binaryOp, toPrimitive, toNumber], ?_, trivial⟩
      rw [Ty.subst_nat]
      exact ⟨_, rfl, Number.isNatValued_add_one hn hm⟩
    · split at hop
      · rename_i _ h
        simp only [Bool.and_eq_true] at h
        cases hop
        obtain ⟨n, rfl⟩ := hx.number_of_sub h.1
        obtain ⟨m, rfl⟩ := hy.number_of_sub h.2
        exact ⟨.number (n.add m), by simp [binaryOp, toPrimitive, toNumber],
          by rw [Ty.subst_number]; exact ⟨_, rfl⟩, trivial⟩
      · split at hop
        · rename_i _ _ h
          cases hop
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h
          obtain ⟨⟨hps, hpt⟩, hstr⟩ := h
          have px := hx.prim_of_sub hps
          have py := hy.prim_of_sub hpt
          have hone : (∃ a, x = .string a) ∨ (∃ b, y = .string b) := by
            rcases hstr with h | h
            · exact .inl (hx.string_of_sub h)
            · exact .inr (hy.string_of_sub h)
          obtain ⟨str, hr⟩ := run_add_string (call := call) (st := st) px py hone
          exact ⟨_, hr, by rw [Ty.subst_string]; exact ⟨_, rfl⟩, trivial⟩
        · cases hop
  case looseEq =>
    obtain ⟨h, rfl⟩ := hop
    simp only [Bool.or_eq_true] at h
    obtain ⟨b, hb⟩ := run_looselyEqual_nullish (call := call) (st := st)
      (h.imp hx.nullish_of_sub hy.nullish_of_sub)
    exact ⟨.bool b, by simp [binaryOp, Logic.run_map, hb],
      by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
  case looseNe =>
    obtain ⟨h, rfl⟩ := hop
    simp only [Bool.or_eq_true] at h
    obtain ⟨b, hb⟩ := run_looselyEqual_nullish (call := call) (st := st)
      (h.imp hx.nullish_of_sub hy.nullish_of_sub)
    exact ⟨.bool !b, by simp [binaryOp, Logic.run_map, hb],
      by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
  case strictEq =>
    cases hop
    exact ⟨_, rfl, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
  case strictNe =>
    cases hop
    exact ⟨_, rfl, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
  case lt | gt | le | ge =>
    obtain ⟨h, rfl⟩ := hop
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨n, rfl⟩ := hx.number_of_sub h1
      obtain ⟨m, rfl⟩ := hy.number_of_sub h2
      exact ⟨_, rfl, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
    · obtain ⟨n, rfl⟩ := hx.string_of_sub h1
      obtain ⟨m, rfl⟩ := hy.string_of_sub h2
      exact ⟨_, rfl, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, trivial⟩
  all_goals
    obtain ⟨h, rfl⟩ := hop
    simp only [Bool.and_eq_true] at h
    obtain ⟨n, rfl⟩ := hx.number_of_sub h.1
    obtain ⟨m, rfl⟩ := hy.number_of_sub h.2
    exact ⟨_, rfl, by rw [Ty.subst_number]; exact ⟨_, rfl⟩, trivial⟩

theorem Operators.evalExpr_binary {k : Nat} {env : EnvLoc} {op : BinaryOp} {a b : Expr}
    (hi : op ≠ .instanceof) (hn : op ≠ .in) :
    evalExpr (k + 1) env (.binary op a b) =
      (do let x ← evalExpr k env a; let y ← evalExpr k env b; binaryOp (callFunction k) op x y) := by
  cases op <;> first | (exact absurd rfl hi) | (exact absurd rfl hn) | simp only [evalExpr]

theorem binopTy_ne {op : BinaryOp} {s t τ : Ty} (h : binopTy op s t = some τ) :
    op ≠ .instanceof ∧ op ≠ .in := by
  constructor <;> rintro rfl <;> simp [binopTy] at h

theorem safe_binary {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy}
    {s : State} {env : EnvLoc} {P : Expr → Prop} (ih : ExprSafe P k) {op : BinaryOp}
    {a b : Expr} (hPa : P a) (hPb : P b)
    {sa t τ : Ty} {at' af bt bf : Fl}
    (hda : HasType Γ (some Φ) a sa at' af) (hdb : HasType Γ (Fl.val at' af) b t bt bf)
    (hop : binopTy op sa t = some τ) (hc : Γ.Covers (Expr.binary op a b).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary op a b).summary [] (ExprR env Γ σ τ (Fl.val bt bf) (Fl.val bt bf))
      (run (evalExpr (k + 1) env (.binary op a b)) s) := by
  rw [Operators.evalExpr_binary (binopTy_ne hop).1 (binopTy_ne hop).2]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := b.summary) ht.store ht.env (ih hPa hda hc.left ht)
    (fun W₁ x s₁ hst ⟨_, hx, hf⟩ => ?_) (fun _ h => h) (fun h => h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
  rw [heq] at hdb
  refine Out.bind_into (sm₂ := {}) hst.ok (ht.next hst hf₁).env (ih hPb hdb hc.right (ht.next hst hf₁))
    (fun W₂ y s₂ hst₂ ⟨_, hy, hf₂⟩ => ?_) (by simp) (by simp)
  obtain ⟨v, hr, hv, hvv⟩ := run_binaryOp (call := callFunction k) (st := s₂) hop
    (ValueHasType.mono hst₂.ext _ hx) hy
  rw [hr]
  exact ⟨W₂, Step.refl hst₂.ok env {} [], .of_val hvv hv (hf₂.val hst₂.ok)⟩

end JS.Types
