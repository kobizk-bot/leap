import JS.Shallow.Class

/-!
# Expressions that write nothing

`SimER Δ scs e m`: the expression `e`, which may call functions and methods that write nothing,
evaluates to the value `m` computes in a later world that keeps every cell, from which the scopes
represent the same shallow state. Such expressions are operands of binary operators with effects
on both sides (`simER_binary`), keys of array reads (`simER_index`), conditions (`cond_readOnly`)
and values of array writes (`eff_indexAssignAE`), where the deep evaluation reads an object before
it. `BinQ op g` states that the operator `op` computes `g` on encoded values.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section deep

variable {E : EnvLoc}

theorem evalExpr_binaryQ {s : State} {Q : Post Value} {op : BinaryOp} {l r : Expr}
    (hop : op ≠ .instanceof ∧ op ≠ .in)
    (h : Total (evalExpr · E l) ⟨fun x s1 =>
      Total (evalExpr · E r) ⟨fun y s2 => ∃ v, binaryQ op x y = some v ∧ Q.ok v s2,
        Q.throw⟩ s1, Q.throw⟩ s) :
    Total (evalExpr · E (.binary op l r)) Q s := by
  apply Total.of_succ
  cases op <;> try { exact False.elim (hop.1 rfl) } <;> try { exact False.elim (hop.2 rfl) }
  all_goals
    change Total (fun k => evalExpr k E l >>= fun x => evalExpr k E r >>= fun y => binaryOp (callFunction k) _ x y) Q s
    apply Total.bind
    refine Total.mono h (fun x s1 hx => ?_) (fun _ _ h => h)
    apply Total.bind
    refine Total.mono hx (fun y s2 ⟨v, hb, hv⟩ => ?_) (fun _ _ h => h)
    exact Total.of_forall (fun _ => run_binaryQ hb) hv

theorem evalExpr_index {s : State} {Q : Post Value} {obj key : Expr}
    (h : Total (evalExpr · E obj) ⟨fun base s1 => Total (evalExpr · E key) ⟨fun k s2 => ∃ v,
      getMemberP s2 base k = some v ∧ Q.ok v s2, Q.throw⟩ s1, Q.throw⟩ s) :
    Total (evalExpr · E (.index obj key)) Q s := by
  apply Total.of_succ
  change Total (fun k => evalExpr k E obj >>= fun b => evalExpr k E key >>= fun kv =>
    getMember (callFunction k) b kv) Q s
  apply Total.bind
  refine Total.mono h (fun b s1 hb => ?_) (fun _ _ h => h)
  apply Total.bind
  exact Total.mono hb (fun _ _ ⟨_, hp, hq⟩ => Total.of_forall (fun _ => run_getMember hp) hq) (fun _ _ h => h)

/-- `a[k] = e` with `a` and `k` without effects and `e` evaluated after them. -/
theorem total_assign_indexE {a key e : Expr} {l : Loc} {kv : Value} {pk : PropertyKey} {st : State}
    {Q : Post Value} (ha : evalP st E a = some (.object l)) (hk : evalP st E key = some kv)
    (hpk : propertyKeyP kv = some pk)
    (he : Total (evalExpr · E e) ⟨fun v st1 => ∃ st', (∀ call, run (putV call (.object l) pk v (.object l)) st1 =
      (.ok ⟨⟩, st')) ∧ Q.ok v st', Q.throw⟩ st) :
    Total (evalExpr · E (.assign none (.index a key) e)) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  change Total (fun k => (evalExpr k E a >>= fun b => evalExpr k E key >>= fun kv' => pure (Ref.prop b kv' b)) >>=
    fun r => evalExpr (k + 1) E e >>= fun w => putRef (k + 1) E r w >>= fun _ => pure w) Q st
  apply Total.bind
  refine ⟨_, ((evalP_converges a ha).bind_ok (d := fun k b => evalExpr k E key >>= fun kv' => pure (Ref.prop b kv' b))
    ((evalP_converges key hk).bind_ok (d := fun k kv' => pure (Ref.prop (.object l) kv' (.object l)))
      (Converges.of_forall fun _ => rfl))), ?_⟩
  apply Total.bind
  refine Total.mono he.succ (fun v st1 ⟨st', hput, hq⟩ => ?_) (fun _ _ h => h)
  change Total (fun k => (do
      putV (callFunction k) (.object l) (← toPropertyKey (callFunction k) kv) v (.object l)) >>= fun _ => pure v) Q st1
  refine Total.of_forall (o := (.ok v, st')) (fun k => ?_) hq
  simp only [bind_assoc, run_bind, run_toPropertyKey hpk, hput, run_pure]

/-- `a[k] = e` with `a` without effects and `k` and `e` evaluated after it. -/
theorem total_assign_indexKE {a key e : Expr} {l : Loc} {st : State} {Q : Post Value}
    (ha : evalP st E a = some (.object l))
    (hk : Total (evalExpr · E key) ⟨fun kv st1 => ∃ pk, propertyKeyP kv = some pk ∧
      Total (evalExpr · E e) ⟨fun v st2 => ∃ st', (∀ call, run (putV call (.object l) pk v (.object l)) st2 =
        (.ok ⟨⟩, st')) ∧ Q.ok v st', Q.throw⟩ st1, Q.throw⟩ st) :
    Total (evalExpr · E (.assign none (.index a key) e)) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  change Total (fun k => (evalExpr k E a >>= fun b => evalExpr k E key >>= fun kv' => pure (Ref.prop b kv' b)) >>=
    fun r => evalExpr (k + 1) E e >>= fun w => putRef (k + 1) E r w >>= fun _ => pure w) Q st
  apply Total.bind
  apply Total.bind
  refine ⟨_, evalP_converges a ha, ?_⟩
  apply Total.bind
  refine Total.mono hk (fun kv st1 ⟨pk, hpk, he⟩ => ?_) (fun _ _ h => h)
  refine Total.of_forall (o := (.ok (Ref.prop (.object l) kv (.object l)), st1)) (fun _ => rfl) ?_
  apply Total.bind
  refine Total.mono he.succ (fun v st2 ⟨st', hput, hq⟩ => ?_) (fun _ _ h => h)
  change Total (fun k => (do
      putV (callFunction k) (.object l) (← toPropertyKey (callFunction k) kv) v (.object l)) >>= fun _ => pure v) Q st2
  refine Total.of_forall (o := (.ok v, st')) (fun k => ?_) hq
  simp only [bind_assoc, run_bind, run_toPropertyKey hpk, hput, run_pure]

end deep

/-- An array read at an integer key, as `read` models it. -/
theorem DenseArray.getMemberP_read {α : Type} [Prim α] {st : State} {m : Loc} {a : Array α}
    (hw : World st) (hd : DenseArray st m (a.toList.map Enc.enc)) {k : Int} {v : Option α} (hv : read a k = some v) :
    getMemberP st (.object m) (Enc.enc k) = some (Enc.enc v) := by
  simp only [read] at hv; split at hv <;> cases hv
  rename_i hb
  have hsize := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  simp only [Enc.enc, hkey]
  by_cases hin : 0 ≤ k ∧ k.toNat < a.size
  · simp only [idx, hin, and_self, ↓reduceDIte]
    rw [hd.getMemberP_index (by simpa using hsize) (by simpa using hin.2)]
    simp
  · simp only [idx, hin, ↓reduceDIte]
    have hge : a.size ≤ k.toNat := by omega
    simp only [getMemberP, propertyKeyP, Option.bind_some, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]
    rw [getPropP, show PropertyKey.string (JSString.ofNat k.toNat) = .ofNat k.toNat from rfl,
      findPropertyP_beyond hw hd (by simpa using hge) (by omega)]
    rfl

/-! ## Operators on encoded values -/

/-- The binary operator `op` computes `g` on encoded values. -/
def BinQ {α β γ : Type} [Enc α] [Enc β] [Enc γ] (op : BinaryOp) (g : α → β → Option γ) : Prop :=
  ∀ a b c, Enc.ok a → Enc.ok b → g a b = some c → binaryQ op (Enc.enc a) (Enc.enc b) = some (Enc.enc c) ∧ Enc.ok c

theorem binQ_iadd : BinQ .add fun (x y : Int) => (some x).bind fun a => (some y).bind fun b => iadd a b := by
  intro a b c oa ob hc
  simp only [Option.bind_some, iadd, safe] at hc; split at hc <;> cases hc
  rename_i hs
  exact ⟨by simp [binaryQ, Enc.enc, toNumberP, Number.add_ofInt a b oa ob hs], hs⟩

theorem binQ_isub : BinQ .sub fun (x y : Int) => (some x).bind fun a => (some y).bind fun b => isub a b := by
  intro a b c oa ob hc
  simp only [Option.bind_some, isub, safe] at hc; split at hc <;> cases hc
  rename_i hs
  exact ⟨by simp [binaryQ, Enc.enc, toNumberP, Number.sub_ofInt a b oa ob hs], hs⟩

theorem binQ_icmp (op : BinaryOp) (r : Int → Int → Bool)
    (hop : ∀ a b : Int, a.natAbs ≤ 2^53 → b.natAbs ≤ 2^53 →
      binaryQ op (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (r a b))) :
    BinQ op fun (x y : Int) => (some x).bind fun a => (some y).bind fun b => some (r a b) := by
  intro a b c oa ob hc
  simp only [Option.bind_some, Option.some.injEq] at hc
  subst hc
  exact ⟨hop a b oa ob, trivial⟩

/-- A conversion of a value to a Number for arithmetic and comparisons. -/
def NumConv {α β : Type} [Enc α] [Numeric β] (c : α → Option β) : Prop :=
  ∀ x a, Enc.ok x → c x = some a → toNumberP (Enc.enc x) = some (Numeric.toNum a)

theorem numConv_num : NumConv (α := Number) some := by
  intro x a _ h; cases h; rfl

theorem numConv_ofInt : NumConv fun (x : Int) => (some x).map JS.Number.ofInt := by
  intro x a _ h; cases h; rfl

theorem binQ_ncmp {α β α' β' : Type} [Enc α'] [Enc β'] [Numeric α] [Numeric β] {cx : α' → Option α}
    {cy : β' → Option β} (hx : NumConv cx) (hy : NumConv cy) (op : BinaryOp) (r : Number → Number → Bool)
    (hop : ∀ x y : Value, ∀ a b : Number, toNumberP x = some a → toNumberP y = some b →
      binaryQ op x y = some (.bool (r a b))) :
    BinQ op fun x y => (cx x).bind fun a => (cy y).bind fun b => some (r (Numeric.toNum a) (Numeric.toNum b)) := by
  intro x y c ox oy hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  exact ⟨hop _ _ _ _ (hx x a ox ha) (hy y b oy hb), trivial⟩

/-- A conversion of a value to the type of a variable, which keeps its encoding. -/
def ConvQ {α β : Type} [Enc α] [Enc β] (c : α → Option β) : Prop :=
  ∀ a b, Enc.ok a → c a = some b → Enc.enc b = Enc.enc a ∧ Enc.ok b

theorem convQ_defined {α : Type} [Prim α] : ConvQ (id : Option α → Option α) := by
  intro a b _ h; cases h; exact ⟨rfl, Prim.okay _⟩

theorem convQ_ofInt : ConvQ fun (a : Int) => some (JS.Number.ofInt a) := by
  intro a b _ h; cases h; exact ⟨rfl, trivial⟩

theorem convQ_toIntP : ConvQ toIntP := by
  intro a b _ h
  obtain ⟨h1, h2⟩ := toIntP_spec h
  exact ⟨by simp [Enc.enc, h1], h2⟩

theorem convQ_definedToInt : ConvQ fun (a : Option Number) => a.bind toIntP := by
  intro a b _ h
  cases a with
  | none => cases h
  | some n =>
    obtain ⟨h1, h2⟩ := toIntP_spec (show toIntP n = some b from h)
    exact ⟨by simp [Enc.enc, h1], h2⟩

section readOnly

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- An expression whose effects write nothing simulates a shallow computation that keeps the
state: the deep state after it extends the one before. -/
def SimER {α : Type} [Enc α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (m : σ → Option (α × σ)) : Prop :=
  ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') → s' = s ∧
    Total (evalExpr · E e) ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s st' ∧
      Extends st st', fun _ _ => False⟩ st

theorem SimER.toE {α : Type} [Enc α] {e : Expr} {m : σ → Option (α × σ)} (h : SimER Δ scs e m) :
    SimE Δ scs e m := by
  intro L E es s st a s' hr hm
  obtain ⟨hs, ht⟩ := h L E es s st a s' hr hm
  subst s'
  exact Total.mono ht (fun _ _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩) (fun _ _ h => h)

theorem simER_pure {α : Type} [Enc α] {e : Expr} {f : σ → Option α} (h : SimPure Δ scs e f) :
    SimER Δ scs e (fun s => (f s).map fun a => (a, s)) := by
  intro L E es s st a s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a', ha, rfl, rfl⟩ := hm
  obtain ⟨ev, ok⟩ := h L E es s st a' hr ha
  exact ⟨rfl, Total.of_converges (evalP_converges e ev) ⟨rfl, ok, hr, Extends.refl st⟩⟩

/-- `l op r` with both operands writing nothing. -/
theorem simER_binary {α β γ : Type} [Enc α] [Enc β] [Enc γ] {op : BinaryOp} {l r : Expr}
    {ml : σ → Option (α × σ)} {mr : σ → Option (β × σ)} (hop : op ≠ .instanceof ∧ op ≠ .in)
    (hl : SimER Δ scs l ml) (hr : SimER Δ scs r mr) (g : α → β → Option γ) (hg : BinQ op g) :
    SimER Δ scs (.binary op l r)
      (fun s => (ml s).bind fun p => (mr p.2).bind fun q => (g p.1 q.1).map fun v => (v, q.2)) := by
  intro L E es s st c s' hrep hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨a, s₁⟩, ha, ⟨b, s₂⟩, hb, c', hc, rfl, rfl⟩ := hm
  obtain ⟨hs₁, hta⟩ := hl L E es s st a s₁ hrep ha
  subst s₁
  obtain ⟨hs₂, -⟩ := hr L E es s st b s₂ hrep hb
  subst s₂
  refine ⟨rfl, evalExpr_binaryQ hop (Total.mono hta (fun v st₁ ⟨hv, oa, hrep₁, hx₁⟩ => ?_) (fun _ _ h => h))⟩
  subst hv
  obtain ⟨-, htb'⟩ := hr L E es s st₁ b s hrep₁ hb
  refine Total.mono htb' (fun w st₂ ⟨hw, ob, hrep₂, hx₂⟩ => ?_) (fun _ _ h => h.elim)
  subst hw
  obtain ⟨h1, h2⟩ := hg a b c' oa ob hc
  exact ⟨_, h1, rfl, h2, hrep₂, hx₁.trans hx₂⟩

/-- `a[k]` of an array, with a key that writes nothing. -/
theorem simER_index {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} (ha : ArrR Δ scs ae get) {k : Expr}
    {mk : σ → Option (Int × σ)} (hk : SimER Δ scs k mk) :
    SimER Δ scs (.index ae k)
      (fun s => (mk s).bind fun p => (some p.1).bind fun x => (read (get p.2) x).map fun v => (v, p.2)) := by
  intro L E es s st v s' hr hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Option.bind_some] at hm
  obtain ⟨⟨x, s₁⟩, hx, w, hw, rfl, rfl⟩ := hm
  obtain ⟨hs₁, ht⟩ := hk L E es s st x s₁ hr hx
  subst s₁
  refine ⟨rfl, evalExpr_index ?_⟩
  obtain ⟨m, hl, -⟩ := ha L E es s st hr
  refine Total.of_converges (evalP_converges ae hl) (Total.mono ht (fun kv st' ⟨hkv, ok, hr', hx'⟩ => ?_)
    (fun _ _ h => h.elim))
  obtain ⟨m', hl', hd'⟩ := ha L E es s st' hr'
  rw [evalP_extends hx' ae hl] at hl'
  cases hl'
  subst hkv
  exact ⟨_, DenseArray.getMemberP_read hr'.world hd' hw, rfl, trivial, hr', hx'⟩

/-- A conversion of the value of an expression with effects. -/
theorem simE_conv {α β : Type} [Enc α] [Enc β] {e : Expr} {m : σ → Option (α × σ)} (h : SimE Δ scs e m)
    (c : α → Option β) (hc : ConvQ c) :
    SimE Δ scs e (fun s => (m s).bind fun p => (c p.1).map fun a => (a, p.2)) := by
  intro L E es s st b s' hr hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨a, s₁⟩, ha, b', hb, rfl, rfl⟩ := hm
  refine Total.mono (h L E es s st a s₁ hr ha) (fun v st' ⟨hv, ok, hr'⟩ => ?_) (fun _ _ h => h)
  obtain ⟨h1, h2⟩ := hc a b' ok hb
  exact ⟨by rw [hv, h1], h2, hr'⟩

/-- A conversion of the value of an expression that writes nothing. -/
theorem simER_conv {α β : Type} [Enc α] [Enc β] {e : Expr} {m : σ → Option (α × σ)} (h : SimER Δ scs e m)
    (c : α → Option β) (hc : ConvQ c) :
    SimER Δ scs e (fun s => (m s).bind fun p => (c p.1).map fun a => (a, p.2)) := by
  intro L E es s st b s' hr hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨a, s₁⟩, ha, b', hb, rfl, rfl⟩ := hm
  obtain ⟨hs, ht⟩ := h L E es s st a s₁ hr ha
  subst s₁
  refine ⟨rfl, Total.mono ht (fun v st' ⟨hv, ok, hr', hx⟩ => ?_) (fun _ _ h => h)⟩
  obtain ⟨h1, h2⟩ := hc a b' ok hb
  exact ⟨by rw [hv, h1], h2, hr', hx⟩

/-- A condition whose effects write nothing. -/
theorem cond_readOnly {c : Expr} {m : σ → Option (Bool × σ)} (h : SimER Δ scs c m) :
    SimC Δ scs c (fun s => (m s).map Prod.fst) := by
  intro L E es s st b hr hm
  simp only [Option.map_eq_some_iff] at hm
  obtain ⟨⟨b, s'⟩, hm, rfl⟩ := hm
  obtain ⟨hs, ht⟩ := h L E es s st b s' hr hm
  subst s'
  exact Total.mono ht (fun v st' ⟨hv, _, hr', _⟩ => ⟨by subst hv; cases b <;> rfl, hr'⟩) (fun _ _ h => h)

/-- A condition whose effects write nothing, tested by the truthiness of an array read. -/
theorem cond_readOnlyU {c : Expr} {m : σ → Option (Option Number × σ)} (h : SimER Δ scs c m) :
    SimC Δ scs c (fun s => (m s).map fun p => truthyU p.1) := by
  intro L E es s st b hr hm
  simp only [Option.map_eq_some_iff] at hm
  obtain ⟨⟨u, s'⟩, hm, rfl⟩ := hm
  obtain ⟨hs, ht⟩ := h L E es s st u s' hr hm
  subst s'
  exact Total.mono ht (fun v st' ⟨hv, _, hr', _⟩ => ⟨by subst hv; cases u <;> rfl, hr'⟩) (fun _ _ h => h)

/-- An array read tested by its truthiness, where `undefined` is falsy. -/
theorem cond_truthyU {c : Expr} {f : σ → Option (Option Number)} (h : SimPure Δ scs c f) :
    SimC Δ scs c (fun s => (f s).map truthyU) := by
  intro L E es s st b hr hf
  simp only [Option.map_eq_some_iff] at hf
  obtain ⟨u, hu, rfl⟩ := hf
  obtain ⟨ev, -⟩ := h L E es s st u hr hu
  exact Total.of_converges (evalP_converges c ev) ⟨by cases u <;> rfl, hr⟩

/-- `a && b` tested as a condition. -/
theorem cond_and {a b : Expr} {fa fb : σ → Option Bool} (ha : SimC Δ scs a fa) (hb : SimC Δ scs b fb) :
    SimC Δ scs (.logical .and a b) (fun s => (fa s).bind fun x => if x then fb s else some false) := by
  intro L E es s st c hr hf
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨x, hx, hf⟩ := hf
  refine Total.of_succ (Total.bind (Total.mono (ha L E es s st x hr hx) (fun v st₁ ⟨hv, hr₁⟩ => ?_) (fun _ _ h => h)))
  change Total (fun k => match LogicalOp.and with
    | .and => if toBoolean v then evalExpr k E b else pure v
    | .or => if toBoolean v then pure v else evalExpr k E b
    | .nullish => if v matches .undefined | .null then evalExpr k E b else pure v) _ st₁
  simp only [hv]
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hf ⊢
    exact Total.pure ⟨by rw [hv, hf], hr₁⟩
  · simp only [↓reduceIte] at hf ⊢
    exact hb L E es s st₁ c hr₁ hf

/-- `a || b` tested as a condition. -/
theorem cond_or {a b : Expr} {fa fb : σ → Option Bool} (ha : SimC Δ scs a fa) (hb : SimC Δ scs b fb) :
    SimC Δ scs (.logical .or a b) (fun s => (fa s).bind fun x => if x then some true else fb s) := by
  intro L E es s st c hr hf
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨x, hx, hf⟩ := hf
  refine Total.of_succ (Total.bind (Total.mono (ha L E es s st x hr hx) (fun v st₁ ⟨hv, hr₁⟩ => ?_) (fun _ _ h => h)))
  change Total (fun k => match LogicalOp.or with
    | .and => if toBoolean v then evalExpr k E b else pure v
    | .or => if toBoolean v then pure v else evalExpr k E b
    | .nullish => if v matches .undefined | .null then evalExpr k E b else pure v) _ st₁
  simp only [hv]
  cases x
  · simp only [Bool.false_eq_true, ↓reduceIte] at hf ⊢
    exact hb L E es s st₁ c hr₁ hf
  · simp only [↓reduceIte, Option.some.injEq] at hf ⊢
    exact Total.pure ⟨by rw [hv, hf], hr₁⟩

/-- `c ? t : e` with a condition whose effects write nothing. -/
theorem simE_condE {α : Type} [Enc α] {c t e : Expr} {mc : σ → Option (Bool × σ)} {mt me : σ → Option (α × σ)}
    (hc : SimER Δ scs c mc) (ht : SimE Δ scs t mt) (he : SimE Δ scs e me) :
    SimE Δ scs (.cond c t e) (fun s => (mc s).bind fun p => if p.1 then mt p.2 else me p.2) := by
  intro L E es s st a s' hrep hm
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨⟨b, s₁⟩, hb, hm⟩ := hm
  obtain ⟨hs₁, htc⟩ := hc L E es s st b s₁ hrep hb
  subst s₁
  refine evalExpr_cond (Total.mono htc (fun v st₁ ⟨hv, _, hrep₁, _⟩ => ?_) (fun _ _ h => h))
  subst hv
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm
    simp only [Enc.enc, toBoolean]
    exact he L E es s st₁ a s' hrep₁ hm
  · simp only [↓reduceIte] at hm
    simp only [Enc.enc, toBoolean]
    exact ht L E es s st₁ a s' hrep₁ hm

/-- A call of a method of the object an expression without effects evaluates to, which writes
nothing: the callee's call returns `m`'s value in a later world. -/
theorem simER_method {α : Type} [Enc α] {recvE : Expr} {name : String} {args : List ArrayElem}
    {m : σ → Option (α × σ)}
    (h : ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') → s' = s ∧
      ∃ xl fv, evalP st E recvE = some (.object xl) ∧ getPropP st xl (.string (ofString name)) = some fv ∧
        ArgsK E st args fun vs st1 => Callable st1 fv ∧
          Total (callFunction · fv (.object xl) vs)
            ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s st' ∧ Extends st1 st',
              fun _ _ => False⟩ st1) :
    SimER Δ scs (.call (.member recvE name) args) m := by
  intro L E es s st a s' hr hm
  obtain ⟨hs, xl, fv, hx, hf, hargs⟩ := h L E es s st a s' hr hm
  subst s'
  refine ⟨rfl, evalExpr_call_memberP hx hf ?_⟩
  refine (hargs.mono fun vs st1 _ hx1 _ ⟨hc, ht⟩ => ⟨hc, Total.mono ht
    (fun v st' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hx1.trans h4⟩) (fun _ _ h => h)⟩).evalArgs

/-- A read of a getter that writes nothing. -/
theorem simER_getter {α : Type} [Enc α] {recvE : Expr} {name : String} {m : σ → Option (α × σ)}
    (h : ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') → s' = s ∧
      ∃ xl f, evalP st E recvE = some (.object xl) ∧
        findPropertyP st xl (.string (ofString name)) = some (some (.accessor (.object f) .undefined false true)) ∧
        Total (callFunction · (.object f) (.object xl) [])
          ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s st' ∧ Extends st st',
            fun _ _ => False⟩ st) :
    SimER Δ scs (.member recvE name) m := by
  intro L E es s st a s' hr hm
  obtain ⟨hs, xl, f, hx, hf, ht⟩ := h L E es s st a s' hr hm
  exact ⟨hs, evalExpr_member_getter hx hf ht⟩

/-- A call of a function bound to `g` that writes nothing. -/
theorem simER_call {α : Type} [Enc α] {g : String} {args : List ArrayElem} {m : σ → Option (α × σ)}
    (h : ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') → s' = s ∧
      ∃ fv, lookupValue st E g = some fv ∧ ArgsK E st args fun vs st1 => Callable st1 fv ∧
        Total (callFunction · fv .undefined vs)
          ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s st' ∧ Extends st1 st',
            fun _ _ => False⟩ st1) :
    SimER Δ scs (.call (.ident g) args) m := by
  intro L E es s st a s' hr hm
  obtain ⟨hs, fv, hl, hargs⟩ := h L E es s st a s' hr hm
  subst s'
  refine ⟨rfl, evalExpr_call_ident hl ?_⟩
  refine (hargs.mono fun vs st1 _ hx1 _ ⟨hc, ht⟩ => ⟨hc, Total.mono ht
    (fun v st' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hx1.trans h4⟩) (fun _ _ h => h)⟩).evalArgs

end readOnly

/-! ## Statements -/

section stmts

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- An expression with effects evaluated for its effect on the state. -/
theorem eff_effect {α : Type} [Enc α] {e : Expr} {m : σ → Option (α × σ)} (h : SimE Δ scs e m) :
    SimEff (ρ := ρ) Δ scs e (SM.step fun s => (m s).map Prod.snd) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨⟨a, s₁⟩, hm, rfl⟩ := hs'
  exact Total.mono (h L E es s st a s₁ hr hm) (fun _ st' ⟨_, _, hr'⟩ => ⟨s₁, by simp [SM.step, hm], L, hr'⟩)
    (fun _ _ h => h)

/-- `a[k] = e` inside the array, with `k` without effects and `e` writing nothing. -/
theorem eff_indexAssignAE {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (ha : ArrW Δ scs ae get set) {key e : Expr} {fk : σ → Option Int} {mv : σ → Option (α × σ)}
    (hk : SimPure Δ scs key fk) (he : SimER Δ scs e mv) :
    SimEff (ρ := ρ) Δ scs (.assign none (.index ae key) e)
      (SM.step fun s => (fk s).bind fun k => (mv s).bind fun p => (upd (get p.2) k p.1).map (set p.2)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨k, hkv, ⟨v, s₁⟩, hv, a', ha', rfl⟩ := hs'
  obtain ⟨ek, ok⟩ := hk L E es s st k hr hkv
  obtain ⟨hs₁, ht⟩ := he L E es s st v s₁ hr hv
  subst s₁
  simp only [upd] at ha'; split at ha' <;> cases ha'
  rename_i hb
  obtain ⟨m, hl, hd0, -, -, -⟩ := ha L E es s st hr
  have hsize := hd0.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  refine total_assign_indexE (l := m) (pk := .ofNat k.toNat) hl ek
    (by simp [Enc.enc, propertyKeyP, hkey, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]; rfl)
    (Total.mono ht (fun w st₁ ⟨hw, _, hr₁, hx₁⟩ => ?_) (fun _ _ h => h.elim))
  subst hw
  obtain ⟨m', hl', hd, -, -, hwr⟩ := ha L E es s st₁ hr₁
  rw [evalP_extends hx₁ ae hl] at hl'
  cases hl'
  have hr' := hwr ((get s).set! k.toNat v) (by simpa using hsize)
  rw [map_enc_set] at hr'
  exact ⟨_, fun call => run_putV_index hd (by simpa using hsize) (by simpa using hb.2),
    set s ((get s).set! k.toNat v), by simp [SM.step, upd, hb, hkv, hv], L, hr'⟩

/-- `a[k] = e` inside the array, with `k` and `e` writing nothing. -/
theorem eff_indexAssignAKE {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (ha : ArrW Δ scs ae get set) {key e : Expr} {mk : σ → Option (Int × σ)} {mv : σ → Option (α × σ)}
    (hk : SimER Δ scs key mk) (he : SimER Δ scs e mv) :
    SimEff (ρ := ρ) Δ scs (.assign none (.index ae key) e)
      (SM.step fun s => (mk s).bind fun p => (mv p.2).bind fun p' => (upd (get p'.2) p.1 p'.1).map (set p'.2)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨⟨k, s₁⟩, hkv, ⟨v, s₂⟩, hv, a', ha', rfl⟩ := hs'
  obtain ⟨hs₁, htk⟩ := hk L E es s st k s₁ hr hkv
  subst s₁
  obtain ⟨hs₂, -⟩ := he L E es s st v s₂ hr hv
  subst s₂
  simp only [upd] at ha'; split at ha' <;> cases ha'
  rename_i hb
  obtain ⟨m, hl, hd0, -, -, -⟩ := ha L E es s st hr
  have hsize := hd0.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  refine total_assign_indexKE (l := m) hl (Total.mono htk (fun kv st₁ ⟨hkv', _, hr₁, hx₁⟩ => ?_) (fun _ _ h => h.elim))
  subst hkv'
  refine ⟨.ofNat k.toNat, by simp [Enc.enc, propertyKeyP, hkey, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]; rfl, ?_⟩
  obtain ⟨-, hte⟩ := he L E es s st₁ v s hr₁ hv
  refine Total.mono hte (fun w st₂ ⟨hw, _, hr₂, hx₂⟩ => ?_) (fun _ _ h => h.elim)
  subst hw
  obtain ⟨m', hl', hd, -, -, hwr⟩ := ha L E es s st₂ hr₂
  rw [evalP_extends (hx₁.trans hx₂) ae hl] at hl'
  cases hl'
  have hr' := hwr ((get s).set! k.toNat v) (by simpa using hsize)
  rw [map_enc_set] at hr'
  have hbi : k < ((get s).size : Int) := by omega
  exact ⟨_, fun call => run_putV_index hd (by simpa using hsize) (by simpa using hb.2),
    set s ((get s).set! k.toNat v), by simp [SM.step, upd, hb, hbi, hkv, hv], L, hr'⟩

/-- `return e` with `e` an expression with effects whose value the result wraps. -/
theorem simE_return_some [Ret ρ] {α : Type} [Enc α] {e : Expr} {m : σ → Option (α × σ)} (he : SimE Δ scs e m)
    (w : α → ρ) (hg : ∀ s₀ ps (a : α) st, Enc.ok a → Ret.rel s₀ ps (w a) (Enc.enc a) st) :
    Sim Δ scs (.return (some e)) (SM.retWith fun s => (m s).map fun p => (w p.1, p.2)) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ hns
  unfold SM.retWith at hns ⊢
  cases hm : m s with
  | none => simp [hm] at hns
  | some p =>
    obtain ⟨a, s₁⟩ := p
    simp only [hm, Option.map_some]
    exact evalStmt_labeled (evalLabeled_return (Total.mono (he L E es s st a s₁ hr hm)
      (fun v st' ⟨hv, ok, hr'⟩ => ⟨L, scs, rfl, hr', by rw [hv]; exact hg _ _ _ _ ok⟩) (fun _ _ h => h.elim)))

end stmts

end JS.Shallow
