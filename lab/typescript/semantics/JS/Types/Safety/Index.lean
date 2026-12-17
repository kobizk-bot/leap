import JS.Types.Safety.ArrayLit
import JS.Types.Metatheory.NumberKey

/-!
# Index reads

`o[k]` with a Number key converts the key to its string, which is never `length`: an array's own
properties at such a key are elements, and its prototypes have no numeric keys, so the read gives
an element or `undefined`. A natural key within a bounds fact, or a literal position of a tuple,
reads the element itself.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem repr_head (m : Nat) : ∃ c cs, m.repr.toList = c :: cs ∧ c.isDigit = true := by
  rw [Nat.toList_repr]
  cases h : Nat.toDigits 10 m with
  | nil => exact absurd h Nat.toDigits_ne_nil
  | cons c cs =>
    exact ⟨c, cs, rfl, Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (n := m) (by simp [h])⟩

theorem formatDecimal_head (c : Nat) (e : Int) :
    ∃ ch, (Number.formatDecimal c e).toList.head? = some ch ∧ ch.isDigit = true := by
  unfold Number.formatDecimal
  dsimp only
  generalize Number.stripDecimalZeros c e = p
  obtain ⟨n, e'⟩ := p
  dsimp only
  obtain ⟨d, ds, hd, hdig⟩ := repr_head n
  split
  · exact ⟨d, by simp [String.toList_append, hd], hdig⟩
  · split
    · rename_i _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hpos : 0 < ((n.repr.length : Int) + e').toNat := Int.lt_toNat.mpr (by simpa using h.1)
      obtain ⟨p, hp'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      exact ⟨d, by simp [String.toList_append, hd, hp', List.take_succ_cons], hdig⟩
    · split
      · exact ⟨'0', by simp [String.toList_append], by decide⟩
      · split
        · exact ⟨d, by simp [String.toList_append, hd], hdig⟩
        · exact ⟨d, by simp [String.toList_append, hd], hdig⟩

theorem asciiString_head (s : String) :
    (Number.asciiString s).units.head? = s.toList.head?.map fun c => UInt16.ofNat c.toNat := by
  simp only [Number.asciiString]
  cases s.toList <;> rfl

/-- The string of a Number is ASCII starting with `N`, `-`, `I` or a digit. -/
theorem toJSString_head (x : Number) : ∃ s c, x.toJSString = Number.asciiString s ∧
    s.toList.head? = some c ∧ (c = 'N' ∨ c = '-' ∨ c = 'I' ∨ c.isDigit = true) := by
  unfold Number.toJSString
  by_cases h1 : x.isNaN = true
  · simp only [h1, ↓reduceIte]; exact ⟨"NaN", 'N', rfl, rfl, .inl rfl⟩
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : x.isZero = true
  · simp only [h2, ↓reduceIte]; exact ⟨"0", '0', rfl, rfl, .inr (.inr (.inr rfl))⟩
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  by_cases h3 : (!x.isFinite) = true
  · simp only [h3, ↓reduceIte]
    by_cases h4 : x.isNegative = true
    · simp only [h4, ↓reduceIte]; exact ⟨"-Infinity", '-', rfl, rfl, .inr (.inl rfl)⟩
    · simp only [h4, Bool.false_eq_true, ↓reduceIte]; exact ⟨"Infinity", 'I', rfl, rfl, .inr (.inr (.inl rfl))⟩
  simp only [h3, Bool.false_eq_true, ↓reduceIte]
  cases hr : (Number.withSign false x.magnitude).toRat? with
  | none => exact ⟨"NaN", 'N', rfl, rfl, .inl rfl⟩
  | some r =>
    dsimp only
    generalize Number.shortestDecimal _ r (Number.decimalOrder r) 16 = q
    obtain ⟨n, e⟩ := q
    dsimp only
    by_cases h4 : x.isNegative = true
    · simp only [h4, ↓reduceIte]
      exact ⟨_, '-', rfl, by simp [String.toList_append], .inr (.inl rfl)⟩
    · simp only [h4, Bool.false_eq_true, ↓reduceIte, String.empty_append]
      obtain ⟨ch, hch, hdig⟩ := formatDecimal_head n e
      exact ⟨_, ch, rfl, hch, .inr (.inr (.inr hdig))⟩

/-- The string of a Number is not `length`. -/
theorem toJSString_ne_length (x : Number) : x.toJSString ≠ lengthKey := by
  intro h
  obtain ⟨s, c, hs, hc, hcase⟩ := toJSString_head x
  have hl : lengthKey.units.head? = some 108 := by decide
  rw [← h, hs, asciiString_head, hc] at hl
  simp only [Option.map_some, Option.some.injEq] at hl
  have hsmall : c.toNat < 65536 := by
    rcases hcase with rfl | rfl | rfl | hd
    · decide
    · decide
    · decide
    · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
      have : c.toNat ≤ 57 := hd.2
      omega
  have h108 : c.toNat = 108 := by
    have := congrArg UInt16.toNat hl
    rw [UInt16.toNat_ofNat] at this
    simpa [Nat.mod_eq_of_lt hsmall] using this
  rcases hcase with rfl | rfl | rfl | hd
  · simp at h108
  · simp at h108
  · simp at h108
  · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    have : c.toNat ≤ 57 := hd.2
    omega

/-- The string of a Number of a natural value is the natural's decimal string. -/
theorem toJSString_of_nat {x : Number} {n : Nat} (hx : x.toRat? = some (n : Rat)) (hn : n < 2^52) :
    x.toJSString = JSString.ofNat n := by
  cases n with
  | zero =>
    have hz := Number.isZero_of_rat_zero (by simpa using hx)
    have hnan := Number.isNaN_of_toRat? hx
    simp only [Number.toJSString, hnan, hz, Bool.false_eq_true, ↓reduceIte]
    decide
  | succ n =>
    rw [Number.eq_ofNat_of_toRat hx (by omega) (by omega), Number.toJSString_ofNat hn]

section view

variable {W : StoreTy} {s : State}

/-- What reads of an array object see: its elements below its length, and own properties that
are all data properties holding values of the element type, with `Array.prototype` and nothing
unmodelled. -/
structure ArrayView (W : StoreTy) (s : State) (l : Loc) (t : Ty) : Prop where
  obj : ∃ o len w, s.obj? l = some o ∧ o.kind = .array len w ∧ len < 2^32 ∧
    (∀ i < len, ∃ v, o.props.lookup (.ofNat i) = some (.data v true true true) ∧ ValueHasType W v t) ∧
    o.proto = some s.intrinsics.arrayPrototype ∧ o.unmodelled = [] ∧
    ∀ k p, (k, p) ∈ o.props → (∃ i, k = .ofNat i) ∧
      ∃ v w e c, p = .data v w e c ∧ ValueHasType W v t

/-- A value of an array type is an array object whose elements have the element type. -/
theorem ValueHasType.arrayView {σ : List (String × Ty)} {b : Value} {e : Ty} {ro : Bool}
    (hs : StoreOK W s) (hv : ValueHasType W b ((Ty.array e ro).subst σ)) :
    ∃ l, b = .object l ∧ ArrayView W s l (e.subst σ) := by
  rw [Ty.subst_array] at hv
  obtain ⟨l, d, rfl, hd, hview⟩ := hv
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  refine ⟨l, rfl, ?_⟩
  cases d with
  | array t' =>
    have hsub : sub t' (e.subst σ) = true := by
      simp only [ObjTy.view, sub] at hview
      split at hview
      · exact hview
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hview; exact hview.1.2
    obtain ⟨⟨len, hk, hlen, hel⟩, hp, _, hu, hr⟩ := hok
    refine ⟨⟨o, len, true, ho, hk, hlen, fun i hi => ?_, hp, hu, fun k p hkp => ?_⟩⟩
    · obtain ⟨v, hv, ht⟩ := hel i hi
      exact ⟨v, hv, ht.of_subtype hsub⟩
    · obtain ⟨⟨i, hki, _⟩, v, rfl, ht⟩ := hr k p hkp
      exact ⟨⟨i, hki⟩, v, true, true, true, rfl, ht.of_subtype hsub⟩
  | tuple ts =>
    have hall : ∀ t ∈ ts, sub t (e.subst σ) = true := by
      simp only [ObjTy.view] at hview
      cases ro
      · simp [sub] at hview
      · simpa [sub, allSub_iff] using hview
    have hof : ∀ v, ValueHasType W v (Ty.ofMembers ts) → ValueHasType W v (e.subst σ) := by
      intro v hv
      obtain ⟨t, htm, hvt⟩ := (ValueHasType.subst_ofMembers_iff (σ := [])).mp (by simpa using hv)
      exact (by simpa using hvt : ValueHasType W v t).of_subtype (hall t htm)
    obtain ⟨⟨hk, hlen, hel⟩, hp, _, hu, hr⟩ := hok
    refine ⟨⟨o, ts.length, true, ho, hk, hlen, fun i hi => ?_, hp, hu, fun k p hkp => ?_⟩⟩
    · obtain ⟨v, hv, ht⟩ := hel i hi
      exact ⟨v, hv, ht.of_subtype (hall _ (List.getElem_mem hi))⟩
    · obtain ⟨⟨i, hki, _⟩, v, rfl, ht⟩ := hr k p hkp
      exact ⟨⟨i, hki⟩, v, true, true, true, rfl, hof v ht⟩
  | record _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all

theorem run_getMember_number {call : CallFn} {l : Loc} {x : Number} {r : Option Property}
    (hs : StoreOK W s) (h : FindsProp s (.string x.toJSString) l r) :
    run (getMember call (.object l) (.number x)) s = run (propertyValue call r (.object l)) s := by
  simp [getMember, run_bind, Logic.run_toPropertyKey (v := .number x) rfl, getV, getPropOf, objGet,
    run_findProperty hs h]

/-- A numeric key is found on an array as one of its own properties, or nowhere. -/
theorem ArrayView.finds {l : Loc} {t : Ty} (hl : LibraryOK W s) (h : ArrayView W s l t) (x : Number) :
    ∃ r, FindsProp s (.string x.toJSString) l r ∧
      (r = none ∨ ∃ v w e c, r = some (.data v w e c) ∧ ValueHasType W v t) := by
  obtain ⟨o, len, w, ho, hk, _, _, hp, hu, hr⟩ := h.obj
  obtain ⟨ap, hap, happ, hapn⟩ := hl.arrayProto
  obtain ⟨op, hop, hopp, hopn⟩ := hl.objectProto
  have hown : o.ownProperty? (.string x.toJSString) = o.props.lookup (.string x.toJSString) := by
    simp only [Obj.ownProperty?, hk]
    split
    · rename_i h; exact absurd h (by simpa using toJSString_ne_length x)
    · rfl
  cases hl' : o.props.lookup (.string x.toJSString) with
  | some p =>
    obtain ⟨_, v, w', e', c, rfl, hvt⟩ := hr _ p (lookup_mem_beq hl')
    exact ⟨_, .own ho (hown.trans hl'), .inr ⟨v, w', e', c, rfl, hvt⟩⟩
  | none =>
    refine ⟨none, .proto ho (hown.trans hl') (by rw [hu]; rfl) hp
      (.proto hap (hapn x).1 (hapn x).2 happ (.root hop (hopn x).1 (hopn x).2 hopp)), .inl rfl⟩

end view

theorem tupleSub_get : ∀ {ds ts : List Ty} {ro : Bool}, tupleSub ds ts ro = true →
    ds.length = ts.length ∧ ∀ i (h : i < ds.length) (h' : i < ts.length), sub ds[i] ts[i] = true
  | [], [], _, _ => ⟨rfl, fun _ h => by simp at h⟩
  | d :: ds, t :: ts, ro, h => by
    simp only [tupleSub, Bool.and_eq_true] at h
    obtain ⟨hl, hs⟩ := tupleSub_get h.2
    refine ⟨by simp [hl], fun i hi hi' => ?_⟩
    cases i with
    | zero => exact h.1.1
    | succ i => exact hs i (by simpa using hi) (by simpa using hi')
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [tupleSub] at h

section reads

variable {W : StoreTy} {s : State}

/-- A value of a tuple type is an array object whose elements have the type of its members. -/
theorem ValueHasType.tupleView {σ : List (String × Ty)} {b : Value} {ts : List Ty} {ro : Bool}
    (hs : StoreOK W s) (hv : ValueHasType W b ((Ty.tuple ts ro).subst σ)) :
    ∃ l, b = .object l ∧ ArrayView W s l ((Ty.ofMembers ts).subst σ) := by
  rw [Ty.subst_tuple] at hv
  obtain ⟨l, d, rfl, hd, hview⟩ := hv
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  refine ⟨l, rfl, ?_⟩
  cases d with
  | tuple ds =>
    simp only [ObjTy.view, sub, Bool.and_eq_true, Bool.not_eq_true'] at hview
    obtain ⟨hlen, hsub⟩ := tupleSub_get hview.2
    have hmem : ∀ i (hi : i < ds.length) v, ValueHasType W v ds[i] →
        ValueHasType W v ((Ty.ofMembers ts).subst σ) := by
      intro i hi v hv
      have hi' : i < ts.length := by rw [← List.length_map (f := (·.subst σ)), ← hlen]; exact hi
      have := hsub i hi (by simpa using hi')
      simp only [List.getElem_map] at this
      exact ValueHasType.subst_ofMembers_iff.mpr ⟨ts[i], List.getElem_mem hi', hv.of_subtype this⟩
    obtain ⟨⟨hk, hdl, hel⟩, hp, _, hu, hr⟩ := hok
    refine ⟨⟨o, ds.length, true, ho, hk, hdl, fun i hi => ?_, hp, hu, fun k p hkp => ?_⟩⟩
    · obtain ⟨v, hv, ht⟩ := hel i hi
      exact ⟨v, hv, hmem i hi v ht⟩
    · obtain ⟨⟨j, hkj, _⟩, v, rfl, ht⟩ := hr k p hkp
      obtain ⟨t, htm, hvt⟩ := ValueHasType.ofMembers_iff.mp ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem htm
      exact ⟨⟨j, hkj⟩, v, true, true, true, rfl, hmem i hi v hvt⟩
  | array t' => simp [ObjTy.view, sub] at hview
  | record _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all

/-- A Number key read from a value of an array type: an element or `undefined`. -/
theorem array_read {σ : List (String × Ty)} {b : Value} {e : Ty} {ro : Bool} {x : Number}
    {call : CallFn} (hs : StoreOK W s) (hl : LibraryOK W s) (hv : ValueHasType W b ((Ty.array e ro).subst σ)) :
    ∃ v, run (getMember call b (.number x)) s = (.ok v, s) ∧ v.Valid s ∧
      ValueHasType W v ((Ty.join e .undefined).subst σ) := by
  obtain ⟨l, rfl, hview⟩ := hv.arrayView hs
  obtain ⟨r, hr, hr'⟩ := hview.finds hl x
  rw [run_getMember_number hs hr]
  rcases hr' with rfl | ⟨v, w, e', c, rfl, hvt⟩
  · exact ⟨.undefined, run_propertyValue_none, trivial,
      ValueHasType.subst_join_iff.mpr (.inr (by simp [ValueHasType]))⟩
  · exact ⟨v, run_propertyValue_data, hr.valid hs.cells rfl, ValueHasType.subst_join_iff.mpr (.inl hvt)⟩

/-- A Number key read from a string: a code unit or `undefined`. -/
theorem string_read {str : JSString} {x : Number} {call : CallFn} (hs : StoreOK W s) (hl : LibraryOK W s) :
    ∃ v, run (getMember call (.string str) (.number x)) s = (.ok v, s) ∧ v.Valid s ∧
      ValueHasType W v (Ty.join .string .undefined) := by
  obtain ⟨sp, hsp, hspp, hspn⟩ := hl.stringProto
  obtain ⟨op, hop, hopp, hopn⟩ := hl.objectProto
  have hfind : FindsProp s (.string x.toJSString) s.intrinsics.stringPrototype none :=
    .proto hsp (hspn x).1 (hspn x).2 hspp (.root hop (hopn x).1 (hopn x).2 hopp)
  have hjoin : ∀ v, (ValueHasType W v .string ∨ ValueHasType W v .undefined) →
      ValueHasType W v (Ty.join .string .undefined) := fun v h => by
    simpa using (ValueHasType.subst_join_iff (σ := []) (s := .string) (t := .undefined)).mpr (by simpa using h)
  have hk : (PropertyKey.string x.toJSString = .string lengthKey) = False := by
    simp only [PropertyKey.string.injEq, eq_iff_iff, iff_false]
    exact toJSString_ne_length x
  simp only [getMember, getV, getPropOf, findPrimitiveProperty?, primitiveOwnProperty?, primitivePrototype,
    Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, Logic.run_toPropertyKey (v := .number x) rfl]
  dsimp only
  cases hc : ((PropertyKey.string x.toJSString).isArrayIndex?.bind str.codeUnitAt?) with
  | some c =>
    simp only [hk, ↓reduceIte, Option.map_some, run_bind, run_pure]
    exact ⟨_, rfl, trivial, hjoin _ (.inl ⟨_, rfl⟩)⟩
  | none =>
    simp only [hk, ↓reduceIte, Option.map_none, run_bind, JS.intrinsics, Logic.run_get, run_pure]
    rw [run_findProperty hs hfind]
    exact ⟨_, run_propertyValue_none, trivial, hjoin _ (.inr rfl)⟩

/-- A natural key below a tuple's length read from a value of the tuple type: its element. -/
theorem tuple_read {σ : List (String × Ty)} {b : Value} {ts : List Ty} {ro : Bool} {m : Number} {i : Nat}
    {call : CallFn} (hs : StoreOK W s) (hv : ValueHasType W b ((Ty.tuple ts ro).subst σ))
    (hm : m.toRat? = some (i : Rat)) (hi : i < ts.length) :
    ∃ v, run (getMember call b (.number m)) s = (.ok v, s) ∧ v.Valid s ∧
      ValueHasType W v ((ts[i]'hi).subst σ) := by
  rw [Ty.subst_tuple] at hv
  obtain ⟨l, d, rfl, hd, hview⟩ := hv
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  cases d with
  | tuple ds =>
    simp only [ObjTy.view, sub, Bool.and_eq_true, Bool.not_eq_true'] at hview
    obtain ⟨hlen, hsub⟩ := tupleSub_get hview.2
    obtain ⟨⟨hk, hdl, hel⟩, _⟩ := hok
    have hi' : i < ds.length := by rw [hlen]; simpa using hi
    obtain ⟨v, hlook, hvt⟩ := hel i hi'
    have hkey : m.toJSString = JSString.ofNat i := toJSString_of_nat hm (by omega)
    have hown : o.ownProperty? (.string m.toJSString) = some (.data v true true true) := by
      simp only [Obj.ownProperty?, hk]
      split
      · rename_i h; exact absurd h (by simpa using toJSString_ne_length m)
      · rw [hkey]; exact hlook
    have hfind : FindsProp s (.string m.toJSString) l (some (.data v true true true)) := .own ho hown
    rw [run_getMember_number hs hfind]
    refine ⟨v, run_propertyValue_data, hfind.valid hs.cells rfl, ?_⟩
    have := hsub i hi' (by simpa using hi)
    simp only [List.getElem_map] at this
    exact hvt.of_subtype this
  | array t' => simp [ObjTy.view, sub] at hview
  | record _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all

end reads

theorem Lit.toNat?_rat {l : Lit} {i : Nat} (h : l.toNat? = some i) :
    ∃ n, l = .num n ∧ n.toRat? = some (i : Rat) := by
  cases l with
  | num n =>
    simp only [Lit.toNat?] at h
    split at h
    · rename_i hnat
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨i', hi'⟩ := Number.natural_of_isNatValued hnat
      rw [hr] at hi'
      cases hi'
      exact ⟨n, rfl, by rw [hr]; simp⟩
    · cases h
  | _ => simp [Lit.toNat?] at h

section index

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {st : State} {env : EnvLoc}

/-- `o[k]`: an element of an array or `undefined`, a tuple's element at a literal position, or a
code unit of a string or `undefined`. -/
theorem safe_index {P : Expr → Prop} {j : Nat} (ih : ExprSafe P j) {o k : Expr} (hPo : P o) (hPk : P k)
    {s u τ : Ty} {ot of kt kf : Fl} (hdo : HasType Γ (some Φ) o s ot of)
    (hdk : HasType Γ (Fl.val ot of) k u kt kf) (hτ : indexTy s u = some τ)
    (hc : Γ.Covers (Expr.index o k).summary) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.index o k).summary [] (ExprR env Γ σ τ (Fl.val kt kf) (Fl.val kt kf))
      (run (evalExpr (j + 1) env (.index o k)) st) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := k.summary) ht.store ht.env (ih hPo hdo hc.left ht)
    (fun W₁ b s₁ hst ⟨hbv, hbt, hbf⟩ => ?_) (fun _ h => h) (fun h => h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hbf.val hst.ok).some_of
  rw [heq] at hdk
  have ht₁ := ht.next hst hf₁
  refine Out.bind_into (sm₂ := {}) ht₁.store ht₁.env (ih hPk hdk hc.right ht₁)
    (fun W₂ kv s₂ hst₂ ⟨hkv, hkt, hkf⟩ => ?_) (by simp) (by simp)
  have hs₂ := hst₂.ok
  have hl₂ := ht₁.library.step hst₂
  have hbt₂ := ValueHasType.mono hst₂.ext _ hbt
  have hfl := hkf.val hs₂
  suffices hread : ∃ v, run (getMember (callFunction j) b kv) s₂ = (.ok v, s₂) ∧ v.Valid s₂ ∧
      ValueHasType W₂ v (τ.subst σ) by
    obtain ⟨v, hrun, hvv, hvt⟩ := hread
    rw [hrun]
    exact ⟨W₂, Step.refl hs₂ env {} [], hvv, hvt, by simp only [ite_self]; exact hfl⟩
  cases s with
  | array e ro =>
    simp only [indexTy, Option.ite_none_right_eq_some, Option.some.injEq] at hτ
    obtain ⟨hu, rfl⟩ := hτ
    obtain ⟨x, rfl⟩ := hkt.number_of_sub hu
    exact array_read hs₂ hl₂ hbt₂
  | tuple ts ro =>
    simp only [indexTy] at hτ
    cases u with
    | lit l =>
      simp only [Option.bind_eq_some_iff] at hτ
      obtain ⟨i, hi, hti⟩ := hτ
      obtain ⟨n, rfl, hn⟩ := Lit.toNat?_rat hi
      obtain ⟨m, rfl, hmn⟩ : ∃ m, kv = .number m ∧ Number.equal m n = true := by
        simpa [ValueHasType] using hkt
      have hm : m.toRat? = some (i : Rat) := by rw [Number.equal_rat hmn, hn]
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hti
      exact tuple_read hs₂ hbt₂ hm hlt
    | _ => simp at hτ
  | string =>
    simp only [indexTy, Option.ite_none_right_eq_some, Option.some.injEq] at hτ
    obtain ⟨hu, rfl⟩ := hτ
    obtain ⟨x, rfl⟩ := hkt.number_of_sub hu
    obtain ⟨str, rfl⟩ : ∃ str, b = .string str := by simpa [ValueHasType] using hbt₂
    obtain ⟨v, hrun, hvv, hvt⟩ := string_read (x := x) (str := str) (call := callFunction j) hs₂ hl₂
    exact ⟨v, hrun, hvv, ValueHasType.subst_join_iff.mpr (by simpa [Ty.subst] using (ValueHasType.subst_join_iff (σ := [])).mp (by simpa using hvt))⟩
  | lit l =>
    cases l with
    | str str0 =>
      simp only [indexTy, Option.ite_none_right_eq_some, Option.some.injEq] at hτ
      obtain ⟨hu, rfl⟩ := hτ
      obtain ⟨x, rfl⟩ := hkt.number_of_sub hu
      have : b = .string str0 := by simpa [ValueHasType] using hbt₂
      subst this
      obtain ⟨v, hrun, hvv, hvt⟩ := string_read (x := x) (str := str0) (call := callFunction j) hs₂ hl₂
      exact ⟨v, hrun, hvv, ValueHasType.subst_join_iff.mpr (by simpa [Ty.subst] using (ValueHasType.subst_join_iff (σ := [])).mp (by simpa using hvt))⟩
    | _ => simp [indexTy] at hτ
  | _ => simp [indexTy] at hτ

/-- A bounds fact of the flow: the variable holds an array, and the index denotes a natural
below its length. -/
theorem FlowOK.hasBound {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Φ : Flow} {I : Idx} {a : String} (hf : FlowOK W s env Γ σ Φ) (h : Φ.hasBound I a = true) :
    ∃ la ba loc len w n, BindingAt s env a la ba ∧ bindingValue s la a ba = some (.object loc) ∧
      (s.obj? loc).map (·.kind) = some (.array len w) ∧ IdxValue s env I n ∧ n < len := by
  cases I with
  | var y =>
    simp only [Flow.hasBound, List.contains_iff_mem] at h
    exact (hf.bounds _ _ h).2.2
  | lit n =>
    simp only [Flow.hasBound, List.any_eq_true] at h
    obtain ⟨⟨i, b⟩, hm, hb⟩ := h
    cases i with
    | lit m =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
      obtain ⟨rfl, hnm⟩ := hb
      obtain ⟨la, ba, loc, len, w, n', hba, hv, hk, hidx, hlt⟩ := (hf.bounds _ _ hm).2.2
      simp only [IdxValue] at hidx
      subst hidx
      exact ⟨la, ba, loc, len, w, n, hba, hv, hk, rfl, by omega⟩
    | var _ => simp at hb

/-- A natural key below an array's length read from the array: its element. -/
theorem ArrayView.read {W : StoreTy} {s : State} {l : Loc} {t : Ty} {len : Nat} {w : Bool}
    {x : Number} {n : Nat} {call : CallFn} (hs : StoreOK W s) (h : ArrayView W s l t)
    (hk : (s.obj? l).map (·.kind) = some (.array len w)) (hx : x.toRat? = some (n : Rat)) (hn : n < len) :
    ∃ v, run (getMember call (.object l) (.number x)) s = (.ok v, s) ∧ v.Valid s ∧ ValueHasType W v t := by
  obtain ⟨o, len', w', ho, hk', hlen, hel, _⟩ := h.obj
  rw [ho, Option.map_some, hk', Option.some.injEq, ObjKind.array.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  obtain ⟨v, hlook, hvt⟩ := hel n hn
  have hown : o.ownProperty? (.string x.toJSString) = some (.data v true true true) := by
    simp only [Obj.ownProperty?, hk']
    split
    · rename_i h; exact absurd h (by simpa using toJSString_ne_length x)
    · rw [toJSString_of_nat hx (by omega)]; exact hlook
  have hfind : FindsProp s (.string x.toJSString) l (some (.data v true true true)) := .own ho hown
  rw [run_getMember_number hs hfind]
  exact ⟨v, run_propertyValue_data, hfind.valid hs.cells rfl, hvt⟩

/-- `a[i]` with a bounds fact `i < a.length`: an element of the array. -/
theorem safe_elem {j : Nat} {a : String} {k : Expr} {I : Idx} {τ : Ty} {ro : Bool}
    (hI : idxOf? k = some I) (hτ : Φ.typeOf Γ a = some (.array τ ro))
    (hb : Φ.hasBound I a = true) (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.index (.ident a) k).summary [] (ExprR env Γ σ τ (some Φ) (some Φ))
      (run (evalExpr (j + 1) env (.index (.ident a) k)) st) := by
  simp only [evalExpr]
  cases j with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ j =>
    obtain ⟨la, ba, loc, len, w, n, hba, hv, hk, hidx, hlt⟩ := ht.flow.hasBound hb
    obtain ⟨vt, hvt⟩ := ht.flow.typeOf_lookup hτ
    have hf : EnvMatches W st env Γ σ (some Φ) := ht.flow
    have hty := hf.current_value hvt hτ hba hv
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
    obtain ⟨v, hrun, hvv, hvt'⟩ := hview.read (call := callFunction (j + 1)) ht.store hk hx hlt
    rw [run_bind, evalExpr_ident, run_getBinding_some ht.store hba hv]
    dsimp only
    rw [run_bind, hrk]
    dsimp only
    rw [hrun]
    exact ⟨W, Step.refl ht.store env _ [], hvv, hvt', by simp only [ite_self]; exact ht.flow⟩

end index

end JS.Types
