import JS.Types.Metatheory.Facts
import JS.Types.Metatheory.Numbers
import JS.Types.Metatheory.Subtyping

namespace JS.Types

/-- A natural-valued Number denotes an actual natural number, including either signed zero. -/
theorem Number.natural_of_isNatValued {x : Number} (h : Number.isNatValued x = true) :
    ∃ n : Nat, x.toRat? = some (n : Rat) := by
  cases hr : x.toRat? with
  | none => simp [Number.isNatValued, hr] at h
  | some r =>
    simp only [Number.isNatValued, hr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hn := Rat.num_nonneg.mpr h.1.2
    have he : r = (r.num.toNat : Rat) := by
      apply Rat.ext
      · simp only [Rat.num_natCast]; omega
      · simpa using h.1.1
    exact ⟨r.num.toNat, congrArg some he⟩

/-- Natural index values can be installed directly from an observed typed variable binding. -/
theorem IdxValue.of_nat_binding {W : StoreTy} {s : State} {env l : EnvLoc} {x : String}
    {b : Binding} {v : Number} (hb : BindingAt s env x l b) (hv : bindingValue s l x b = some (.number v))
    (ht : ValueHasType W (.number v) .nat) : ∃ n, IdxValue s env (.var x) n := by
  obtain ⟨m, he, hm⟩ := ht
  cases Value.number.inj he
  obtain ⟨n, hn⟩ := Number.natural_of_isNatValued hm
  exact ⟨n, l, b, v, hb, hv, hn⟩

/-- Typed array views refer to arrays whose lengths satisfy the ECMAScript array limit. -/
theorem ValueHasType.array_length {W : StoreTy} {s : State} {loc : Loc} {elem : Ty} {ro : Bool}
    (hs : StoreOK W s) (hv : ValueHasType W (.object loc) (.array elem ro)) :
    ∃ len w, (s.obj? loc).map (·.kind) = some (.array len w) ∧ len < 2^32 := by
  obtain ⟨l, d, he, hw, hview⟩ := hv
  cases Value.object.inj he
  obtain ⟨o, ho, hok⟩ := hs.objs loc d hw
  cases d with
  | record _ => cases ro <;> simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨a, r, ps, rest, res, rfl⟩ := hok.1
    cases ro <;> simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h
  | array _ =>
    obtain ⟨len, hkind, hbound, _⟩ := hok.1
    exact ⟨len, true, by simp [ho, hkind], hbound⟩
  | tuple ts => exact ⟨ts.length, true, by simp [ho, hok.1.1], hok.1.2.1⟩

/-- Array lengths are exactly representable binary64 integers. -/
theorem array_length_toRat {len : Nat} (h : len < 2^32) :
    Number.toRat? (Number.ofNat len) = some (len : Rat) := by
  simpa only [Number.ofNat, Rat.intCast_natCast] using
    Number.toRat?_ofInt (len : Int) (by simp; omega)

theorem bound_of_lessThan {i len : Number} {n size : Nat}
    (hi : i.toRat? = some (n : Rat)) (hl : len.toRat? = some (size : Rat))
    (htest : Number.lessThan i len = some true) : n < size := by
  simp only [Number.lessThan, Number.isNaN_of_toRat? hi, Number.isNaN_of_toRat? hl,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, hi, hl, Option.some.injEq,
    decide_eq_true_eq] at htest
  exact Rat.natCast_lt_natCast.mp htest

theorem positive_length_of_not_zero {len zero : Number} {size : Nat}
    (hl : len.toRat? = some (size : Rat)) (hz : zero.isZero = true)
    (htest : isStrictlyEqual (.number len) (.number zero) = false) : 0 < size := by
  cases size with
  | zero =>
    have hz' : zero.toRat? = some 0 := Number.rat_zero_iff.mpr hz
    simp only [isStrictlyEqual, Number.equal, Number.isNaN_of_toRat? hl,
      Number.isNaN_of_toRat? hz', Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hl, hz'] at htest
    contradiction
  | succ n => omega

/-- A successful numerical bounds test adds the fact used by indexed reads. -/
theorem EnvMatches.boundLt {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {i : Idx} {a : String}
    (hga : (Γ.lookup a).isSome = true) (hgi : ∀ y, i = .var y → (Γ.lookup y).isSome = true)
    {la : EnvLoc} {ba : Binding} {loc : Loc} {size n : Nat} {w : Bool} {iv len : Number}
    (ha : BindingAt s env a la ba) (hv : bindingValue s la a ba = some (.object loc))
    (ho : (s.obj? loc).map (·.kind) = some (.array size w))
    (hi : IdxValue s env i n) (hiv : iv.toRat? = some (n : Rat))
    (hlen : len.toRat? = some (size : Rat)) (htest : Number.lessThan iv len = some true) :
    EnvMatches W s env Γ σ (some (Φ.addBound i a)) :=
  h.addBound hga hgi ⟨la, ba, loc, size, w, n, ha, hv, ho, hi, bound_of_lessThan hiv hlen htest⟩

/-- A nonzero array length establishes the bound for index zero. -/
theorem EnvMatches.lengthNeZero {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {a : String} (hga : (Γ.lookup a).isSome = true)
    {la : EnvLoc} {ba : Binding} {loc : Loc} {size : Nat} {w : Bool} {len zero : Number}
    (ha : BindingAt s env a la ba) (hv : bindingValue s la a ba = some (.object loc))
    (ho : (s.obj? loc).map (·.kind) = some (.array size w))
    (hlen : len.toRat? = some (size : Rat)) (hz : zero.isZero = true)
    (htest : isStrictlyEqual (.number len) (.number zero) = false) :
    EnvMatches W s env Γ σ (some (Φ.addBound (.lit 0) a)) :=
  h.addBound hga (fun _ h => by cases h) ⟨la, ba, loc, size, w, 0, ha, hv, ho, rfl,
    positive_length_of_not_zero hlen hz htest⟩

/-- The true bounds branch adds its fact, and the false branch preserves the entry facts. -/
theorem EnvMatches.boundLt_branches {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {i : Idx} {a : String}
    (hga : (Γ.lookup a).isSome = true) (hgi : ∀ y, i = .var y → (Γ.lookup y).isSome = true)
    {la : EnvLoc} {ba : Binding} {loc : Loc} {size n : Nat} {w pass : Bool} {iv len : Number}
    (ha : BindingAt s env a la ba) (hv : bindingValue s la a ba = some (.object loc))
    (ho : (s.obj? loc).map (·.kind) = some (.array size w))
    (hi : IdxValue s env i n) (hiv : iv.toRat? = some (n : Rat))
    (hlen : len.toRat? = some (size : Rat)) (htest : Number.lessThan iv len = some pass) :
    EnvMatches W s env Γ σ (some (if pass then Φ.addBound i a else Φ)) := by
  cases pass with
  | false => exact h
  | true => exact h.boundLt hga hgi ha hv ho hi hiv hlen htest

/-- An empty length preserves entry facts; a nonempty length establishes the zero-index bound. -/
theorem EnvMatches.lengthZero_branches {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) {a : String} (hga : (Γ.lookup a).isSome = true)
    {la : EnvLoc} {ba : Binding} {loc : Loc} {size : Nat} {w pass : Bool} {len zero : Number}
    (ha : BindingAt s env a la ba) (hv : bindingValue s la a ba = some (.object loc))
    (ho : (s.obj? loc).map (·.kind) = some (.array size w))
    (hlen : len.toRat? = some (size : Rat)) (hz : zero.isZero = true)
    (htest : isStrictlyEqual (.number len) (.number zero) = pass) :
    EnvMatches W s env Γ σ (some (if pass then Φ else Φ.addBound (.lit 0) a)) := by
  cases pass with
  | false => exact h.lengthNeZero hga ha hv ho hlen hz htest
  | true => exact h

/-- The length read used by an array bounds test is exact in every well-typed store. -/
theorem EnvMatches.boundLt_length {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) (hs : StoreOK W s) {i : Idx} {a : String}
    (hga : (Γ.lookup a).isSome = true) (hgi : ∀ y, i = .var y → (Γ.lookup y).isSome = true)
    {la : EnvLoc} {ba : Binding} {loc : Loc} {size n : Nat} {w pass : Bool} {iv : Number}
    {elem : Ty} {ro : Bool} (ht : ValueHasType W (.object loc) (.array elem ro))
    (ha : BindingAt s env a la ba) (hv : bindingValue s la a ba = some (.object loc))
    (ho : (s.obj? loc).map (·.kind) = some (.array size w))
    (hi : IdxValue s env i n) (hiv : iv.toRat? = some (n : Rat))
    (htest : Number.lessThan iv (Number.ofNat size) = some pass) :
    EnvMatches W s env Γ σ (some (if pass then Φ.addBound i a else Φ)) := by
  obtain ⟨len, w', hk, hbound⟩ := ht.array_length hs
  have hh := Option.some.inj (ho.symm.trans hk)
  cases hh
  exact h.boundLt_branches hga hgi ha hv ho hi hiv (array_length_toRat hbound) htest

/-- The empty-length test uses the actual binary64 length in every well-typed store. -/
theorem EnvMatches.lengthZero_length {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : EnvMatches W s env Γ σ (some Φ)) (hs : StoreOK W s) {a : String}
    (hga : (Γ.lookup a).isSome = true) {la : EnvLoc} {ba : Binding} {loc : Loc} {size : Nat} {w pass : Bool} {zero : Number}
    {elem : Ty} {ro : Bool} (ht : ValueHasType W (.object loc) (.array elem ro))
    (ha : BindingAt s env a la ba) (hv : bindingValue s la a ba = some (.object loc))
    (ho : (s.obj? loc).map (·.kind) = some (.array size w)) (hz : zero.isZero = true)
    (htest : isStrictlyEqual (.number (Number.ofNat size)) (.number zero) = pass) :
    EnvMatches W s env Γ σ (some (if pass then Φ else Φ.addBound (.lit 0) a)) := by
  obtain ⟨len, w', hk, hbound⟩ := ht.array_length hs
  have hh := Option.some.inj (ho.symm.trans hk)
  cases hh
  exact h.lengthZero_branches hga ha hv ho (array_length_toRat hbound) hz htest

end JS.Types
