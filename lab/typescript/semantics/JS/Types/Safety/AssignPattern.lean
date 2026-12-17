import JS.Types.Safety.Destructure
import JS.Types.Safety.Assign
import JS.Types.Safety.Props
import JS.Types.Safety.PlaceAssign
import JS.Types.Safety.Typed

/-!
# Assignment patterns

A destructuring assignment `[a, b] = e` or `({x, y: z} = e)` of the fragment assigns the value of
`e`, of the type the judgment assigns it at, to its targets: a variable is written; a property or
element place has its reference evaluated before the value is taken from the source, and the value
is written through it, an element still in bounds because arrays do not shrink; a default is
evaluated when the value is `undefined`; an array pattern iterates its source, an array, tuple or
string, assigning each element to its target, skipping holes, and its rest target a new array of
the remaining elements; an object pattern assigns the properties it names.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

/-- A value of a type that is not `undefined` has the type without `undefined`. -/
theorem ValueHasType.subst_defined {W : StoreTy} {v : Value} {σ : List (String × Ty)} {τ : Ty}
    (hv : ValueHasType W v (τ.subst σ)) (hu : v ≠ .undefined) : ValueHasType W v (τ.defined.subst σ) := by
  obtain ⟨m, hm, hvm⟩ := (ValueHasType.subst_members_iff W v σ τ).mp hv
  refine ValueHasType.subst_ofMembers_iff.mpr ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, hvm⟩
  cases m <;> simp_all [ValueHasType]



/-- The value has at least `n` elements if the type is an array type. -/
def MinLen (s : State) (τ : Ty) (v : Value) (n : Nat) : Prop :=
  ∀ t ro l o len w, τ = .array t ro → v = .object l → s.obj? l = some o → o.kind = .array len w → n ≤ len

theorem MinLen.zero {s : State} {τ : Ty} {v : Value} : MinLen s τ v 0 := fun _ _ _ _ _ _ _ _ _ _ => Nat.zero_le _


/-- An outcome after a step from `s` to `s₁` is one from `s`. -/
theorem Out.after_step {α : Type} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} {R : StoreTy → α → State → Prop} {o : Except Abort α × State} (hs : StoreOK W s)
    (henv : ∃ e, s.env? env = some e) (h₁ : Step W s W₁ s₁ env {} inits) (h : Out W₁ s₁ env sm inits R o) :
    Out W s env sm inits R o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v =>
      obtain ⟨W₂, hst, hv⟩ := h
      exact ⟨W₂, (Step.trans hs henv h₁ hst).mono (fun _ h => by simpa using h) (fun h => by simpa using h)
        (fun _ h => h), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W₂, hst, hr⟩ := h
    exact ⟨W₂, (Step.trans hs henv h₁ hst).mono (fun _ h => by simpa using h) (fun h => by simpa using h)
      (fun _ h => h), hr⟩


/-- Reading a property of an object type from a value of the type with GetV. -/
theorem readField_getV {call : CallFn} {σ : List (String × Ty)} {W : StoreTy} {s : State} {v : Value} {so τ : Ty} {name : String}
    (hs : StoreOK W s) (hv : ValueHasType W v (so.subst σ)) (hm : so.readField name = some τ) :
    ∃ u, run (getV call v (.string (ofString name))) s = (.ok u, s) ∧ u.Valid s ∧ ValueHasType W u (τ.subst σ) := by
  obtain ⟨u, hr, hu, hut⟩ := readField_read (call := call) hs hv hm
  have hobj : ∃ loc, v = .object loc := by
    unfold Ty.readField at hm
    dsimp only at hm
    split at hm
    · cases hm
    obtain ⟨xs, hxs, _⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨m, hmem, hvm⟩ := (ValueHasType.subst_members_iff W v σ so).mp hv
    obtain ⟨y, hy, _⟩ := List.mapM_option_mem hxs m hmem
    obtain ⟨⟨mode, ft⟩, hfield, _⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨loc, _, _, rfl, _⟩ := hvm.record_finds hs hfield
    exact ⟨loc, rfl⟩
  obtain ⟨loc, rfl⟩ := hobj
  refine ⟨u, ?_, hu, hut⟩
  rw [← hr]
  simp [getMember, run_bind, run_toPropertyKey_string]

theorem keyName_key {k : JSString} {n : String} (h : keyName k = some n) :
    (k : PropertyKey) = .string (ofString n) := by
  unfold keyName at h
  split at h
  · rename_i he; cases h; rw [he]
  · cases h


/-! ## Places -/

/-- A reference to a place that takes values of type `w`: a mutable property of a record, an element
of an array below its length, or an element of a mutable tuple. -/
def PlaceRef (W : StoreTy) (s : State) (σ : List (String × Ty)) (w : Ty) : Ref → Prop
  | .prop b k b' => b' = b ∧
    ((∃ fs name, ValueHasType W b ((Ty.object fs).subst σ) ∧ (Ty.object fs).writeField name = some w ∧
        k = .string (ofString name)) ∨
     (∃ (loc : Loc) (x : Number) (n len : Nat) (wb : Bool), b = .object loc ∧ ValueHasType W b ((Ty.array w false).subst σ) ∧
        (s.obj? loc).map (·.kind) = some (.array len wb) ∧ x.toRat? = some (n : Rat) ∧ n < len ∧ k = .number x) ∨
     (∃ (ts : List Ty) (x : Number) (i : Nat), ∃ hi : i < ts.length, ValueHasType W b ((Ty.tuple ts false).subst σ) ∧ x.toRat? = some (i : Rat) ∧
        ts[i] = w ∧ k = .number x))
  | _ => False

section places

variable {W : StoreTy} {s : State} {σ : List (String × Ty)} {w : Ty} {r : Ref}

theorem PlaceRef.after {W' : StoreTy} {s' : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    (h : PlaceRef W s σ w r) (hst : Step W s W' s' env sm inits) : PlaceRef W' s' σ w r := by
  cases r with
  | prop b k b' =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, ?_⟩
    rcases h with ⟨fs, name, hb, hw, hk⟩ | ⟨loc, x, n, len, wb, hb, hbt, hk, hx, hn, hkx⟩ |
        ⟨ts, x, i, hi, hb, hx, hts, hk⟩
    · exact .inl ⟨fs, name, ValueHasType.mono hst.ext _ hb, hw, hk⟩
    · obtain ⟨len', wb', hk', hle⟩ := hst.preserves.lengths loc len wb hk
      exact .inr (.inl ⟨loc, x, n, len', wb', hb, ValueHasType.mono hst.ext _ hbt, hk', hx, by omega, hkx⟩)
    · exact .inr (.inr ⟨ts, x, i, hi, ValueHasType.mono hst.ext _ hb, hx, hts, hk⟩)
  | _ => exact h.elim

theorem PlaceRef.kept {s' : State} (h : PlaceRef W s σ w r) (hk : ArraysKept s s') : PlaceRef W s' σ w r := by
  cases r with
  | prop b k b' =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, ?_⟩
    rcases h with h | ⟨loc, x, n, len, wb, hb, hbt, hkd, hx, hn, hkx⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨loc, x, n, len, wb, hb, hbt, hk loc len wb hkd, hx, hn, hkx⟩)
    · exact .inr (.inr h)
  | _ => exact h.elim

/-- Writing a value of the place's type through the reference: a step that keeps every flow fact. -/
theorem PlaceRef.put {j : Nat} {env : EnvLoc} {v : Value} (h : PlaceRef W s σ w r) (hs : StoreOK W s)
    (hl : LibraryOK W s) (hv : ValueHasType W v (w.subst σ)) (hvv : v.Valid s) :
    ∃ s', run (putRef (j + 1) env r v) s = (.ok (), s') ∧ (∀ sm inits, Step W s W s' env sm inits) ∧
      (∀ Γ σ' Φ, FlowOK W s env Γ σ' Φ → FlowOK W s' env Γ σ' Φ) := by
  cases r with
  | prop b k b' =>
    obtain ⟨rfl, h⟩ := h
    rcases h with ⟨fs, name, hb, hw, rfl⟩ | ⟨loc, x, n, len, wb, rfl, hbt, hk, hx, hn, rfl⟩ |
        ⟨ts, x, i, hi, hb, hx, hts, rfl⟩
    · exact put_field hs hl hb hw hv hvv
    · exact put_element hs hl hbt hk hx hn hv hvv
    · subst hts; exact put_tuple hs hl hb hx hi hv hvv
  | _ => exact h.elim

end places

/-- A place's reference: a reference of its type, after the evaluation of its object and index. -/
theorem safe_placeRef {j : Nat} (ihe : ExprSafe FragmentExpr j) {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}
    {e : Expr} {pl : Place} {r w : Ty} {Ψ : Flow} {Φ₁ : Fl} {W : StoreTy} {s : State}
    (hfr : e.targetInFragment = true) (hp : HasPlace Γ (some Ψ) e pl r w Φ₁) (hnv : ∀ x, pl ≠ .var x)
    (hc : Γ.Covers e.targetSummary) (ht : Typed W s env Γ σ Ψ) :
    Out W s env e.targetSummary [] (fun W' ref s' => PlaceRef W' s' σ w ref ∧ EnvMatches W' s' env Γ σ Φ₁)
      (run (evalRef (j + 1) env e) s) := by
  cases hp with
  | var => exact absurd rfl (hnv _)
  | prop ho hw _ =>
    rename_i o so t f name _
    simp only [Expr.targetInFragment] at hfr
    have hsum : (Expr.member o name).targetSummary = o.summary := by simp [Expr.targetSummary, Expr.summary]
    rw [hsum] at hc ⊢
    simp only [evalRef]
    refine (Out.bind (sm₂ := {}) ht.store ht.env (ihe hfr ho hc ht) (fun W₁ b s₁ hst ⟨_, hbt, hbf⟩ => ?_)).mono
      (fun _ h => by simpa using h) (fun h => by simpa using h) (fun _ h => h) (fun _ _ _ _ h => h)
    cases so with
    | object fs => exact Out.pure hst.ok ⟨⟨rfl, .inl ⟨fs, name, hbt, hw, rfl⟩⟩, hbf.val hst.ok⟩
    | _ => simp [Ty.writeField, Ty.field?] at hw
  | elem hI hu hτ hk hb =>
    rename_i k' I sk tk fk a
    cases j with
    | zero => simp only [evalRef, run_bind, run_evalExpr_zero]; trivial
    | succ j =>
    obtain ⟨la, ba, loc, len, wb, n, hba, hv, hkd, hidx, hlt⟩ := ht.flow.hasBound hb
    obtain ⟨vt', hvt'⟩ := ht.flow.typeOf_lookup hτ
    have hf : EnvMatches W s env Γ σ (some Ψ) := ht.flow
    have hty := hf.current_value hvt' hτ hba hv
    have hkey : ∃ x, run (evalExpr (j + 1) env k') s = (.ok (.number x), s) ∧ x.toRat? = some (n : Rat) := by
      cases k' with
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
    simp only [evalRef, run_bind]
    rw [evalExpr_ident, run_getBinding_some ht.store hba hv]
    dsimp only
    rw [hrk]
    dsimp only
    rw [run_pure]
    exact ⟨W, Step.refl ht.store _ _ _,
      ⟨rfl, .inr (.inl ⟨loc, x, n, len, wb, rfl, hty, hkd, hx, hlt, rfl⟩)⟩, hf⟩
  | tupleElem ho hl hi hts =>
    rename_i o ts t f n l i
    simp only [Expr.targetInFragment, Bool.and_eq_true] at hfr
    obtain ⟨i', hii, hx⟩ := idxOf?_num (m := n) (I := .lit i) (by simp [idxOf?, hl, hi])
    cases hii
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hts
    have hsum : (Expr.index o (.num n)).targetSummary = o.summary ++ (Expr.num n).summary := by
      simp [Expr.targetSummary, Expr.summary]
    rw [hsum] at hc ⊢
    cases j with
    | zero => simp only [evalRef, run_bind, run_evalExpr_zero]; trivial
    | succ j =>
    simp only [evalRef]
    refine (Out.bind ht.store ht.env (ihe hfr.1 ho hc.left ht) (fun W₁ b s₁ hst ⟨_, hbt, hbf⟩ => ?_)).mono
      (fun _ h => h) (fun h => h) (fun _ h => h) (fun _ _ _ _ h => h)
    rw [show run (do let kv ← evalExpr (j + 1) env (.num n); pure (Ref.prop b kv b)) s₁ =
      (.ok (.prop b (.number n) b), s₁) by simp [evalExpr, run_pure]]
    exact ⟨W₁, Step.refl hst.ok _ _ _, ⟨rfl, .inr (.inr ⟨ts, n, i, hlt, hbt, hx, rfl, rfl⟩)⟩, hbf.val hst.ok⟩

/-! ## Targets -/

/-- The reference a target of the fragment other than a place gets before its value: a variable's
binding. -/
def targetRef : Expr → Option Ref
  | .ident x => some (.binding x)
  | _ => none

/-- The default of an element whose value is `undefined`, named after a variable target. -/
def defaultValue (k : Nat) (env : EnvLoc) (t d : Expr) : M Value :=
  match t with
  | .ident name => evalNamed k env d (ofString name)
  | _ => evalExpr k env d

/-- The write that ends an element's assignment: PutValue on the variable, or the nested pattern. -/
def writeTarget (k : Nat) (env : EnvLoc) (t : Expr) (v : Value) : M Unit :=
  match targetRef t with
  | some r => putRef k env r v
  | none => destructure k env t v

theorem splitDefault_target {e : Expr} (h : e.targetInFragment = true) : e.splitDefault = (e, none) := by
  cases e <;> simp_all [Expr.targetInFragment, Expr.splitDefault]

theorem elemTargetSummary_target {e : Expr} (h : e.targetInFragment = true) :
    e.elemTargetSummary = e.targetSummary := by
  cases e with
  | assign op => cases op <;> simp_all [Expr.targetInFragment]
  | _ => simp [Expr.elemTargetSummary]

theorem splitDefault_cases (e : Expr) :
    e.splitDefault = (e, none) ∨ ∃ t d, e = .assign none t d ∧ e.splitDefault = (t, some d) := by
  cases e with
  | assign op t d => cases op <;> simp [Expr.splitDefault]
  | _ => simp [Expr.splitDefault]

theorem elemTarget_split {e : Expr} (h : e.elemTargetInFragment = true) : e.splitDefault.1.targetInFragment = true := by
  cases e with
  | assign op t d => cases op <;> simp_all [Expr.elemTargetInFragment, Expr.splitDefault]
  | _ => simp_all [Expr.elemTargetInFragment, Expr.splitDefault, Expr.targetInFragment]

theorem HasPlace.isPlace {Γ : Ctx} {Φ Φ' : Fl} {e : Expr} {pl : Place} {r w : Ty} (h : HasPlace Γ Φ e pl r w Φ')
    (hnv : ∀ x, pl ≠ .var x) : e.isPlace = true := by
  cases h with
  | var => exact absurd rfl (hnv _)
  | _ => rfl

theorem Expr.isPlace_pattern {t : Expr} (h : t.isPattern = true) : t.isPlace = false := by
  cases t <;> simp_all [Expr.isPattern, Expr.isPlace]

theorem Expr.isPattern_of_isPlace {t : Expr} (h : t.isPlace = true) : t.isPattern = false := by
  cases t <;> simp_all [Expr.isPattern, Expr.isPlace]

theorem defaultValue_place {k : Nat} {env : EnvLoc} {t d : Expr} (h : t.isPlace = true) :
    defaultValue k env t d = evalExpr k env d := by
  cases t <;> simp_all [Expr.isPlace, defaultValue]

theorem run_targetRef {k : Nat} {env : EnvLoc} {t : Expr} {s : State} (h : t.targetInFragment = true)
    (hp : t.isPlace = false) :
    run (if t.isPattern then pure none else some <$> evalRef (k + 1) env t) s = (.ok (targetRef t), s) := by
  cases t <;> simp_all [Expr.targetInFragment, Expr.isPattern, Expr.isPlace, targetRef, evalRef_ident, run_pure]

theorem run_targetRef_zero {env : EnvLoc} {t : Expr} {call : CallFn} {r : IteratorRecord} {d : Bool}
    {s : State} (h : t.targetInFragment = true) :
    run (closeUnlessDone call r d (if t.isPattern then pure none else some <$> evalRef 0 env t)) s =
      (.ok (targetRef t), s) ∨
    run (closeUnlessDone call r d (if t.isPattern then pure none else some <$> evalRef 0 env t)) s =
      (.error .outOfFuel, s) := by
  cases t <;> simp_all [Expr.targetInFragment, Expr.isPattern, targetRef]
  all_goals first
    | exact .inl (run_closeUnlessDone_ok (by simp [run_pure]))
    | exact .inr (run_closeUnlessDone_fuel (by simp [evalRef, run_throw]))

/-- What an element's reference, evaluated before its value, leaves for the write after the flow
`Ψ`: for a variable or a nested pattern, its reference and the element's assignment; for a place,
a reference of a type the value, or its default, is a subtype of. -/
def ElemRef (W : StoreTy) (s : State) (σ : List (String × Ty)) (Γ : Ctx) (e : Expr) (τ : Ty) (Ψ : Flow)
    (Φ' : Fl) (lRef : Option Ref) : Prop :=
  (e.splitDefault.1.isPlace = false ∧ lRef = targetRef e.splitDefault.1 ∧ AssignsElem Γ (some Ψ) e τ Φ') ∨
  (∃ r w, e.splitDefault.1.isPlace = true ∧ lRef = some r ∧ PlaceRef W s σ w r ∧
    ((e.splitDefault.2 = none ∧ sub τ w = true ∧ Φ' = some Ψ) ∨
     (∃ d δ t f, e.splitDefault.2 = some d ∧ HasType Γ (some Ψ) d δ t f ∧ sub (Ty.join τ.defined δ) w = true ∧
       Φ' = Fl.join (some Ψ) (Fl.val t f))))

section targets

variable {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc} {Φ' : Fl}

theorem ElemRef.after {W W' : StoreTy} {s s' : State} {sm : Summary} {inits : List String} {e : Expr} {τ : Ty}
    {Ψ : Flow} {lRef : Option Ref} (h : ElemRef W s σ Γ e τ Ψ Φ' lRef) (hst : Step W s W' s' env sm inits) :
    ElemRef W' s' σ Γ e τ Ψ Φ' lRef := by
  rcases h with h | ⟨r, w, hp, hr, hpr, hw⟩
  · exact .inl h
  · exact .inr ⟨r, w, hp, hr, hpr.after hst, hw⟩

theorem ElemRef.kept {W : StoreTy} {s s' : State} {e : Expr} {τ : Ty} {Ψ : Flow} {lRef : Option Ref}
    (h : ElemRef W s σ Γ e τ Ψ Φ' lRef) (hk : ArraysKept s s') : ElemRef W s' σ Γ e τ Ψ Φ' lRef := by
  rcases h with h | ⟨r, w, hp, hr, hpr, hw⟩
  · exact .inl h
  · exact .inr ⟨r, w, hp, hr, hpr.kept hk, hw⟩

/-- An element's reference, evaluated before its value. -/
theorem safe_elemRef {j : Nat} (ihe : ExprSafe FragmentExpr j) {e : Expr} {τ : Ty} {Ψ : Flow} {W : StoreTy}
    {s : State} (hfr : e.elemTargetInFragment = true) (ha : AssignsElem Γ (some Ψ) e τ Φ')
    (hc : Γ.Covers e.elemTargetSummary) (ht : Typed W s env Γ σ Ψ) :
    Out W s env e.elemTargetSummary [] (fun W' lRef s' => ∃ Ψ', EnvMatches W' s' env Γ σ (some Ψ') ∧
      ElemRef W' s' σ Γ e τ Ψ' Φ' lRef)
      (run (if e.splitDefault.1.isPattern then pure none else some <$> evalRef (j + 1) env e.splitDefault.1) s) := by
  have hsplit := elemTarget_split hfr
  by_cases hp : e.splitDefault.1.isPlace = true
  · cases ha with
    | target ha' =>
      cases ha' with
      | var => simp [Expr.splitDefault, Expr.isPlace] at hp
      | array => simp [Expr.splitDefault, Expr.isPlace] at hp
      | object => simp [Expr.splitDefault, Expr.isPlace] at hp
      | place hpl hnv hsub =>
        rename_i pl r w
        have hep := hpl.isPlace hnv
        have hsd : e.splitDefault = (e, none) := by cases e <;> simp_all [Expr.isPlace, Expr.splitDefault]
        have hsum : e.elemTargetSummary = e.targetSummary := by
          cases e <;> simp_all [Expr.isPlace, Expr.elemTargetSummary]
        simp only [hsd, hsum, Expr.isPattern_of_isPlace hep] at hsplit hc ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, ← bind_pure_comp]
        refine (Out.bind (sm₂ := {}) ht.store ht.env (safe_placeRef ihe hsplit hpl hnv hc ht)
          (fun W₁ ref s₁ hst ⟨hpr, hf₁⟩ => ?_)).mono (fun _ h => by simpa using h) (fun h => by simpa using h)
          (fun _ h => h) (fun _ _ _ _ h => h)
        obtain ⟨Ψ₁, rfl, hf₁'⟩ := hf₁.some_of
        exact Out.pure hst.ok ⟨Ψ₁, hf₁', .inr ⟨ref, w, by simpa [hsd] using hep, rfl, hpr, .inl ⟨by simp [hsd], hsub, rfl⟩⟩⟩
    | default hnp => simp [Expr.splitDefault, hnp] at hp
    | defaultPlace hpl hnv hd hsub =>
      rename_i t pl r w Φ₁ d δ tt ff
      have hsum : (Expr.assign none t d).elemTargetSummary = t.targetSummary ++ d.summary := by
        simp [Expr.elemTargetSummary]
      simp only [Expr.splitDefault, hsum] at hsplit hp hc ⊢
      simp only [Expr.isPattern_of_isPlace hp, Bool.false_eq_true, ↓reduceIte, ← bind_pure_comp]
      refine (Out.bind (sm₂ := {}) ht.store ht.env (safe_placeRef ihe hsplit hpl hnv hc.left ht)
        (fun W₁ ref s₁ hst ⟨hpr, hf₁⟩ => ?_)).mono
        (fun _ h => by simp only [Summary.append_assigned, List.mem_append, List.not_mem_nil, or_false] at h ⊢; exact .inl h)
        (fun h => by simp only [Summary.append_calls, Bool.or_eq_true, Bool.or_false] at h ⊢; exact .inl h)
        (fun _ h => h) (fun _ _ _ _ h => h)
      obtain ⟨Ψ₁, rfl, hf₁'⟩ := hf₁.some_of
      exact Out.pure hst.ok ⟨Ψ₁, hf₁', .inr ⟨ref, w, hp, rfl, hpr, .inr ⟨d, δ, tt, ff, rfl, hd, hsub, rfl⟩⟩⟩
  · have hp' : e.splitDefault.1.isPlace = false := by simpa using hp
    rw [run_targetRef hsplit hp']
    exact Out.pure ht.store ⟨Ψ, ht.flow, .inl ⟨hp', rfl, ha⟩⟩

/-- Elements of assignment patterns of the fragment assign values of their types with fuel `k`,
after their references. -/
def TargetSafe (k : Nat) : Prop :=
  ∀ {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc} {e : Expr} {τ : Ty} {Ψ : Flow} {Φ' : Fl} {W : StoreTy}
    {s : State} {v : Value} {lRef : Option Ref}, e.elemTargetInFragment = true → ElemRef W s σ Γ e τ Ψ Φ' lRef →
    Γ.Covers e.elemTargetSummary → Typed W s env Γ σ Ψ → ValueHasType W v (τ.subst σ) → v.Valid s →
    Out W s env e.elemTargetSummary [] (fun W' _ s' => EnvMatches W' s' env Γ σ Φ')
      (run (assignTarget k env e.splitDefault.1 e.splitDefault.2 lRef v) s)

/-- Assignment patterns of the fragment assign values of their types with fuel `k`. -/
def DestructureSafe (k : Nat) : Prop :=
  ∀ {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc} {t : Expr} {τ : Ty} {Ψ : Flow} {Φ' : Fl} {W : StoreTy}
    {s : State} {v : Value}, t.isPattern = true → t.targetInFragment = true → AssignsTarget Γ (some Ψ) t τ Φ' →
    Γ.Covers t.targetSummary → Typed W s env Γ σ Ψ → ValueHasType W v (τ.subst σ) → v.Valid s →
    Out W s env t.targetSummary [] (fun W' _ s' => EnvMatches W' s' env Γ σ Φ') (run (destructure k env t v) s)

/-- Writing a value of its type to a target other than a place: the variable, or the nested
pattern. -/
theorem safe_writeTarget {j : Nat} (hD : DestructureSafe j) {t : Expr} {τ : Ty} {Ψ : Flow} {W : StoreTy}
    {s : State} {v : Value} (hfr : t.targetInFragment = true) (hnp : t.isPlace = false)
    (ha : AssignsTarget Γ (some Ψ) t τ Φ') (hc : Γ.Covers t.targetSummary) (ht : Typed W s env Γ σ Ψ)
    (hv : ValueHasType W v (τ.subst σ)) (hvv : v.Valid s) :
    Out W s env t.targetSummary [] (fun W' _ s' => EnvMatches W' s' env Γ σ Φ')
      (run (writeTarget j env t v) s) := by
  unfold writeTarget
  cases t with
  | ident x =>
    cases ha with
    | place hpl hnv => cases hpl with | var => exact absurd rfl (hnv _)
    | var hx hmut _ hsub =>
    simp only [targetRef]
    cases j with
    | zero => simp [putRef, run_throw]; trivial
    | succ j =>
    rw [putRef_binding]
    exact (setBinding_out ht hx hmut hv hsub hvv).mono (fun _ h => by simpa [assignsTo, Expr.targetSummary] using h)
      (fun h => by simp [assignsTo] at h) (fun _ h => h) (fun _ _ _ _ h => h)
  | array => exact hD rfl hfr ha hc ht hv hvv
  | object => exact hD rfl hfr ha hc ht hv hvv
  | member => simp [Expr.isPlace] at hnp
  | index => simp [Expr.isPlace] at hnp
  | _ => simp [Expr.targetInFragment] at hfr

/-- Writing a value of a subtype of a place's type through its reference. -/
theorem safe_putPlace {j : Nat} {sm : Summary} {r : Ref} {w : Ty} {Ψ : Flow} {W : StoreTy} {s : State} {v : Value}
    (hpr : PlaceRef W s σ w r) (ht : Typed W s env Γ σ Ψ) {u : Ty} (hv : ValueHasType W v (u.subst σ))
    (hsub : sub u w = true) (hvv : v.Valid s) :
    Out W s env sm [] (fun W' _ s' => EnvMatches W' s' env Γ σ (some Ψ)) (run (putRef j env r v) s) := by
  cases j with
  | zero => simp [putRef, run_throw]; trivial
  | succ j =>
  obtain ⟨s', hrun, hst, hflow⟩ := hpr.put (j := j) (env := env) ht.store ht.library
    (hv.of_subtype (sub_subst σ _ _ hsub)) hvv
  rw [hrun]
  exact ⟨W, hst _ _, hflow _ _ _ ht.flow⟩

/-- Assigning an element after its reference: its default when the value is `undefined`, then the
write. -/
theorem safe_assignTarget {j : Nat} (hD : DestructureSafe j) (ihe : ExprSafe FragmentExpr j)
    (ihn : ∀ i, j = i + 1 → NamedSafe FragmentExpr i) : TargetSafe (j + 1) := by
  intro Γ σ env e τ Ψ Φ' W s v lRef hfr href hc ht hv hvv
  rcases href with ⟨hnp, rfl, ha⟩ | ⟨r, w, hp, rfl, hpr, hw⟩
  · cases ha with
    | target ha' =>
      have hfr' : e.targetInFragment = true := by
        cases ha' with
        | var => simp [Expr.targetInFragment]
        | array => simpa [Expr.elemTargetInFragment, Expr.targetInFragment] using hfr
        | object => simpa [Expr.elemTargetInFragment, Expr.targetInFragment] using hfr
        | place hpl hnv =>
          have := hpl.isPlace hnv
          exact absurd hnp (by cases e <;> simp_all [Expr.isPlace, Expr.splitDefault])
      rw [elemTargetSummary_target hfr'] at hc ⊢
      rw [splitDefault_target hfr'] at hnp ⊢
      simp only [assignTarget, run_bind, run_pure]
      exact safe_writeTarget (t := e) hD hfr' hnp ha' hc ht hv hvv
    | defaultPlace hpl hnv => have := hpl.isPlace hnv; simp_all [Expr.splitDefault]
    | default hnp' hd ha' =>
      rename_i d δ tt ff t
      simp only [Expr.elemTargetInFragment, Bool.and_eq_true] at hfr
      simp only [Expr.splitDefault] at hnp
      have hsum : (Expr.assign none t d).elemTargetSummary = t.targetSummary ++ d.summary := by
        simp [Expr.elemTargetSummary]
      rw [hsum] at hc ⊢
      simp only [Expr.splitDefault]
      by_cases hu : v = .undefined
      · subst hu
        have heval : Out W s env d.summary [] (ExprR env Γ σ δ tt ff) (run (defaultValue j env t d) s) := by
          cases t with
          | ident x =>
            cases j with
            | zero => simp [defaultValue, evalNamed, run_throw]; trivial
            | succ i => exact ihn i rfl (ofString x) hfr.2 hd hc.right ht
          | _ => exact ihe hfr.2 hd hc.right ht
        have hrun : run (assignTarget (j + 1) env t (some d) (targetRef t) .undefined) s =
            run (defaultValue j env t d >>= writeTarget j env t) s := by
          simp only [assignTarget]
          cases t <;> rfl
        rw [hrun]
        refine (Out.bind (sm₂ := t.targetSummary) ht.store ht.env (heval.mono (fun _ h => h) (fun h => h) (fun _ h => h) (fun _ _ _ _ h => h))
          (fun W₁ v₁ s₁ hst ⟨hvv₁, hty₁, hf₁⟩ => ?_)).mono
          (fun _ h => by simp only [Summary.append_assigned, List.mem_append] at h ⊢; exact h.symm)
          (fun h => by simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢; exact h.symm)
          (fun _ h => h) (fun _ _ _ _ h => h)
        obtain ⟨Ψj, heq, hfj⟩ := (EnvMatches.join_right (some Ψ) (hf₁.val hst.ok) hst.ok).some_of
        rw [heq] at ha'
        exact safe_writeTarget hD hfr.1 hnp ha' hc.left (ht.next hst hfj)
          (ValueHasType.subst_join_iff.mpr (.inr hty₁)) hvv₁
      · have hrun : run (assignTarget (j + 1) env t (some d) (targetRef t) v) s =
            run (match targetRef t with | some r => putRef j env r v | none => destructure j env t v) s := by
          simp only [assignTarget]
          cases v <;> simp_all <;> rfl
        rw [hrun]
        obtain ⟨Ψj, heq, hfj⟩ := (EnvMatches.join_left (Fl.val tt ff)
          (show EnvMatches W s env Γ σ (some Ψ) from ht.flow) ht.store).some_of
        rw [heq] at ha'
        exact (safe_writeTarget hD hfr.1 hnp ha' hc.left { ht with flow := hfj }
          (ValueHasType.subst_join_iff.mpr (.inl (hv.subst_defined hu))) hvv).mono
          (fun _ h => by simp [h]) (fun h => by simp [h]) (fun _ h => h) (fun _ _ _ _ h => h)
  · rcases splitDefault_cases e with hsd | ⟨t, d, rfl, hsd⟩
    · rcases hw with ⟨_, hsub, rfl⟩ | ⟨_, _, _, _, hdd, _⟩
      · simp only [hsd, assignTarget, run_bind, run_pure]
        exact safe_putPlace hpr ht hv hsub hvv
      · simp [hsd] at hdd
    · rcases hw with ⟨hdd, _⟩ | ⟨d', δ, tt, ff, hdd, hd, hsub, rfl⟩
      · simp [hsd] at hdd
      simp only [hsd, Option.some.injEq] at hdd hp ⊢
      subst hdd
      simp only [Expr.elemTargetInFragment, Bool.and_eq_true] at hfr
      have hsum : (Expr.assign none t d).elemTargetSummary = t.targetSummary ++ d.summary := by
        simp [Expr.elemTargetSummary]
      rw [hsum] at hc ⊢
      by_cases hu : v = .undefined
      · subst hu
        have hrun : run (assignTarget (j + 1) env t (some d) (some r) .undefined) s =
            run (evalExpr j env d >>= fun v => putRef j env r v) s := by
          rw [← defaultValue_place (k := j) (env := env) (d := d) hp]
          simp only [assignTarget]
          cases t <;> rfl
        rw [hrun]
        refine (Out.bind (sm₂ := {}) ht.store ht.env (ihe hfr.2 hd hc.right ht)
          (fun W₁ v₁ s₁ hst ⟨hvv₁, hty₁, hf₁⟩ => ?_)).mono
          (fun _ h => by simp only [Summary.append_assigned, List.mem_append, List.not_mem_nil, or_false] at h ⊢; exact .inr h)
          (fun h => by simp only [Summary.append_calls, Bool.or_eq_true, Bool.or_false] at h ⊢; exact .inr h)
          (fun _ h => h) (fun _ _ _ _ h => h)
        obtain ⟨Ψj, heq, hfj⟩ := (EnvMatches.join_right (some Ψ) (hf₁.val hst.ok) hst.ok).some_of
        rw [heq]
        exact safe_putPlace (hpr.after hst) (ht.next hst hfj) (ValueHasType.subst_join_iff.mpr (.inr hty₁)) hsub hvv₁
      · have hrun : run (assignTarget (j + 1) env t (some d) (some r) v) s = run (putRef j env r v) s := by
          simp only [assignTarget]
          cases v <;> simp_all <;> rfl
        rw [hrun]
        obtain ⟨Ψj, heq, hfj⟩ := (EnvMatches.join_left (Fl.val tt ff)
          (show EnvMatches W s env Γ σ (some Ψ) from ht.flow) ht.store).some_of
        rw [heq]
        exact safe_putPlace hpr { ht with flow := hfj } (ValueHasType.subst_join_iff.mpr (.inl (hv.subst_defined hu)))
          hsub hvv

end targets

/-! ## Array patterns -/

section elems

variable {W₀ : StoreTy} {s₀ : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Ψ₀ : Flow}
  {sm : Summary} {it nf : Loc} {src : Ty} {v₀ : Value} {Φ' : Fl}

/-- The rest target of an array assignment pattern assigned a new array of the rest values. -/
theorem safe_allocTarget {m : Nat} (ihT : TargetSafe m) {W : StoreTy} {s : State} {Ψ : Flow} {t : Expr} {u : Ty}
    {lRef : Option Ref} (ht : Typed W s env Γ σ Ψ) (hfr : t.targetInFragment = true)
    (href : ElemRef W s σ Γ t (.array u false) Ψ Φ' lRef)
    (hc : Γ.Covers t.targetSummary) (vs : List Value) (hvs : ∀ v ∈ vs, ValueHasType W v (u.subst σ) ∧ v.Valid s) :
    Out W s env t.targetSummary [] (fun W' _ s' => EnvMatches W' s' env Γ σ Φ')
      (run (do let l ← allocArray vs; assignTarget m env t none lRef (.object l)) s) := by
  have hT := @ihT Γ σ env t (.array u false) Ψ Φ'
  have hsum : t.elemTargetSummary = t.targetSummary := by
    cases t <;> simp_all [Expr.targetInFragment, Expr.elemTargetSummary]
  have hfr' : t.elemTargetInFragment = true := by
    cases t <;> simp_all [Expr.targetInFragment, Expr.elemTargetInFragment]
  rw [hsum, splitDefault_target hfr] at hT
  by_cases hbig : vs.length > 4294967295
  · simp [allocArray, hbig, run_throw]; trivial
  have hl : vs.length ≤ 2^32 - 1 := by omega
  rw [run_bind, Logic.run_allocArray hl]
  dsimp only
  have hs := ht.store
  have hcells := cells_dense hs ht.library.toRealmOK hl fun v hv => (hvs v hv).2
  have hd : ObjOK (W.withObj s.objs.size (.array (u.subst σ))) { s with objs := s.objs.push (Logic.denseArray s.intrinsics.arrayPrototype vs) }
      (Logic.denseArray s.intrinsics.arrayPrototype vs) (.array (u.subst σ)) :=
    ObjOK.dense_array hl fun v hv => ValueHasType.mono (StoreTy.withObj_ext hs.objs_none) _ (hvs v hv).1
  have h₁ : Step W s _ _ env {} [] :=
    Step.alloc_storage hs hcells (fun _ h => by simp [Logic.denseArray, Logic.arrayPrefix] at h) rfl hd
  have ht₁ : Typed _ _ env Γ σ Ψ := ht.next h₁ (((Grows.push s _).flowOK ht.flow).withObj hs.objs_none)
  refine Out.after_step hs ht.env h₁ (hT hfr' (href.after h₁) hc ht₁ ?_ (by simp [Value.Valid]))
  rw [Ty.subst_array]
  exact ⟨_, .array (u.subst σ), rfl, by simp [StoreTy.withObj], sub_refl _⟩

/-- The elements of an array assignment pattern after GetIterator, from a base. -/
theorem safe_assignElems {M : Nat} (ihe : ∀ j ≤ M, ExprSafe FragmentExpr j) (ihT : ∀ j ≤ M, TargetSafe j) (hT : Typed W₀ s₀ env Γ σ Ψ₀) :
    ∀ (es : List ArrayElem) (m i : Nat) (Ψ : Flow) (d : Bool) (W : StoreTy) (s : State), m ≤ M + 1 →
    ArrayElem.targetsInFragment es = true → AssignsElems Γ (some Ψ) src i es Φ' →
    (ArrayElem.targetSummaries es).Within sm → Γ.Covers (ArrayElem.targetSummaries es) →
    Base W₀ s₀ env sm [] it W s → FlowOK W s env Γ σ Ψ →
    (d = false → PatAt W s it nf σ src v₀ 0 i) →
    (∀ j, i ≤ j → d = true → ValueHasType W .undefined (elemTy σ src 0 j)) →
    BOut W₀ s₀ env sm [] it (fun W' d' s' => EnvMatches W' s' env Γ σ Φ' ∧
      (d' = false → ∃ j, PatAt W' s' it nf σ src v₀ 0 j))
      (run (assignElems m env es ⟨it, .object nf⟩ d) s)
  | [], m, i, Ψ, d, W, s, _, _, hb, _, _, hbase, hf, hsrc, _ => by
    cases hb
    cases m with
    | zero => simp only [assignElems, run_throw]; trivial
    | succ m =>
    simp only [assignElems, run_pure]
    exact ⟨W, hbase, hf, fun h => ⟨i, hsrc h⟩⟩
  | .hole :: es, m, i, Ψ, d, W, s, hm, hfr, hb, hw, hc, hbase, hf, hsrc, hund => by
    cases m with
    | zero => simp only [assignElems, run_throw]; trivial
    | succ m =>
    cases hb with
    | hole hrest =>
    simp only [ArrayElem.targetsInFragment] at hfr
    have hsum : ArrayElem.targetSummaries (.hole :: es) = ArrayElem.targetSummaries es := by
      simp [ArrayElem.targetSummaries]
    rw [hsum] at hw hc
    cases m with
    | zero =>
      cases d with
      | false =>
        simp only [assignElems, skipUnlessDone, Bool.false_eq_true, ↓reduceIte, run_bind,
          (hsrc rfl).1.skip_zero]
        trivial
      | true =>
        simp only [assignElems, skipUnlessDone, ↓reduceIte, run_bind, run_pure]
        exact safe_assignElems ihe ihT hT es 0 (i + 1) Ψ true W s (by omega) hfr hrest hw hc hbase hf (fun h => by cases h)
          (fun j hj _ => hund j (by omega) rfl)
    | succ m =>
    have hstep : ∃ d' s₁, run (skipUnlessDone (callFunction (m + 1)) ⟨it, .object nf⟩ d) s = (.ok d', s₁) ∧
        Base W₀ s₀ env sm [] it W s₁ ∧ FlowOK W s₁ env Γ σ Ψ ∧
        (d' = false → PatAt W s₁ it nf σ src v₀ 0 (i + 1)) ∧
        (∀ j, i + 1 ≤ j → d' = true → ValueHasType W .undefined (elemTy σ src 0 j)) := by
      cases d with
      | true =>
        exact ⟨true, s, by simp [skipUnlessDone, run_pure], hbase, hf, by simp,
          fun j hj _ => hund j (by omega) rfl⟩
      | false =>
        obtain ⟨x, s₁, hrun, hskip⟩ := (hsrc rfl).2.skip m
        rcases (hsrc rfl).stepBase hbase m with ⟨x', s₁', hrun', _, _, hpat, hb₁, he₁, hk₁, _⟩ |
            ⟨s₁', hrun', hu, hb₁, he₁, hk₁, _⟩
        · rw [hrun] at hrun'
          simp only [Prod.mk.injEq, Except.ok.injEq] at hrun'
          obtain ⟨rfl, rfl⟩ := hrun'
          exact ⟨false, _, by simpa using hskip, hb₁, hf.of_envs he₁ hk₁, fun _ => hpat, by simp⟩
        · rw [hrun] at hrun'
          simp only [Prod.mk.injEq, Except.ok.injEq] at hrun'
          obtain ⟨rfl, rfl⟩ := hrun'
          exact ⟨true, _, by simpa using hskip, hb₁, hf.of_envs he₁ hk₁, by simp, fun j hj _ => hu j (by omega)⟩
    obtain ⟨d', s₁, hrun₁, hb₁, hf₁, hsrc₁, hund₁⟩ := hstep
    have hrun : run (assignElems (m + 1 + 1) env (.hole :: es) ⟨it, .object nf⟩ d) s =
        run (assignElems (m + 1) env es ⟨it, .object nf⟩ d') s₁ := by
      simp only [assignElems, run_bind, hrun₁]
    rw [hrun]
    exact safe_assignElems ihe ihT hT es (m + 1) (i + 1) Ψ d' W s₁ (by omega) hfr hrest hw hc hb₁ hf₁ hsrc₁ hund₁
  | .expr e :: es, m, i, Ψ, d, W, s, hm, hfr, hb, hw, hc, hbase, hf, hsrc, hund => by
    cases m with
    | zero => simp only [assignElems, run_throw]; trivial
    | succ m =>
    cases hb with
    | elem hρ he hrest =>
    rename_i ρ Φ₁
    simp only [ArrayElem.targetsInFragment, Bool.and_eq_true] at hfr
    have hsum : ArrayElem.targetSummaries (.expr e :: es) = e.elemTargetSummary ++ ArrayElem.targetSummaries es := by
      simp [ArrayElem.targetSummaries]
    rw [hsum] at hw hc
    have hty : elemTy σ src 0 i = ρ.subst σ := by simp [elemTy, hρ]
    have hsplit := elemTarget_split hfr.1
    cases m with
    | zero =>
      simp only [assignElems, run_bind]
      rcases run_targetRef_zero (env := env) (call := callFunction 0) (r := ⟨it, .object nf⟩) (d := d) (s := s) hsplit
        with h | h
      · rw [h]
        dsimp only
        cases d with
        | false =>
          simp only [stepUnlessDone, Bool.false_eq_true, ↓reduceIte, run_bind, (hsrc rfl).1.step_zero]
          trivial
        | true =>
          simp only [stepUnlessDone, ↓reduceIte, run_pure, closeUnlessDone, assignTarget, run_throw]
          trivial
      · rw [h]; trivial
    | succ m =>
    have hwq : e.elemTargetSummary.Within sm := ⟨fun x h => hw.1 x (by simp [h]), fun h => hw.2 (by simp [h])⟩
    have ht : Typed W s env Γ σ Ψ :=
      ⟨hT.tvars, hbase.step.ok, hbase.lib, hf, hT.closed, hbase.step.closures hT.closures, hT.wf⟩
    have hq₀ := safe_elemRef (ihe m (by omega)) hfr.1 he hc.left ht
    have hbo₀ := hbase.out hq₀ hwq (fun _ h => h)
    have href₀ : BOut W₀ s₀ env sm [] it
        (fun W' lRef s' => Step W s W' s' env e.elemTargetSummary [] ∧ ∃ Ψ', EnvMatches W' s' env Γ σ (some Ψ') ∧
          ElemRef W' s' σ Γ e ρ Ψ' Φ₁ lRef)
        (run (closeUnlessDone (callFunction (m + 1)) ⟨it, .object nf⟩ d
          (if e.splitDefault.1.isPattern then pure none else some <$> evalRef (m + 1) env e.splitDefault.1)) s) := by
      cases d with
      | true => simp only [closeUnlessDone, ↓reduceIte]; exact hbo₀
      | false =>
        simp only [closeUnlessDone, Bool.false_eq_true, ↓reduceIte]
        exact BOut.closeAbrupt hbase.lib (hsrc rfl) hq₀ hbo₀
    have hrun : run (assignElems (m + 1 + 1) env (.expr e :: es) ⟨it, .object nf⟩ d) s =
        run (closeUnlessDone (callFunction (m + 1)) ⟨it, .object nf⟩ d
          (if e.splitDefault.1.isPattern then pure none else some <$> evalRef (m + 1) env e.splitDefault.1) >>=
          fun lRef => stepUnlessDone (callFunction (m + 1)) ⟨it, .object nf⟩ d >>= fun p =>
          closeUnlessDone (callFunction (m + 1)) ⟨it, .object nf⟩ p.2
            (assignTarget (m + 1) env e.splitDefault.1 e.splitDefault.2 lRef p.1) >>=
          fun _ => assignElems (m + 1) env es ⟨it, .object nf⟩ p.2) s := by
      simp only [assignElems]
    rw [hrun]
    refine BOut.bind href₀ (fun W₁ lRef s₁ hb₁ ⟨hst₁, Ψ₁, hf₁, hr₁⟩ => ?_)
    have hstep : ∃ val d' s₂, run (stepUnlessDone (callFunction (m + 1)) ⟨it, .object nf⟩ d) s₁ =
          (.ok (val, d'), s₂) ∧
        ValueHasType W₁ val (ρ.subst σ) ∧ val.Valid s₂ ∧ Base W₀ s₀ env sm [] it W₁ s₂ ∧
        FlowOK W₁ s₂ env Γ σ Ψ₁ ∧ ArraysKept s₁ s₂ ∧
        (d' = false → PatAt W₁ s₂ it nf σ src v₀ 0 (i + 1)) ∧
        (∀ j, i + 1 ≤ j → d' = true → ValueHasType W₁ .undefined (elemTy σ src 0 j)) := by
      cases d with
      | true =>
        exact ⟨.undefined, true, s₁, by simp [stepUnlessDone, run_pure],
          hty ▸ ValueHasType.mono hst₁.ext _ (hund i (Nat.le_refl _) rfl), trivial, hb₁, hf₁, fun _ _ _ h => h,
          by simp, fun j hj _ => ValueHasType.mono hst₁.ext _ (hund j (by omega) rfl)⟩
      | false =>
        rcases ((hsrc rfl).after hst₁).stepBase hb₁ m with ⟨v, s₂, hrun, hv, hvv, h₂, hb₂, he₂, hk₂, _⟩ |
            ⟨s₂, hrun, hu, hb₂, he₂, hk₂, _⟩
        · exact ⟨v, false, s₂, by simp [stepUnlessDone, run_bind, hrun, run_pure], hty ▸ hv, hvv, hb₂,
            FlowOK.of_envs hf₁ he₂ hk₂, hk₂, fun _ => h₂, by simp⟩
        · exact ⟨.undefined, true, s₂, by simp [stepUnlessDone, run_bind, hrun, run_pure],
            hty ▸ hu i (Nat.le_refl _), trivial, hb₂, FlowOK.of_envs hf₁ he₂ hk₂, hk₂, by simp,
            fun j hj _ => hu j (by omega)⟩
    obtain ⟨val, d', s₂, hrun₂, hval, hvv, hb₂, hf₂, hk₂, hsrc₂, hund₂⟩ := hstep
    have ht₂ : Typed W₁ s₂ env Γ σ Ψ₁ :=
      ⟨hT.tvars, hb₂.step.ok, hb₂.lib, hf₂, hT.closed, hb₂.step.closures hT.closures, hT.wf⟩
    have hq := ihT (m + 1) (by omega) hfr.1 (hr₁.kept hk₂) hc.left ht₂ hval hvv
    have hbo := hb₂.out hq hwq (fun _ h => h)
    have hclose : BOut W₀ s₀ env sm [] it
        (fun W' _ s' => Step W₁ s₂ W' s' env e.elemTargetSummary [] ∧ EnvMatches W' s' env Γ σ Φ₁)
        (run (closeUnlessDone (callFunction (m + 1)) ⟨it, .object nf⟩ d'
          (assignTarget (m + 1) env e.splitDefault.1 e.splitDefault.2 lRef val)) s₂) := by
      cases d' with
      | true => simpa [closeUnlessDone] using hbo
      | false =>
        simp only [closeUnlessDone, Bool.false_eq_true, ↓reduceIte]
        exact BOut.closeAbrupt hb₂.lib (hsrc₂ rfl) hq hbo
    rw [run_bind, hrun₂]
    dsimp only
    refine BOut.bind hclose (fun W₃ _ s₃ hb₃ ⟨hst, hf₃⟩ => ?_)
    obtain ⟨Ψ₃, rfl, hf₃'⟩ := hf₃.some_of
    exact safe_assignElems ihe ihT hT es (m + 1) (i + 1) Ψ₃ d' W₃ s₃ (by omega) hfr.2 hrest
      ⟨fun x h => hw.1 x (by simp [h]), fun h => hw.2 (by simp [h])⟩ hc.right hb₃ hf₃'
      (fun h => (hsrc₂ h).after hst) (fun j hj h => ValueHasType.mono hst.ext _ (hund₂ j hj h))
  | [.spread e], m, i, Ψ, d, W, s, hm, hfr, hb, hw, hc, hbase, hf, hsrc, hund => by
    cases m with
    | zero => simp only [assignElems, run_throw]; trivial
    | succ m =>
    cases hb with
    | rest hu ha =>
    rename_i u
    simp only [ArrayElem.targetsInFragment] at hfr
    have hsum : ArrayElem.targetSummaries [.spread e] = e.elemTargetSummary ++ {} := by
      simp [ArrayElem.targetSummaries]
    have hes : e.elemTargetSummary = e.targetSummary := elemTargetSummary_target hfr
    rw [hsum] at hw hc
    have hwq : e.elemTargetSummary.Within sm := ⟨fun x h => hw.1 x (by simp [h]), fun h => hw.2 (by simp [h])⟩
    have hrestTy : restTy σ src i = u.subst σ := by simp [restTy, hu]
    have ht : Typed W s env Γ σ Ψ :=
      ⟨hT.tvars, hbase.step.ok, hbase.lib, hf, hT.closed, hbase.step.closures hT.closures, hT.wf⟩
    have fin : ∀ {W₁ : StoreTy} {s₁ : State} {Ψ₁ : Flow} {lRef : Option Ref} (vs : List Value),
        Base W₀ s₀ env sm [] it W₁ s₁ → Typed W₁ s₁ env Γ σ Ψ₁ →
        ElemRef W₁ s₁ σ Γ e (.array u false) Ψ₁ Φ' lRef →
        (∀ v ∈ vs, ValueHasType W₁ v (u.subst σ) ∧ v.Valid s₁) →
        BOut W₀ s₀ env sm [] it (fun W' d' s' => EnvMatches W' s' env Γ σ Φ' ∧
          (d' = false → ∃ j, PatAt W' s' it nf σ src v₀ 0 j))
          (run (do
            let l ← allocArray vs
            assignTarget m env e none lRef (.object l)
            pure true) s₁) := by
      intro W₁ s₁ Ψ₁ lRef vs hb₁ ht₁ hr₁ hvs
      rw [← bind_assoc]
      refine BOut.bind ((hb₁.out (safe_allocTarget (ihT m (by omega)) ht₁ hfr hr₁ (hes ▸ hc.left) vs hvs)
        (hes ▸ hwq) (fun _ h => h)))
        (fun W₂ _ s₂ hb₂ ⟨_, hf₂⟩ => ?_)
      rw [run_pure]
      exact ⟨W₂, hb₂, hf₂, by simp⟩
    cases m with
    | zero =>
      simp only [assignElems, run_bind]
      rcases run_targetRef_zero (env := env) (call := callFunction 0) (r := ⟨it, .object nf⟩) (d := d) (s := s) hfr
        with h | h
      · rw [h]
        dsimp only
        cases d with
        | false => simp [iteratorToList, run_throw]; trivial
        | true =>
          simp only [↓reduceIte, run_pure, run_bind]
          by_cases hbig : ([] : List Value).length > 4294967295
          · simp at hbig
          rw [Logic.run_allocArray (by simp)]
          simp [assignTarget, run_throw]; trivial
      · rw [h]; trivial
    | succ m =>
    have hq₀ := safe_elemRef (ihe m (by omega)) (elemTargetInFragment_target hfr) (.target ha) hc.left ht
    have hbo₀ := hbase.out hq₀ hwq (fun _ h => h)
    rw [splitDefault_target hfr] at hq₀ hbo₀
    have href₀ : BOut W₀ s₀ env sm [] it
        (fun W' lRef s' => Step W s W' s' env e.elemTargetSummary [] ∧ ∃ Ψ', EnvMatches W' s' env Γ σ (some Ψ') ∧
          ElemRef W' s' σ Γ e (.array u false) Ψ' Φ' lRef)
        (run (closeUnlessDone (callFunction (m + 1)) ⟨it, .object nf⟩ d
          (if e.isPattern then pure none else some <$> evalRef (m + 1) env e)) s) := by
      cases d with
      | true => simp only [closeUnlessDone, ↓reduceIte]; exact hbo₀
      | false =>
        simp only [closeUnlessDone, Bool.false_eq_true, ↓reduceIte]
        exact BOut.closeAbrupt hbase.lib (hsrc rfl) hq₀ hbo₀
    simp only [assignElems]
    refine BOut.bind href₀ (fun W₁ lRef s₁ hb₁ ⟨hst₁, Ψ₁, hf₁, hr₁⟩ => ?_)
    have ht₁ : Typed W₁ s₁ env Γ σ Ψ₁ :=
      ⟨hT.tvars, hb₁.step.ok, hb₁.lib, hf₁, hT.closed, hb₁.step.closures hT.closures, hT.wf⟩
    cases d with
    | true =>
      simp only [↓reduceIte, pure_bind]
      exact fin [] hb₁ ht₁ hr₁ (by simp)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [run_bind]
      rcases ((hsrc rfl).after hst₁).2.toList m (m + 1) hb₁ with hfuel | ⟨vs, s₃, hrun₃, hvs, hb₃, he₃, _, hk₃, _⟩
      · revert hfuel
        rcases run (iteratorToList (m + 1) (callFunction (m + 1)) ⟨it, .object nf⟩) s₁ with ⟨r, s'⟩
        intro h; simp only at h; subst h; trivial
      · rw [hrun₃]
        dsimp only
        exact fin vs hb₃ ⟨hT.tvars, hb₃.step.ok, hb₃.lib, FlowOK.of_envs hf₁ he₃ hk₃, hT.closed,
          hb₃.step.closures hT.closures, hT.wf⟩ (hr₁.kept hk₃) (fun v hv => ⟨hrestTy ▸ (hvs v hv).1, (hvs v hv).2⟩)
  | .spread _ :: _ :: _, _, _, _, _, _, _, _, hfr, _, _, _, _, _, _, _ => by
    simp [ArrayElem.targetsInFragment] at hfr

end elems

/-! ## Object patterns and patterns -/

section props

variable {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ' : Fl}

/-- The properties of an object assignment pattern assigned the properties of a value of an object
type. -/
theorem safe_assignProps {M : Nat} (ihe : ∀ j ≤ M, ExprSafe FragmentExpr j) (ihT : ∀ j ≤ M, TargetSafe j) {v : Value} {τ : Ty} :
    ∀ (ps : List PropDef) (m : Nat) (excluded : List PropertyKey) (Ψ : Flow) (W : StoreTy) (s : State),
    m ≤ M + 1 → PropDef.targetsInFragment ps = true → AssignsProps Γ (some Ψ) τ ps Φ' →
    Γ.Covers (PropDef.targetSummaries ps) → Typed W s env Γ σ Ψ → ValueHasType W v (τ.subst σ) →
    Out W s env (PropDef.targetSummaries ps) [] (fun W' _ s' => EnvMatches W' s' env Γ σ Φ')
      (run (assignProps m env ps v excluded) s)
  | [], m, _, Ψ, W, s, _, _, hb, _, ht, _ => by
    cases hb
    cases m with
    | zero => simp only [assignProps, run_throw]; trivial
    | succ m =>
      simp only [assignProps]
      exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Ψ) from ht.flow)
  | .init key e :: ps, m, excluded, Ψ, W, s, hm, hfr, hb, hc, ht, hv => by
    cases hb with
    | cons hkey hrf he hrest =>
    rename_i kstr name ρ Φ₁
    simp only [PropDef.targetsInFragment, Bool.and_eq_true] at hfr
    have hsum : PropDef.targetSummaries (.init (.lit kstr) e :: ps) =
        {} ++ e.elemTargetSummary ++ PropDef.targetSummaries ps := by
      simp [PropDef.targetSummaries, PropName.summary]
    rw [hsum] at hc ⊢
    cases m with
    | zero => simp only [assignProps, run_throw]; trivial
    | succ m =>
    cases m with
    | zero => simp [assignProps, evalPropName, run_throw]; trivial
    | succ m =>
    have hrun : run (assignProps (m + 1 + 1) env (.init (.lit kstr) e :: ps) v excluded) s =
        run ((if e.splitDefault.1.isPattern then pure none else some <$> evalRef (m + 1) env e.splitDefault.1) >>=
          fun lRef => getV (callFunction (m + 1)) v (.string (ofString name)) >>= fun u =>
          assignTarget (m + 1) env e.splitDefault.1 e.splitDefault.2 lRef u >>= fun _ =>
          assignProps (m + 1) env ps v (excluded ++ [(kstr : PropertyKey)])) s := by
      by_cases hpt : e.splitDefault.1.isPattern <;>
        simp [assignProps, evalPropName, keyName_key hkey, hpt]
    rw [hrun]
    refine (Out.bind (sm₂ := e.elemTargetSummary ++ PropDef.targetSummaries ps) ht.store ht.env
      (safe_elemRef (ihe m (by omega)) hfr.1 he hc.left.right ht)
      (fun W₁ lRef s₁ hst₁ ⟨Ψ₁, hf₁, hr₁⟩ => ?_)).mono
      (fun _ h => by
        simp only [Summary.append_assigned, List.mem_append] at h ⊢
        exact h.elim (fun h => .inl (.inr h)) (fun h => h.elim (fun h => .inl (.inr h)) .inr))
      (fun h => by
        simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
        exact h.elim (fun h => .inl (.inr h)) (fun h => h.elim (fun h => .inl (.inr h)) .inr))
      (fun _ h => h) (fun _ _ _ _ h => h)
    have ht₁ : Typed W₁ s₁ env Γ σ Ψ₁ := ht.next hst₁ hf₁
    obtain ⟨u, hr, hu, hut⟩ := readField_getV (call := callFunction (m + 1)) ht₁.store (ValueHasType.mono hst₁.ext _ hv) hrf
    rw [run_bind, hr]
    dsimp only
    refine Out.bind ht₁.store ht₁.env (ihT (m + 1) (by omega) hfr.1 hr₁ hc.left.right ht₁ hut hu)
      (fun W₂ _ s₂ hst hf₂ => ?_)
    obtain ⟨Ψ₂, rfl, hf₂'⟩ := hf₂.some_of
    exact safe_assignProps ihe ihT ps (m + 1) _ Ψ₂ W₂ s₂ (by omega) hfr.2 hrest hc.right (ht₁.next hst hf₂')
      (ValueHasType.mono hst.ext _ (ValueHasType.mono hst₁.ext _ hv))
  | .spread _ :: _, _, _, _, _, _, _, hfr, _, _, _, _ => by simp [PropDef.targetsInFragment] at hfr
  | .method .. :: _, _, _, _, _, _, _, hfr, _, _, _, _ => by simp [PropDef.targetsInFragment] at hfr

end props

/-- Assignment patterns with fuel `j + 1`, from their elements with less fuel. -/
theorem safe_destructure {j : Nat} (ihe : ∀ i < j, ExprSafe FragmentExpr i) (hT : ∀ i < j, TargetSafe i) :
    DestructureSafe (j + 1) := by
  intro Γ σ env t τ Ψ Φ' W s v hpat hfr ha hc ht hv hvv
  cases ha with
  | var => simp [Expr.isPattern] at hpat
  | place hpl hnv => simp [Expr.isPattern_of_isPlace (hpl.isPlace hnv)] at hpat
  | array hr hes =>
    rename_i elems
    simp only [Expr.targetInFragment] at hfr
    have hsum : (Expr.array elems).targetSummary = ArrayElem.targetSummaries elems := by
      simp [Expr.targetSummary]
    rw [hsum] at hc ⊢
    cases j with
    | zero => simp only [destructure]; rw [run_bind, run_getIterator_zero ht.store ht.library hv hr]; trivial
    | succ i =>
    simp only [destructure]
    rw [run_bind]
    obtain ⟨nf, o, hrun, hk, _, hpat'⟩ := PatAt.start ht.store ht.library hv hr MinLen.zero i
    rw [hrun]
    dsimp only
    have hbase : Base W s env (ArrayElem.targetSummaries elems) [] s.objs.size W { s with objs := s.objs.push o } :=
      ⟨ht.store, ht.library, ht.env, (Grows.push s o).step ht.store hpat'.2.2.1 (ClosuresFrom.push s o hk) env _ _,
        Nat.le_refl _, ht.store.objs_none, by simp⟩
    have hloop := safe_assignElems (M := i) (fun j' hj => ihe j' (by omega)) (fun j' hj => hT j' (by omega)) ht elems (i + 1) 0 Ψ false W _
      (Nat.le_refl _) hfr hes ⟨fun _ h => h, fun h => h⟩ hc hbase ((Grows.push s o).flowOK ht.flow) (fun _ => hpat')
      (by simp)
    refine (BOut.bind hloop (fun W₂ d s₂ hb₂ ⟨hf₂, hpat₂⟩ => ?_)).out
    cases d with
    | true => simp only [↓reduceIte, run_pure]; exact ⟨W₂, hb₂, hf₂⟩
    | false =>
      obtain ⟨_, hp⟩ := hpat₂ rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hp.2.close hb₂.lib]
      exact ⟨W₂, hb₂, hf₂⟩
  | object hps =>
    rename_i props
    simp only [Expr.targetInFragment] at hfr
    have hsum : (Expr.object props).targetSummary = PropDef.targetSummaries props := by
      simp [Expr.targetSummary]
    rw [hsum] at hc ⊢
    by_cases hnul : v = .undefined ∨ v = .null
    · have heq : ∃ msg, destructure (j + 1) env (.object props) v = ((throwError .type msg : M Unit) >>= fun _ =>
          assignProps j env props v []) := by
        rcases hnul with rfl | rfl <;> exact ⟨_, by simp only [destructure]; rfl⟩
      obtain ⟨msg, heq⟩ := heq
      rw [heq]
      exact (Out.bind (sm₂ := {}) ht.store ht.env (Out.throwError (R := fun _ _ _ => False) ht.store
        ht.library.toRealmOK .type msg) (fun _ _ _ _ h => h.elim)).mono (fun _ h => by simpa using h)
        (fun h => by simpa using h) (fun _ h => h) (fun _ _ _ _ h => h)
    · have heq : destructure (j + 1) env (.object props) v = assignProps j env props v [] := by
        simp only [destructure]
        cases v <;> simp_all
      rw [heq]
      cases j with
      | zero => simp only [assignProps, run_throw]; trivial
      | succ i =>
      exact safe_assignProps (M := i) (fun j' hj => ihe j' (by omega)) (fun j' hj => hT j' (by omega)) props (i + 1) [] Ψ W s (Nat.le_refl _) hfr hps
        hc ht hv

/-- Assignment patterns of the fragment, and their elements, assign values of their types. -/
theorem safe_assignPatterns : ∀ k, (∀ i < k, ExprSafe FragmentExpr i) → (∀ i < k, NamedSafe FragmentExpr i) →
    TargetSafe k ∧ DestructureSafe k
  | 0, _, _ => ⟨by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp only [assignTarget, run_throw]; trivial,
      by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; simp only [destructure, run_throw]; trivial⟩
  | k + 1, ihe, ihn =>
    ⟨safe_assignTarget (safe_assignPatterns k (fun i hi => ihe i (by omega)) (fun i hi => ihn i (by omega))).2
        (ihe k (by omega)) (fun i hi => ihn i (by omega)),
      safe_destructure (fun i hi => ihe i (by omega)) (fun i hi =>
        (safe_assignPatterns i (fun j hj => ihe j (by omega)) (fun j hj => ihn j (by omega))).1)⟩
termination_by k => k

/-- A destructuring assignment of the fragment: the value, assigned to the pattern. -/
theorem safe_destructureAssign {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j)
    (ihn : ∀ j < k, NamedSafe FragmentExpr j) {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy}
    {s : State} {env : EnvLoc} {target v : Expr} {sv : Ty} {t f Φ' : Fl} (hpat : target.isPattern = true)
    (hfo : FragmentExpr (.assign none target v)) (hdv : HasType Γ (some Φ) v sv t f)
    (ha : AssignsTarget Γ (Fl.val t f) target sv Φ') (hc : Γ.Covers (Expr.assign none target v).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.assign none target v).summary [] (ExprR env Γ σ sv Φ' Φ')
      (run (evalExpr (k + 1) env (.assign none target v)) s) := by
  have hfr : target.targetInFragment = true ∧ v.inFragment = true := by
    cases target <;> simp_all [Expr.isPattern, FragmentExpr, Expr.inFragment, Expr.targetInFragment]
  have hsum : (Expr.assign none target v).summary = target.targetSummary ++ v.summary := by
    simp [Expr.summary]
  rw [hsum] at hc ⊢
  simp only [evalExpr, hpat, ↓reduceIte]
  have hD : DestructureSafe k := (safe_assignPatterns k (fun i hi => ihe i (by omega)) ihn).2
  refine (Out.bind (sm₂ := target.targetSummary ++ {}) ht.store ht.env (ihe k (Nat.le_refl k) hfr.2 hdv hc.right ht)
    (fun W₁ val s₁ hst ⟨hvv, hty, hf⟩ => ?_)).mono
    (fun _ h => by simp only [Summary.append_assigned, List.mem_append, List.not_mem_nil, or_false] at h ⊢; exact h.symm)
    (fun h => by simp only [Summary.append_calls, Bool.or_eq_true, Bool.or_false] at h ⊢; exact h.symm)
    (fun _ h => h) (fun _ _ _ _ h => h)
  obtain ⟨Ψ, heq, hfΨ⟩ := (hf.val hst.ok).some_of
  rw [heq] at ha
  exact Out.bind hst.ok (ht.next hst hfΨ).env (hD hpat hfr.1 ha hc.left (ht.next hst hfΨ) hty hvv)
    (fun W₂ _ s₂ hst₂ hf₂ => Out.pure hst₂.ok ⟨Value.Valid.of_step hst₂ hvv, ValueHasType.mono hst₂.ext _ hty,
      by split <;> exact hf₂⟩)

end JS.Types
