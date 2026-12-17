import JS.Types.Safety.Method

/-!
# Array literals

An array literal evaluates its elements in order and allocates a dense array of the values, or
stops at a resource limit of the model when there are more than 2^32 − 1 of them. Tuple literals
of expression elements give a tuple of the elements' types.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw denseProps denseArray)

theorem mem_denseProps_inv : ∀ {j : Nat} {vals : List Value} {k : PropertyKey} {p : Property},
    (k, p) ∈ denseProps j vals → ∃ i, ∃ h : i < vals.length, k = .ofNat (j + i) ∧ p = .data vals[i]
  | _, [], _, _, h => by simp [denseProps] at h
  | j, v :: vs, k, p, h => by
    simp only [denseProps, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, by simp, by simp, rfl⟩
    · obtain ⟨i, hi, rfl, rfl⟩ := mem_denseProps_inv h
      exact ⟨i + 1, by simp; omega, by rw [Nat.add_assoc, Nat.add_comm 1 i], rfl⟩

section dense

variable {W : StoreTy} {s : State}

theorem denseProps_lookup_ofNat {vals : List Value} (h : vals.length ≤ 2^32 - 1) {i : Nat}
    (hi : i < vals.length) : (denseProps 0 vals).lookup (.ofNat i) = some (.data vals[i]) := by
  rw [Logic.denseProps_lookup (by omega), Logic.PropertyKey.isArrayIndex?_ofNat (by omega)]
  simp [List.getElem?_eq_getElem hi]

/-- The rest of a dense array of values of a type: index keys holding values of the type. -/
theorem ArrayRest.dense {t : Ty} {vals : List Value}
    (hv : ∀ v ∈ vals, ValueHasType W v t) :
    ArrayRest W s (denseArray s.intrinsics.arrayPrototype vals) t := by
  refine ⟨rfl, rfl, rfl, fun k p hkp => ?_⟩
  obtain ⟨i, hi, rfl, rfl⟩ := mem_denseProps_inv hkp
  refine ⟨⟨i, by simp, fun len w hk => .inl ?_⟩, vals[i], rfl, hv _ (List.getElem_mem hi)⟩
  simp only [denseArray, Logic.arrayPrefix, ObjKind.array.injEq] at hk
  omega

/-- A dense array of values of a type is an array of the type. -/
theorem ObjOK.dense_array {t : Ty} {vals : List Value} (h : vals.length ≤ 2^32 - 1)
    (hv : ∀ v ∈ vals, ValueHasType W v t) :
    ObjOK W s (denseArray s.intrinsics.arrayPrototype vals) (.array t) :=
  ⟨⟨vals.length, rfl, by omega, fun i hi =>
    ⟨vals[i], denseProps_lookup_ofNat h hi, hv _ (List.getElem_mem hi)⟩⟩, ArrayRest.dense hv⟩

/-- A dense array of values of the types of a tuple is a tuple of them. -/
theorem ObjOK.dense_tuple {ts : List Ty} {vals : List Value} (hl : vals.length = ts.length)
    (h : vals.length ≤ 2^32 - 1) (hv : ∀ i (hi : i < vals.length), ValueHasType W vals[i] (ts[i]'(hl ▸ hi))) :
    ObjOK W s (denseArray s.intrinsics.arrayPrototype vals) (.tuple ts) := by
  refine ⟨⟨by simp [denseArray, Logic.arrayPrefix, hl], by omega, fun i hi => ?_⟩, ArrayRest.dense ?_⟩
  · exact ⟨vals[i], denseProps_lookup_ofNat h (hl ▸ hi), hv i (hl ▸ hi)⟩
  · intro v hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    exact ValueHasType.subst_ofMembers_iff (σ := []) |>.mpr ⟨ts[i]'(hl ▸ hi), List.getElem_mem _,
      by simpa using hv i hi⟩ |> fun h' => by simpa using h'

end dense

section elems

variable {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}

/-- Values of the types of a tuple's positions. -/
def TupleTyped (W : StoreTy) : List Value → List Ty → Prop
  | [], [] => True
  | v :: vs, t :: ts => ValueHasType W v t ∧ TupleTyped W vs ts
  | _, _ => False

/-- What the elements of a tuple literal evaluate to: values of the positions' types. -/
def TupleR (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (ts : List Ty) (Φ' : Fl) (n : Nat) :
    StoreTy → List (Option Value) → State → Prop :=
  fun W vals s => ∃ vs : List Value, vals = vs.map some ∧ vs.length = n ∧ TupleTyped W vs (ts.map (·.subst σ)) ∧
    (∀ v ∈ vs, v.Valid s) ∧ EnvMatches W s env Γ σ Φ'

theorem safe_elems_tuple {P : Expr → Prop} {n : Nat} (ih : ∀ j ≤ n, ExprSafe P j) :
    ∀ (elems : List ArrayElem) {m : Nat} {ts : List Ty} {Φ : Flow} {Φ' : Fl} {W : StoreTy} {s : State},
      m ≤ n + 1 → (∀ el ∈ elems, ∃ e, el = .expr e ∧ P e) →
      HasTupleElems Γ (some Φ) elems ts Φ' → Γ.Covers (ArrayElem.summaries elems) → Typed W s env Γ σ Φ →
      Out W s env (ArrayElem.summaries elems) [] (TupleR env Γ σ ts Φ' elems.length) (run (evalElems m env elems) s)
  | [], m, ts, Φ, Φ', W, s, _, _, hd, _, ht => by
    cases m with
    | zero => simp only [evalElems, run_throw]; trivial
    | succ m =>
      cases hd
      simp only [evalElems]
      exact Out.pure ht.store ⟨[], rfl, rfl, trivial, fun _ h => (by cases h), ht.flow⟩
  | el :: elems, m, ts, Φ, Φ', W, s, hm, hP, hd, hc, ht => by
    obtain ⟨e, rfl, hPe⟩ := hP el (by simp)
    have hP' : ∀ el ∈ elems, ∃ e, el = .expr e ∧ P e := fun el h => hP el (List.mem_cons_of_mem _ h)
    cases m with
    | zero => simp only [evalElems, run_throw]; trivial
    | succ m =>
    simp only [evalElems, ArrayElem.summaries] at hc ⊢
    cases hd with
    | expr hde hsub hrest =>
      refine Out.bind_into (sm₂ := ArrayElem.summaries elems) ht.store ht.env
        (ih m (by omega) hPe hde hc.left ht) (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (fun _ h => h) (fun h => h)
      obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
      rw [heq] at hrest
      have ho := safe_elems_tuple (n := n) ih elems (m := m) (by omega) hP' hrest hc.right (ht.next hst hf₁)
      refine (Out.bind (sm₁ := ArrayElem.summaries elems) (sm₂ := {}) hst.ok (ht.next hst hf₁).env ho
        (fun W₂ vals s₂ hst₂ ⟨vs, hvs, hlen, htys, hvv, hfa⟩ => Out.pure hst₂.ok ?_)).mono
          (by simp) (by simp) (fun _ h => h) (fun _ _ _ _ h => h)
      refine ⟨v :: vs, by simp [hvs], by simp [hlen], ⟨ValueHasType.mono hst₂.ext _ (hty.of_subtype (sub_subst σ _ _ hsub)),
        htys⟩, fun w hw => ?_, hfa⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Value.Valid.mono hst₂.preserves.objs_size hv
      · exact hvv w hw

end elems

theorem TupleTyped.length {W : StoreTy} : ∀ {vs : List Value} {ts : List Ty}, TupleTyped W vs ts →
    vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [TupleTyped.length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem TupleTyped.get {W : StoreTy} : ∀ {vs : List Value} {ts : List Ty} (h : TupleTyped W vs ts) (i : Nat)
    (hi : i < vs.length), ValueHasType W vs[i] (ts[i]'(h.length ▸ hi))
  | [], [], _, _, hi => by simp at hi
  | v :: vs, t :: ts, h, 0, _ => h.1
  | v :: vs, t :: ts, h, i + 1, hi => TupleTyped.get h.2 i (by simpa using hi)
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem TupleTyped.mono {W W' : StoreTy} (hw : W ≼ W') : ∀ {vs : List Value} {ts : List Ty},
    TupleTyped W vs ts → TupleTyped W' vs ts
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨ValueHasType.mono hw _ h.1, TupleTyped.mono hw h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem RealmOK.arrayPrototype_lt {W : StoreTy} {s : State} (hl : RealmOK W s) :
    s.intrinsics.arrayPrototype < s.objs.size := by
  obtain ⟨o, ho, _⟩ := hl.arrayProto
  exact Logic.lt_of_obj? ho

theorem run_array_alloc {vs : List Value} (s : State) (hlen : vs.length ≤ 2^32 - 1) :
    run (do
      if (vs.map some).length > 4294967295 then throw (.limit arrayLimit)
      let props := (vs.map some).zipIdx.filterMap fun (v, i) => v.map fun v => ((JSString.ofNat i : PropertyKey), Property.data v)
      let l ← allocObj { kind := .array (vs.map some).length true, props, proto := some (← intrinsics).arrayPrototype }
      pure (Value.object l)) s =
      (.ok (.object s.objs.size), { s with objs := s.objs.push (denseArray s.intrinsics.arrayPrototype vs) }) := by
  rw [← Logic.literalArray_some]
  simp [run_bind, JS.intrinsics, Logic.literalArray, Logic.run_map, Logic.run_allocObj,
    show ¬ vs.length > 4294967295 by omega]

/-- The cells of a state that gains a dense array of valid values. -/
theorem cells_dense {W : StoreTy} {s : State} (hs : StoreOK W s) (hl : RealmOK W s) {vs : List Value}
    (hlen : vs.length ≤ 2^32 - 1) (hv : ∀ v ∈ vs, v.Valid s) :
    Logic.CellsWF { s with objs := s.objs.push (denseArray s.intrinsics.arrayPrototype vs) } := by
  refine hs.cells.pushObj ⟨fun p hp => ?_, fun kp hkp => ?_, ?_⟩
  · simp only [denseArray, Logic.arrayPrefix, Option.some.injEq] at hp
    subst hp; exact hl.arrayPrototype_lt
  · obtain ⟨i, hi, _, hp⟩ := mem_denseProps_inv (k := kp.1) (p := kp.2) hkp
    rw [hp]
    exact Value.Valid.mono (by simp) (hv _ (List.getElem_mem hi))
  · show vs.length ≤ 2^32 - 1
    omega

section lit

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State} {env : EnvLoc}

theorem evalExpr_array {k : Nat} {elems : List ArrayElem} :
    evalExpr (k + 1) env (.array elems) = (do
      let vals ← evalElems k env elems
      if vals.length > 4294967295 then throw (.limit arrayLimit)
      let props := vals.zipIdx.filterMap fun (v, i) => v.map fun v => ((JSString.ofNat i : PropertyKey), Property.data v)
      let l ← allocObj { kind := .array vals.length true, props, proto := some (← intrinsics).arrayPrototype }
      pure (Value.object l)) := by
  simp only [evalExpr]

/-- An array literal of expression elements, at a tuple type. -/
theorem safe_tuple_lit {P : Expr → Prop} {k : Nat} (ih : ∀ j ≤ k, ExprSafe P j) {elems : List ArrayElem}
    (hP : ∀ el ∈ elems, ∃ e, el = .expr e ∧ P e) {ts : List Ty}
    {Φ' : Fl} (hd : HasTupleElems Γ (some Φ) elems ts Φ') (hc : Γ.Covers (Expr.array elems).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.array elems).summary [] (ExprR env Γ σ (.tuple ts false) Φ' Φ')
      (run (evalExpr (k + 1) env (.array elems)) s) := by
  rw [evalExpr_array]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env
    (safe_elems_tuple (n := k) ih elems (m := k) (by omega) hP hd hc ht)
    (fun W₁ vals s₁ hst ⟨vs, hvs, hl, htys, hvv, hfa⟩ => ?_) (by simp) (by simp)
  subst hvs
  have hs₁ := hst.ok
  have hlib := ht.library.step hst
  by_cases hbig : vs.length > 4294967295
  · simp only [List.length_map, hbig, ↓reduceIte, run_bind, run_throw]; trivial
  have hl' : vs.length ≤ 2^32 - 1 := by omega
  rw [run_array_alloc _ hl']
  have hcells := cells_dense hs₁ hlib.toRealmOK hl' hvv
  have htl : vs.length = (ts.map (·.subst σ)).length := htys.length
  let s₂ : State := { s₁ with objs := s₁.objs.push (denseArray s₁.intrinsics.arrayPrototype vs) }
  have hd' : ObjOK (W₁.withObj s₁.objs.size (.tuple (ts.map (·.subst σ)))) s₂
      (denseArray s₁.intrinsics.arrayPrototype vs) (.tuple (ts.map (·.subst σ))) :=
    ObjOK.dense_tuple htl hl' fun i hi =>
      (htys.mono (StoreTy.withObj_ext hs₁.objs_none)).get i hi
  refine ⟨_, Step.alloc_storage hs₁ hcells (fun _ h => by simp [denseArray, Logic.arrayPrefix] at h) rfl hd', ?_⟩
  obtain ⟨Φ₂, rfl, hf₂⟩ := hfa.some_of
  refine ⟨by simp [Value.Valid] <;> lomega, ?_, ?_⟩
  · rw [Ty.subst_tuple]
    exact ⟨_, .tuple (ts.map (·.subst σ)), rfl, by simp [StoreTy.withObj], sub_refl _⟩
  · simp only [ite_self]
    exact ((Grows.push s₁ _).flowOK hf₂).withObj hs₁.objs_none

end lit

end JS.Types
