import JS.Types.Safety.StringIter

/-!
# Iterating typed values

A value of a type with an iteration element type, an array, a tuple or a string, iterates to a
list of values of the element type. The iteration allocates the iterator and its result objects,
which the store typing does not type, and changes nothing else. Array literals with spread
elements give arrays of the element type.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw denseArray)

section iterate

variable {W : StoreTy} {s : State}

theorem IterOnly.push {o : Obj} (hk : ∀ c, o.kind ≠ .closure c) (it : Loc) :
    IterOnly s { s with objs := s.objs.push o } it :=
  ⟨rfl, rfl, rfl, by simp, fun l hl _ => by simp [State.obj?, Array.getElem?_push, Nat.ne_of_lt hl],
    ClosuresFrom.push s o hk, rfl⟩

/-- Changes only to an object allocated after `s` and to newer objects grow `s`. -/
theorem IterOnly.grows {s' : State} {it : Loc} (h : IterOnly s s' it) (hit : s.objs.size ≤ it) : Grows s s' :=
  ⟨fun l => by simp [State.env?, h.envs], fun l o ho => by
    have hl := Logic.lt_of_obj? ho
    rw [h.objs l hl (Nat.ne_of_lt (Nat.lt_of_lt_of_le hl hit))]; exact ho, h.size, by rw [h.envs], h.intrinsics, h.globalEnv⟩

/-- What iterating a typed value from `s` gives: the list of its elements, typed and valid, from a
step that only allocates objects the store typing does not type. -/
def IterR (W : StoreTy) (s : State) (u : Ty) : StoreTy → List Value → State → Prop :=
  fun W' vs s' => W' = W ∧ Grows s s' ∧ ∀ v ∈ vs, ValueHasType W v u ∧ v.Valid s'

/-- Iterating an array object whose elements have type `u`. -/
theorem out_iterate_view (hs : StoreOK W s) (hl : LibraryOK W s) {l : Loc} {u : Ty} (hv : ArrayView W s l u)
    (k n : Nat) (env : EnvLoc) (sm : Summary) (inits : List String) :
    Out W s env sm inits (IterR W s u)
      (run (getIterator (callFunction (k + 1)) (.object l) >>= iteratorToList n (callFunction (k + 1))) s) := by
  obtain ⟨nf, hrun, ao, w, e, c, fo, hao, hnp, hfo, hfk⟩ := run_getIterator_array hs hl hv k
  rw [run_bind, hrun]
  dsimp only
  obtain ⟨o, len, w', ho, hk, _⟩ := hv.obj
  obtain ⟨oo, hoo, _⟩ := hl.objectProto
  have haip := Logic.lt_of_obj? hao
  let s₁ : State := { s with objs := s.objs.push (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) }
  have hr₁ : IterOnly s s₁ s.objs.size := IterOnly.push (fun _ h => by simp [Logic.arrayIterator] at h) _
  have hc₁ : Logic.CellsWF s₁ := hs.cells.pushObj
    ⟨fun p hp => by simp [Logic.arrayIterator] at hp; rw [← hp]; exact haip, fun _ h => by simp [Logic.arrayIterator] at h,
      trivial⟩
  have hll := Logic.lt_of_obj? ho
  have hlit : l ≠ s.objs.size := Nat.ne_of_lt hll
  have hnfl := Logic.lt_of_obj? hfo
  rcases run_iteratorToList_array n s₁ 0 k hc₁ (by simp [s₁]) haip
      (by simp [s₁]; exact Nat.lt_succ_of_lt (Logic.lt_of_obj? hoo)) (hv.iterOnly hr₁ hlit)
      (by rw [hr₁.objs l hll hlit]; exact ho) hk hlit (by rw [hr₁.objs nf hnfl (Nat.ne_of_lt hnfl)]; exact hfo) hfk with
    h | ⟨vs, s', hrun', hvs, hr', hc', _⟩
  · revert h
    rcases run (iteratorToList n (callFunction (k + 1)) ⟨s.objs.size, .object nf⟩) s₁ with ⟨r, s''⟩
    intro h; simp only at h; subst h; trivial
  · rw [hrun']
    have hg := (hr₁.trans hr').grows (Nat.le_refl _)
    exact ⟨W, hg.step hs hc' (hr₁.trans hr').closures env sm inits (hr₁.trans hr').modules, rfl, hg,
      fun v hv => ⟨(hvs v hv).2.1, (hvs v hv).1⟩⟩

/-- Iterating a string: the strings of its code points. -/
theorem out_iterate_string (hs : StoreOK W s) (hl : LibraryOK W s) (str : JSString)
    (k n : Nat) (env : EnvLoc) (sm : Summary) (inits : List String) :
    Out W s env sm inits (IterR W s .string)
      (run (getIterator (callFunction (k + 1)) (.string str) >>= iteratorToList n (callFunction (k + 1))) s) := by
  obtain ⟨nf, hrun, so, w, e, c, fo, hso, hnp, hfo, hfk⟩ := run_getIterator_string hs hl str k
  rw [run_bind, hrun]
  dsimp only
  obtain ⟨oo, hoo, _⟩ := hl.objectProto
  have hsip := Logic.lt_of_obj? hso
  let s₁ : State := { s with objs := s.objs.push (stringIterator s.intrinsics.stringIteratorPrototype str 0) }
  have hr₁ : IterOnly s s₁ s.objs.size := IterOnly.push (fun _ h => by simp [stringIterator] at h) _
  have hc₁ : Logic.CellsWF s₁ := hs.cells.pushObj
    ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip, fun _ h => by simp [stringIterator] at h,
      trivial⟩
  have hnfl := Logic.lt_of_obj? hfo
  rcases run_iteratorToList_string (str := str) n s₁ 0 k hc₁ (by simp [s₁]) hsip
      (by simp [s₁]; exact Nat.lt_succ_of_lt (Logic.lt_of_obj? hoo))
      (by rw [hr₁.objs nf hnfl (Nat.ne_of_lt hnfl)]; exact hfo) hfk with
    h | ⟨vs, s', hrun', hvs, hr', hc'⟩
  · revert h
    rcases run (iteratorToList n (callFunction (k + 1)) ⟨s.objs.size, .object nf⟩) s₁ with ⟨r, s''⟩
    intro h; simp only at h; subst h; trivial
  · rw [hrun']
    have hg := (hr₁.trans hr').grows (Nat.le_refl _)
    refine ⟨W, hg.step hs hc' (hr₁.trans hr').closures env sm inits (hr₁.trans hr').modules, rfl, hg, fun v hv => ?_⟩
    obtain ⟨x, rfl⟩ := hvs v hv
    exact ⟨⟨x, rfl⟩, trivial⟩

/-- Iterating a value of a type with an iteration element type. -/
theorem out_iterate {σ : List (String × Ty)} (hs : StoreOK W s) (hl : LibraryOK W s) {v : Value} {st u : Ty}
    (hv : ValueHasType W v (st.subst σ)) (hu : st.iterElem = some u)
    (k n : Nat) (env : EnvLoc) (sm : Summary) (inits : List String) :
    Out W s env sm inits (IterR W s (u.subst σ))
      (run (getIterator (callFunction (k + 1)) v >>= iteratorToList n (callFunction (k + 1))) s) := by
  cases st with
  | array t ro =>
    cases hu
    obtain ⟨l, rfl, hview⟩ := hv.arrayView hs
    exact out_iterate_view hs hl hview k n env sm inits
  | tuple ts ro =>
    cases hu
    obtain ⟨l, rfl, hview⟩ := hv.tupleView hs
    exact out_iterate_view hs hl hview k n env sm inits
  | string =>
    cases hu
    obtain ⟨x, rfl⟩ : ∃ x, v = .string x := by simpa [ValueHasType] using hv
    simpa [Ty.subst] using out_iterate_string hs hl x k n env sm inits
  | lit l =>
    cases l with
    | str x =>
      cases hu
      have hv' : v = .string x := by simpa [ValueHasType] using hv
      subst hv'
      simpa [Ty.subst] using out_iterate_string hs hl x k n env sm inits
    | _ => cases hu
  | _ => cases hu

end iterate

section lit

variable {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}

/-- What the elements of an array literal evaluate to: values of the element type. -/
def ElemsR (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (τ : Ty) (Φ' : Fl) :
    StoreTy → List (Option Value) → State → Prop :=
  fun W vals s => ∃ vs : List Value, vals = vs.map some ∧
    (∀ v ∈ vs, ValueHasType W v (τ.subst σ)) ∧
    (∀ v ∈ vs, v.Valid s) ∧ EnvMatches W s env Γ σ Φ'

theorem evalElems_spread {m : Nat} {e : Expr} {elems : List ArrayElem} :
    evalElems (m + 2) env (.spread e :: elems) =
      (evalExpr (m + 1) env e >>= fun v =>
        (getIterator (callFunction (m + 1)) v >>= iteratorToList (m + 1) (callFunction (m + 1))) >>=
        fun xs => evalElems (m + 1) env elems >>= fun r => pure (xs.map some ++ r)) := by
  simp only [evalElems, bind_assoc, pure_bind]

theorem safe_elems_array {P : Expr → Prop} {n : Nat} (ih : ∀ j ≤ n, ExprSafe P j) {τ : Ty} :
    ∀ (elems : List ArrayElem) {m : Nat} {Φ : Flow} {Φ' : Fl} {W : StoreTy} {s : State},
      m ≤ n + 1 → (∀ el ∈ elems, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e) →
      HasElems Γ (some Φ) elems τ Φ' → Γ.Covers (ArrayElem.summaries elems) → Typed W s env Γ σ Φ →
      Out W s env (ArrayElem.summaries elems) [] (ElemsR env Γ σ τ Φ') (run (evalElems m env elems) s)
  | [], m, Φ, Φ', W, s, _, _, hd, _, ht => by
    cases m with
    | zero => simp only [evalElems, run_throw]; trivial
    | succ m =>
      cases hd
      simp only [evalElems]
      exact Out.pure ht.store ⟨[], rfl, fun _ h => (by cases h), fun _ h => (by cases h), ht.flow⟩
  | el :: elems, m, Φ, Φ', W, s, hm, hP, hd, hc, ht => by
    obtain ⟨e, hel, hPe⟩ := hP el (by simp)
    have hP' : ∀ el ∈ elems, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e :=
      fun el h => hP el (List.mem_cons_of_mem _ h)
    cases m with
    | zero => simp only [evalElems, run_throw]; trivial
    | succ m =>
    have tail : ∀ {W₁ : StoreTy} {s₁ : State} {Φ₁ : Flow} (vs : List Value),
        HasElems Γ (some Φ₁) elems τ Φ' → Typed W₁ s₁ env Γ σ Φ₁ → Γ.Covers (ArrayElem.summaries elems) →
        (∀ v ∈ vs, ValueHasType W₁ v (τ.subst σ) ∧ v.Valid s₁) →
        Out W₁ s₁ env (ArrayElem.summaries elems ++ {}) [] (ElemsR env Γ σ τ Φ')
          (run (evalElems m env elems >>= fun r => pure (vs.map some ++ r)) s₁) := by
      intro W₁ s₁ Φ₁ vs hrest ht₁ hc₁ hvs
      refine Out.bind (sm₂ := {}) ht₁.store ht₁.env
        (safe_elems_array (n := n) ih elems (m := m) (by omega) hP' hrest hc₁ ht₁)
        (fun W₂ vals s₂ hst₂ ⟨ws, hws, htys, hvv, hfa⟩ => Out.pure hst₂.ok ?_)
      refine ⟨vs ++ ws, by simp [hws], fun w hw => ?_, fun w hw => ?_, hfa⟩
      · rcases List.mem_append.mp hw with hw | hw
        · exact ValueHasType.mono hst₂.ext _ (hvs w hw).1
        · exact htys w hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact Value.Valid.mono hst₂.preserves.objs_size (hvs w hw).2
        · exact hvv w hw
    rcases hel with rfl | rfl
    · simp only [evalElems, ArrayElem.summaries] at hc ⊢
      cases hd with
      | expr hde hsub hrest =>
        refine Out.bind_into (sm₂ := ArrayElem.summaries elems ++ {}) ht.store ht.env
          (ih m (by omega) hPe hde hc.left ht) (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (by simp) (by simp)
        obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
        rw [heq] at hrest
        have ho := tail [v] hrest (ht.next hst hf₁) hc.right (fun w hw => by
          simp only [List.mem_singleton] at hw
          subst hw
          exact ⟨hty.of_subtype (sub_subst σ _ _ hsub), hv⟩)
        simpa [bind_assoc, pure_bind] using ho
    · cases hd with
      | spread hde hu hsub hrest =>
        cases m with
        | zero => simp only [evalElems, evalExpr, run_bind, run_throw]; trivial
        | succ m =>
        rw [evalElems_spread]
        simp only [ArrayElem.summaries] at hc ⊢
        refine Out.bind_into (sm₂ := {} ++ (ArrayElem.summaries elems ++ {})) ht.store ht.env
          (ih (m + 1) (by omega) hPe hde hc.left ht) (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (by simp) (by simp)
        obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
        rw [heq] at hrest
        have ht₁ := ht.next hst hf₁
        refine Out.bind ht₁.store ht₁.env (out_iterate ht₁.store ht₁.library hty hu m (m + 1) env {} [])
          (fun W₂ xs s₂ hst₂ ⟨hW, hg, hxs⟩ => ?_)
        subst hW
        exact tail xs hrest ⟨ht₁.tvars, hst₂.ok, ht₁.library.step hst₂, hg.flowOK ht₁.flow, ht₁.closed,
          hst₂.closures ht₁.closures, ht₁.wf⟩ hc.right
          (fun x hx => ⟨(hxs x hx).1.of_subtype (sub_subst σ _ _ hsub), (hxs x hx).2⟩)

/-- An array literal of expression and spread elements, at an array type. -/
theorem safe_array_lit {P : Expr → Prop} {k : Nat} (ih : ∀ j ≤ k, ExprSafe P j) {elems : List ArrayElem}
    {Φ : Flow} {W : StoreTy} {s : State}
    (hP : ∀ el ∈ elems, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e) {τ : Ty} {Φ' : Fl}
    (hd : HasElems Γ (some Φ) elems τ Φ') (hc : Γ.Covers (Expr.array elems).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.array elems).summary [] (ExprR env Γ σ (.array τ false) Φ' Φ')
      (run (evalExpr (k + 1) env (.array elems)) s) := by
  rw [evalExpr_array]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env
    (safe_elems_array (n := k) ih elems (m := k) (by omega) hP hd hc ht)
    (fun W₁ vals s₁ hst ⟨vs, hvs, htys, hvv, hfa⟩ => ?_) (by simp) (by simp)
  subst hvs
  have hs₁ := hst.ok
  have hlib := ht.library.step hst
  by_cases hbig : vs.length > 4294967295
  · simp only [List.length_map, hbig, ↓reduceIte, run_bind, run_throw]; trivial
  have hl' : vs.length ≤ 2^32 - 1 := by omega
  rw [run_array_alloc _ hl']
  have hcells := cells_dense hs₁ hlib.toRealmOK hl' hvv
  let s₂ : State := { s₁ with objs := s₁.objs.push (denseArray s₁.intrinsics.arrayPrototype vs) }
  have hd' : ObjOK (W₁.withObj s₁.objs.size (.array (τ.subst σ))) s₂ (denseArray s₁.intrinsics.arrayPrototype vs)
      (.array (τ.subst σ)) :=
    ObjOK.dense_array hl' fun v hv => ValueHasType.mono (StoreTy.withObj_ext hs₁.objs_none) _ (htys v hv)
  refine ⟨_, Step.alloc_storage hs₁ hcells (fun _ h => by simp [denseArray, Logic.arrayPrefix] at h) rfl hd', ?_⟩
  obtain ⟨Φ₂, rfl, hf₂⟩ := hfa.some_of
  refine ⟨by simp [Value.Valid] <;> lomega, ?_, ?_⟩
  · rw [Ty.subst_array]
    exact ⟨_, .array (τ.subst σ), rfl, by simp [StoreTy.withObj], sub_refl _⟩
  · simp only [ite_self]
    exact ((Grows.push s₁ _).flowOK hf₂).withObj hs₁.objs_none

end lit

end JS.Types
