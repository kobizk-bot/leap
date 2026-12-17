import JS.Types.Safety.Decls

/-!
# Binding patterns

A binding pattern of the fragment binds a value of the type the judgment binds it at: a name is
initialized; a default is evaluated when the value is `undefined`; an array pattern iterates its
source, an array, tuple or string, binding each element to its pattern, skipping holes, and its
rest pattern to a new array of the remaining elements; an object pattern binds the properties it
names. Evaluation between the iterator's steps keeps the iterator, which the store typing does
not type, so outcomes inside an array pattern are stated from before the iterator's allocation.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

/-! ## Evaluation -/

/-- The properties of an object pattern without rest, with the keys bound so far. -/
def propLoop (k : Nat) (env : EnvLoc) (v : Value) : List (PropName × Pattern) → List PropertyKey →
    M (List PropertyKey)
  | [], used => pure used
  | (key, q) :: ps, used => do
    let kk ← evalPropName k env key
    bindPattern k env .init q (← getV (callFunction k) v kk)
    propLoop k env v ps (used ++ [kk])

section eqns

variable {k : Nat} {env : EnvLoc}

theorem forIn_propLoop {v : Value} : ∀ (ps : List (PropName × Pattern)) (used : List PropertyKey),
    forIn ps used (fun (x : PropName × Pattern) __s => do
      let k_1 ← evalPropName k env x.fst
      let __do_lift ← getV (callFunction k) v k_1
      bindPattern k env .init x.snd __do_lift
      pure (ForInStep.yield (__s ++ [k_1]))) = propLoop k env v ps used
  | [], _ => rfl
  | p :: ps, used => by simp only [List.forIn_cons, propLoop, bind_assoc, pure_bind, forIn_propLoop ps]

theorem bindPattern_object_of {props : List (PropName × Pattern)} {v : Value} (hu : v ≠ .undefined)
    (hn : v ≠ .null) :
    bindPattern (k + 1) env .init (.object props none) v = (propLoop k env v props [] >>= fun _ => pure ()) := by
  simp only [bindPattern, forIn_propLoop]
  cases v <;> simp_all

theorem bindPattern_object_nullish {props : List (PropName × Pattern)} {v : Value}
    (h : v = .undefined ∨ v = .null) :
    ∃ msg, bindPattern (k + 1) env .init (.object props none) v = ((throwError .type msg : M Unit) >>= fun _ =>
      propLoop k env v props [] >>= fun _ => pure ()) := by
  rcases h with rfl | rfl <;> exact ⟨_, by simp only [bindPattern, forIn_propLoop]; rfl⟩

theorem bindPattern_default_undefined {p : Pattern} {d : Expr} :
    bindPattern (k + 1) env .init (.default p d) .undefined =
      (evalNamed k env d p.name >>= bindPattern k env .init p) := by
  simp only [bindPattern]; rfl

theorem bindPattern_default_of {p : Pattern} {d : Expr} {v : Value} (hv : v ≠ .undefined) :
    bindPattern (k + 1) env .init (.default p d) v = bindPattern k env .init p v := by
  simp only [bindPattern]
  split
  · rename_i h; cases v <;> simp_all
  · simp

end eqns

/-! ## Patterns -/

/-- Patterns of the fragment bind values of the types the judgment binds them at, with fuel `k`. -/
def PatternSafe (k : Nat) : Prop :=
  ∀ {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc} {p : Pattern} {τ : Ty} {n : Nat} {Ψ : Flow} {Φ' : Fl}
    {W : StoreTy} {s : State} {v : Value}, p.inFragment = true → BindsPattern Γ (some Ψ) p τ n Φ' →
    Γ.Covers p.summary → Typed W s env Γ σ Ψ → ValueHasType W v (τ.subst σ) → v.Valid s → MinLen s τ v n →
    DeclaredIn s env p.names →
    Out W s env p.summary p.names (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env p.names ∧
      (p.containsExpression = false → NoNew s s'))
      (run (bindPattern k env .init p v) s)

section patterns

variable {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc} {Φ' : Fl}

/-- The rest pattern of an array pattern bound to a new array of the rest values. -/
theorem safe_allocRest {k : Nat} (ih : PatternSafe k) {W : StoreTy} {s : State} {Ψ : Flow} {p : Pattern} {u : Ty}
    (ht : Typed W s env Γ σ Ψ) (hfr : p.inFragment = true) (hb : BindsPattern Γ (some Ψ) p (.array u false) 0 Φ')
    (hc : Γ.Covers p.summary) (hdecl : DeclaredIn s env p.names) (vs : List Value)
    (hvs : ∀ v ∈ vs, ValueHasType W v (u.subst σ) ∧ v.Valid s) :
    Out W s env p.summary p.names (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env p.names ∧
      (p.containsExpression = false → NoNew s s'))
      (run (do let l ← allocArray vs; bindPattern k env .init p (.object l)) s) := by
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
  have h₁ : Step W s _ _ env {} p.names :=
    Step.alloc_storage hs hcells (fun _ h => by simp [Logic.denseArray, Logic.arrayPrefix] at h) rfl hd
  have ht₁ : Typed _ _ env Γ σ Ψ := ht.next h₁ (((Grows.push s _).flowOK ht.flow).withObj hs.objs_none)
  refine Out.after_step hs ht.env h₁ ((ih hfr hb hc ht₁ ?_ (by simp [Value.Valid]) MinLen.zero
    (hdecl.preserve h₁.preserves)).mono (fun _ h => h) (fun h => h) (fun _ h => h)
      fun _ _ _ _ ⟨hf, hi, hn⟩ => ⟨hf, hi, fun h => (NoNew.push s _ (fun _ h => by
        simp [Logic.denseArray, Logic.arrayPrefix] at h)).trans (hn h)⟩)
  rw [Ty.subst_array]
  exact ⟨_, .array (u.subst σ), rfl, by simp [StoreTy.withObj], sub_refl _⟩

/-- The properties of an object pattern bound to the properties of a value of an object type. -/
theorem safe_propLoop {k : Nat} (ih : PatternSafe k) {v : Value} {τ : Ty} :
    ∀ (ps : List (PropName × Pattern)) (used : List PropertyKey) (Ψ : Flow) (W : StoreTy) (s : State),
    Pattern.propsInFragment ps = true → BindsProps Γ (some Ψ) τ ps Φ' → Γ.Covers (Pattern.propSummaries ps) →
    Typed W s env Γ σ Ψ → ValueHasType W v (τ.subst σ) → DeclaredIn s env (Pattern.propNames ps) →
    Out W s env (Pattern.propSummaries ps) (Pattern.propNames ps)
      (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env (Pattern.propNames ps) ∧
        (Pattern.propsContainExpression ps = false → NoNew s s'))
      (run (propLoop k env v ps used) s)
  | [], used, Ψ, W, s, _, hb, _, ht, _, _ => by
    cases hb
    exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Ψ) ∧ InitIn s env (Pattern.propNames []) ∧ _ from
      ⟨ht.flow, InitIn.nil ht.env, fun _ => NoNew.refl s⟩)
  | (key, q) :: ps, used, Ψ, W, s, hfr, hb, hc, ht, hv, hdecl => by
    cases hb with
    | cons hkey hrf hbq hrest =>
    rename_i kstr name ρ Φ₁
    simp only [Pattern.propsInFragment, Bool.and_eq_true] at hfr
    have hsum : Pattern.propSummaries ((.lit kstr, q) :: ps) = {} ++ q.summary ++ Pattern.propSummaries ps := by
      simp [Pattern.propSummaries, PropName.summary]
    have hnames : Pattern.propNames ((.lit kstr, q) :: ps) = q.names ++ Pattern.propNames ps := rfl
    rw [hsum] at hc ⊢
    rw [hnames] at hdecl ⊢
    cases k with
    | zero => simp [propLoop, evalPropName, run_throw]; trivial
    | succ m =>
    obtain ⟨u, hr, hu, hut⟩ := readField_getV (call := callFunction (m + 1)) ht.store hv hrf
    have hrun : run (propLoop (m + 1) env v ((.lit kstr, q) :: ps) used) s =
        run (bindPattern (m + 1) env .init q u >>= fun _ => propLoop (m + 1) env v ps (used ++ [(kstr : PropertyKey)])) s := by
      simp only [propLoop, evalPropName, run_bind, run_pure, keyName_key hkey, hr]
    rw [hrun]
    refine (Out.bind ht.store ht.env ((ih hfr.1 hbq hc.left.right ht hut hu MinLen.zero
      (hdecl.sub fun _ h => List.mem_append_left _ h)).mono (fun _ h => h) (fun h => h)
      (fun _ h => List.mem_append_left _ h) (fun _ _ _ _ h => h)) (fun W₁ _ s₁ hst ⟨hf₁, hi₁, hn₁⟩ => ?_)).mono
      (fun _ h => by simpa using h) (fun h => by simpa using h) (fun _ h => h) (fun _ _ _ _ h => h)
    obtain ⟨Ψ₁, rfl, hf₁'⟩ := hf₁.some_of
    exact (safe_propLoop ih ps _ Ψ₁ W₁ s₁ hfr.2 hrest hc.right (ht.next hst hf₁') (ValueHasType.mono hst.ext _ hv)
      ((hdecl.preserve hst.preserves).sub fun _ h => List.mem_append_right _ h)).mono (fun _ h => h) (fun h => h)
      (fun _ h => List.mem_append_right _ h)
      (fun _ _ _ hst' ⟨hf, hi, hn⟩ => ⟨hf, (hi₁.preserve hst'.preserves).append hi, fun h => by
        simp only [Pattern.propsContainExpression, Bool.or_eq_false_iff] at h
        exact (hn₁ h.1).trans (hn h.2)⟩)

end patterns

section loops

variable {W₀ : StoreTy} {s₀ : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Ψ₀ : Flow}
  {sm : Summary} {inits : List String} {it nf : Loc} {src : Ty} {v₀ : Value} {n : Nat} {rest : Option Pattern}
  {Φ' : Fl}

/-- The elements of an array pattern after GetIterator, from a base. -/
theorem safe_patLoop {k : Nat} (ih : PatternSafe (k + 1)) (hT : Typed W₀ s₀ env Γ σ Ψ₀) :
    ∀ (es : List (Option Pattern)) (i : Nat) (Ψ : Flow) (d : Bool) (W : StoreTy) (s : State) (pre : List String),
    InitIn s env pre → Pattern.elemsInFragment es = true → BindsElems Γ (some Ψ) src n i es rest Φ' →
    (Pattern.optSummaries es).Within sm → Γ.Covers (Pattern.optSummaries es) →
    Base W₀ s₀ env sm inits it W s → FlowOK W s env Γ σ Ψ →
    (d = false → PatAt W s it nf σ src v₀ n i) →
    (∀ j, i ≤ j → d = true → ValueHasType W .undefined (elemTy σ src n j)) →
    DeclaredIn s env (Pattern.optNames es) → (∀ x ∈ Pattern.optNames es, x ∈ inits) →
    BOut W₀ s₀ env sm inits it (fun W' d' s' => ∃ Ψ', BindsElems Γ (some Ψ') src n (i + es.length) [] rest Φ' ∧
      FlowOK W' s' env Γ σ Ψ' ∧ (d' = false → PatAt W' s' it nf σ src v₀ n (i + es.length)) ∧
      (∀ j, i + es.length ≤ j → d' = true → ValueHasType W' .undefined (elemTy σ src n j)) ∧
      InitIn s' env (pre ++ Pattern.optNames es) ∧ (Pattern.elemsContainExpression es = false → NoNew s s'))
      (run (patLoop (k + 1) env ⟨it, .object nf⟩ es d) s)
  | [], i, Ψ, d, W, s, pre, hpre, _, hb, _, _, hbase, hf, hsrc, hund, _, _ => by
    simp only [patLoop, run_pure]
    exact ⟨W, hbase, Ψ, hb, hf, hsrc, hund, by simpa [Pattern.optNames] using hpre, fun _ => NoNew.refl s⟩
  | none :: es, i, Ψ, d, W, s, pre, hpre, hfr, hb, hw, hc, hbase, hf, hsrc, hund, hdecl, hin => by
    cases hb with
    | hole hrest =>
    have hstep : ∃ d' s₁, run (skipUnlessDone (callFunction (k + 1)) ⟨it, .object nf⟩ d) s = (.ok d', s₁) ∧
        Base W₀ s₀ env sm inits it W s₁ ∧ FlowOK W s₁ env Γ σ Ψ ∧ s₁.envs = s.envs ∧
        (d' = false → PatAt W s₁ it nf σ src v₀ n (i + 1)) ∧
        (∀ j, i + 1 ≤ j → d' = true → ValueHasType W .undefined (elemTy σ src n j)) ∧ NoNew s s₁ := by
      cases d with
      | true =>
        exact ⟨true, s, by simp [skipUnlessDone, run_pure], hbase, hf, rfl, by simp,
          fun j hj _ => hund j (by omega) rfl, NoNew.refl s⟩
      | false =>
        obtain ⟨x, s₁, hrun, hskip⟩ := (hsrc rfl).2.skip k
        rcases (hsrc rfl).stepBase hbase k with ⟨x', s₁', hrun', _, _, hpat, hb₁, he₁, hk₁, hc₁⟩ |
            ⟨s₁', hrun', hu, hb₁, he₁, hk₁, hc₁⟩
        · rw [hrun] at hrun'
          simp only [Prod.mk.injEq, Except.ok.injEq] at hrun'
          obtain ⟨rfl, rfl⟩ := hrun'
          exact ⟨false, _, by simpa using hskip, hb₁, hf.of_envs he₁ hk₁, he₁, fun _ => hpat, by simp,
            ⟨hc₁, by rw [he₁]⟩⟩
        · rw [hrun] at hrun'
          simp only [Prod.mk.injEq, Except.ok.injEq] at hrun'
          obtain ⟨rfl, rfl⟩ := hrun'
          exact ⟨true, _, by simpa using hskip, hb₁, hf.of_envs he₁ hk₁, he₁, by simp,
            fun j hj _ => hu j (by omega), ⟨hc₁, by rw [he₁]⟩⟩
    obtain ⟨d', s₁, hrun₁, hb₁, hf₁, he₁, hsrc₁, hund₁, hn₁⟩ := hstep
    have hnames : Pattern.optNames (none :: es) = Pattern.optNames es := by
      simp [Pattern.optNames, Pattern.restNames]
    have hsum : Pattern.optSummaries (none :: es) = {} ++ Pattern.optSummaries es := by
      simp [Pattern.optSummaries, Pattern.optSummary]
    rw [hnames] at hdecl hin ⊢
    rw [hsum] at hw hc
    simp only [Pattern.elemsInFragment, Pattern.optInFragment, Bool.true_and] at hfr
    have hpre₁ : InitIn s₁ env pre := by
      obtain ⟨e, he, hx'⟩ := hpre
      exact ⟨e, by rw [env?_of_envs he₁]; exact he, hx'⟩
    have hdecl₁ : DeclaredIn s₁ env (Pattern.optNames es) := by
      obtain ⟨e, he, hd⟩ := hdecl
      exact ⟨e, by rw [env?_of_envs he₁]; exact he, hd⟩
    have hrec := safe_patLoop ih hT es (i + 1) Ψ d' W s₁ pre hpre₁ hfr hrest
      ⟨fun x h => hw.1 x (by simpa using h), fun h => hw.2 (by simpa using h)⟩ hc.right hb₁ hf₁ hsrc₁ hund₁ hdecl₁ hin
    have hrun : run (patLoop (k + 1) env ⟨it, .object nf⟩ (none :: es) d) s =
        run (patLoop (k + 1) env ⟨it, .object nf⟩ es d') s₁ := by
      simp only [patLoop, run_bind, hrun₁]
    rw [hrun, show i + (none :: es).length = i + 1 + es.length by simp; omega]
    exact hrec.mono fun _ _ _ _ ⟨Ψ', h1, h2, h3, h4, h5, h6⟩ => ⟨Ψ', h1, h2, h3, h4, h5, fun h =>
      hn₁.trans (h6 (by simpa [Pattern.elemsContainExpression] using h))⟩
  | some q :: es, i, Ψ, d, W, s, pre, hpre, hfr, hb, hw, hc, hbase, hf, hsrc, hund, hdecl, hin => by
    cases hb with
    | elem hτ hbp hrest =>
    rename_i τ Φ₁
    have hety : elemTy σ src n i = τ.subst σ := by simp [elemTy, hτ]
    have hstep : ∃ val d' s₁, run (stepUnlessDone (callFunction (k + 1)) ⟨it, .object nf⟩ d) s =
          (.ok (val, d'), s₁) ∧
        ValueHasType W val (τ.subst σ) ∧ val.Valid s₁ ∧ Base W₀ s₀ env sm inits it W s₁ ∧
        FlowOK W s₁ env Γ σ Ψ ∧ s₁.envs = s.envs ∧
        (d' = false → PatAt W s₁ it nf σ src v₀ n (i + 1)) ∧
        (∀ j, i + 1 ≤ j → d' = true → ValueHasType W .undefined (elemTy σ src n j)) ∧ NoNew s s₁ := by
      cases d with
      | true =>
        exact ⟨.undefined, true, s, by simp [stepUnlessDone, run_pure], hety ▸ hund i (Nat.le_refl _) rfl,
          trivial, hbase, hf, rfl, by simp, fun j hj _ => hund j (by omega) rfl, NoNew.refl s⟩
      | false =>
        rcases (hsrc rfl).stepBase hbase k with ⟨v, s₁, hrun, hv, hvv, h₁, hb₁, he₁, hk₁, hc₁⟩ |
            ⟨s₁, hrun, hu, hb₁, he₁, hk₁, hc₁⟩
        · exact ⟨v, false, s₁, by simp [stepUnlessDone, run_bind, hrun, run_pure], hety ▸ hv, hvv, hb₁,
            hf.of_envs he₁ hk₁, he₁, fun _ => h₁, by simp, ⟨hc₁, by rw [he₁]⟩⟩
        · exact ⟨.undefined, true, s₁, by simp [stepUnlessDone, run_bind, hrun, run_pure],
            hety ▸ hu i (Nat.le_refl _), trivial, hb₁, hf.of_envs he₁ hk₁, he₁, by simp, fun j hj _ => hu j (by omega),
            ⟨hc₁, by rw [he₁]⟩⟩
    obtain ⟨val, d', s₁, hrun₁, hval, hvv, hb₁, hf₁, he₁, hsrc₁, hund₁, hn₁⟩ := hstep
    have hnames : Pattern.optNames (some q :: es) = q.names ++ Pattern.optNames es := by
      simp [Pattern.optNames, Pattern.restNames]
    have hsum : Pattern.optSummaries (some q :: es) = q.summary ++ Pattern.optSummaries es := by
      simp [Pattern.optSummaries, Pattern.optSummary]
    rw [hnames] at hdecl hin ⊢
    rw [hsum] at hw hc
    simp only [Pattern.elemsInFragment, Pattern.optInFragment, Bool.and_eq_true] at hfr
    have hpre₁ : InitIn s₁ env pre := by
      obtain ⟨e, he, hx'⟩ := hpre
      exact ⟨e, by rw [env?_of_envs he₁]; exact he, hx'⟩
    have hdecl₁ : DeclaredIn s₁ env (q.names ++ Pattern.optNames es) := by
      obtain ⟨e, he, hd⟩ := hdecl
      exact ⟨e, by rw [env?_of_envs he₁]; exact he, hd⟩
    have ht₁ : Typed W s₁ env Γ σ Ψ :=
      ⟨hT.tvars, hb₁.step.ok, hb₁.lib, hf₁, hT.closed, hb₁.step.closures hT.closures, hT.wf⟩
    have hq := ih hfr.1 hbp hc.left ht₁ hval hvv MinLen.zero (hdecl₁.sub fun _ h => List.mem_append_left _ h)
    have hwq : q.summary.Within sm :=
      ⟨fun x h => hw.1 x (by simp [h]), fun h => hw.2 (by simp [h])⟩
    have hbo := hb₁.out hq hwq (fun x h => hin x (List.mem_append_left _ h))
    have hclose : BOut W₀ s₀ env sm inits it
        (fun W' _ s' => Step W s₁ W' s' env q.summary q.names ∧
          (EnvMatches W' s' env Γ σ Φ₁ ∧ InitIn s' env q.names ∧ (q.containsExpression = false → NoNew s₁ s')))
        (run (closeUnlessDone (callFunction (k + 1)) ⟨it, .object nf⟩ d' (bindPattern (k + 1) env .init q val)) s₁) := by
      cases d' with
      | true => simpa [closeUnlessDone] using hbo
      | false =>
        simp only [closeUnlessDone, Bool.false_eq_true, ↓reduceIte]
        exact BOut.closeAbrupt hb₁.lib (hsrc₁ rfl) hq hbo
    have hrun : run (patLoop (k + 1) env ⟨it, .object nf⟩ (some q :: es) d) s =
        run (closeUnlessDone (callFunction (k + 1)) ⟨it, .object nf⟩ d' (bindPattern (k + 1) env .init q val) >>=
          fun _ => patLoop (k + 1) env ⟨it, .object nf⟩ es d') s₁ := by
      simp only [patLoop, run_bind, hrun₁]
    rw [hrun]
    refine BOut.bind hclose (fun W₂ _ s₂ hb₂ ⟨hst, hf₂, hi₂, hn₂⟩ => ?_)
    obtain ⟨Ψ₁, rfl, hf₂'⟩ := hf₂.some_of
    have hrec := safe_patLoop ih hT es (i + 1) Ψ₁ d' W₂ s₂ (pre ++ q.names)
      ((hpre₁.preserve hst.preserves).append hi₂) hfr.2 hrest
      ⟨fun x h => hw.1 x (by simp [h]), fun h => hw.2 (by simp [h])⟩ hc.right hb₂ hf₂'
      (fun h => (hsrc₁ h).after hst) (fun j hj h => ValueHasType.mono hst.ext _ (hund₁ j hj h))
      ((hdecl₁.preserve hst.preserves).sub fun _ h => List.mem_append_right _ h)
      (fun x h => hin x (List.mem_append_right _ h))
    rw [show i + (some q :: es).length = i + 1 + es.length by simp; omega]
    exact hrec.mono fun _ _ _ _ ⟨Ψ', h1, h2, h3, h4, h5, h6⟩ => ⟨Ψ', h1, h2, h3, h4, by simpa using h5, fun h => by
      simp only [Pattern.elemsContainExpression, Bool.or_eq_false_iff] at h
      exact hn₁.trans ((hn₂ h.1).trans (h6 h.2))⟩

/-- The rest element of an array pattern, from a base: its pattern bound to a new array of the
remaining elements, or the iterator closed when it is not done. -/
theorem safe_patRest {k : Nat} (ih : PatternSafe (k + 1)) (hT : Typed W₀ s₀ env Γ σ Ψ₀) {i : Nat} {Ψ : Flow}
    {d : Bool} {W : StoreTy} {s : State} {pre : List String} (hpre : InitIn s env pre)
    (hfr : Pattern.optInFragment rest = true) (hb : BindsElems Γ (some Ψ) src n i [] rest Φ')
    (hw : (Pattern.optSummary rest).Within sm) (hc : Γ.Covers (Pattern.optSummary rest))
    (hbase : Base W₀ s₀ env sm inits it W s) (hf : FlowOK W s env Γ σ Ψ)
    (hsrc : d = false → PatAt W s it nf σ src v₀ n i) (hdecl : DeclaredIn s env (Pattern.restNames rest))
    (hin : ∀ x ∈ Pattern.restNames rest, x ∈ inits) :
    BOut W₀ s₀ env sm inits it
      (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env (pre ++ Pattern.restNames rest) ∧
        (Pattern.restContainsExpression rest = false → NoNew s s'))
      (run (patRest (k + 1) env ⟨it, .object nf⟩ rest d) s) := by
  have ht : Typed W s env Γ σ Ψ :=
    ⟨hT.tvars, hbase.step.ok, hbase.lib, hf, hT.closed, hbase.step.closures hT.closures, hT.wf⟩
  cases rest with
  | none =>
    cases hb
    cases d with
    | true =>
      simp only [patRest, ↓reduceIte, run_pure]
      exact ⟨W, hbase, hf, by simpa [Pattern.restNames] using hpre, fun _ => NoNew.refl s⟩
    | false =>
      simp only [patRest, Bool.false_eq_true, ↓reduceIte]
      rw [(hsrc rfl).2.close hbase.lib]
      exact ⟨W, hbase, hf, by simpa [Pattern.restNames] using hpre, fun _ => NoNew.refl s⟩
  | some p =>
    cases hb with
    | rest hu hbr =>
    rename_i u
    simp only [Pattern.optInFragment] at hfr
    simp only [Pattern.optSummary] at hw hc
    simp only [Pattern.restNames] at hdecl hin ⊢
    have hrestTy : restTy σ src i = u.subst σ := by simp [restTy, hu]
    have fin : ∀ {W₁ : StoreTy} {s₁ : State} (vs : List Value), Base W₀ s₀ env sm inits it W₁ s₁ →
        Typed W₁ s₁ env Γ σ Ψ → InitIn s₁ env pre → DeclaredIn s₁ env p.names →
        (∀ v ∈ vs, ValueHasType W₁ v (u.subst σ) ∧ v.Valid s₁) → NoNew s s₁ →
        BOut W₀ s₀ env sm inits it
          (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env (pre ++ p.names) ∧
            (p.containsExpression = false → NoNew s s'))
          (run (do let l ← allocArray vs; bindPattern (k + 1) env .init p (.object l)) s₁) := by
      intro W₁ s₁ vs hb₁ ht₁ hpre₁ hdecl₁ hvs hn₁
      exact (hb₁.out (safe_allocRest ih ht₁ hfr hbr hc hdecl₁ vs hvs) hw hin).mono
        fun _ _ _ _ ⟨hst, hf', hi', hn'⟩ => ⟨hf', (hpre₁.preserve hst.preserves).append hi', fun h => hn₁.trans (hn' h)⟩
    cases d with
    | true =>
      simp only [patRest, ↓reduceIte, run_bind, run_pure]
      exact fin [] hbase ht hpre hdecl (by simp) (NoNew.refl s)
    | false =>
      simp only [patRest, Bool.false_eq_true, ↓reduceIte]
      rw [run_bind]
      rcases (hsrc rfl).2.toList k (k + 1) hbase with hfuel | ⟨vs, s₃, hrun₃, hvs, hb₃, he₃, _, hk₃, hc₃⟩
      · revert hfuel
        rcases run (iteratorToList (k + 1) (callFunction (k + 1)) ⟨it, .object nf⟩) s with ⟨r, s'⟩
        intro h; simp only at h; subst h; trivial
      · rw [hrun₃]
        dsimp only
        have hpre₃ : InitIn s₃ env pre := by
          obtain ⟨e, he, hx⟩ := hpre
          exact ⟨e, by rw [env?_of_envs he₃]; exact he, hx⟩
        have hdecl₃ : DeclaredIn s₃ env p.names := by
          obtain ⟨e, he, hd⟩ := hdecl
          exact ⟨e, by rw [env?_of_envs he₃]; exact he, hd⟩
        exact fin vs hb₃ ⟨hT.tvars, hb₃.step.ok, hb₃.lib, hf.of_envs he₃ hk₃, hT.closed,
          hb₃.step.closures hT.closures, hT.wf⟩ hpre₃ hdecl₃
          (fun v hv => ⟨hrestTy ▸ (hvs v hv).1, (hvs v hv).2⟩) ⟨hc₃, by rw [he₃]⟩

end loops

/-- Patterns of the fragment bind values of the types the judgment binds them at. -/
theorem safe_bindPattern : ∀ k, (∀ j < k, ExprSafe FragmentExpr j) → PatternSafe k
  | 0, _ => by
    intro _ _ _ _ _ _ _ _
    simp only [bindPattern, run_throw]; trivial
  | k + 1, ihe => by
    have ih : PatternSafe k := safe_bindPattern k (fun j hj => ihe j (by omega))
    rename_i Γ σ env p τ n Ψ Φ' W s v
    intro hfr hb hc ht hv hvv hn hdecl
    cases hb with
    | ident hx hsub _ =>
      rename_i x vt
      rw [bindPattern_ident]
      obtain ⟨e, he, hd⟩ := hdecl
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hd x (by simp [Pattern.names]))
      have hout := initializeBinding_out ht hx ⟨e, he, hd⟩ hv hsub hvv
      have hrun := Logic.run_initializeBinding (v := v) he hb
      rw [hrun] at hout ⊢
      obtain ⟨W', hst, hf, hi⟩ := hout
      exact ⟨W', hst.mono (fun _ h => by simp at h) (fun h => by simp at h) (fun _ h => h), hf, hi,
        fun _ => NoNew.write⟩
    | default hd hbp =>
      rename_i dflt δ t f q
      simp only [Pattern.inFragment, Bool.and_eq_true] at hfr
      have hsum : (Pattern.default q dflt).summary = q.summary ++ dflt.summary := by simp [Pattern.summary]
      have hnames : (Pattern.default q dflt).names = q.names := rfl
      rw [hsum] at hc ⊢
      rw [hnames] at hdecl ⊢
      by_cases hu : v = .undefined
      · subst hu
        rw [bindPattern_default_undefined]
        cases k with
        | zero => simp [evalNamed, run_throw]; trivial
        | succ m =>
        have ihn : NamedSafe FragmentExpr m := namedSafe (ihe m (by omega))
        refine (Out.bind ht.store ht.env ((ihn q.name hfr.2 hd hc.right ht).mono (fun _ h => h) (fun h => h)
          (fun _ h => by simp at h) (fun _ _ _ _ h => h)) (fun W₁ v₁ s₁ hst ⟨hvv₁, hty₁, hf₁⟩ => ?_)).mono
          (fun _ h => by simp only [Summary.append_assigned, List.mem_append] at h ⊢; exact h.symm)
          (fun h => by simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢; exact h.symm)
          (fun _ h => h) (fun _ _ _ _ h => h)
        obtain ⟨Ψj, heq, hfj⟩ := (EnvMatches.join_right (some Ψ) (hf₁.val hst.ok) hst.ok).some_of
        rw [heq] at hbp
        exact (ih hfr.1 hbp hc.left (ht.next hst hfj) (ValueHasType.subst_join_iff.mpr (.inr hty₁)) hvv₁
          MinLen.zero (hdecl.preserve hst.preserves)).mono (fun _ h => h) (fun h => h) (fun _ h => h)
          fun _ _ _ _ ⟨hf, hi, _⟩ => ⟨hf, hi, fun h => by simp [Pattern.containsExpression] at h⟩
      · rw [bindPattern_default_of hu]
        obtain ⟨Ψj, heq, hfj⟩ := (EnvMatches.join_left (Fl.val t f)
          (show EnvMatches W s env Γ σ (some Ψ) from ht.flow) ht.store).some_of
        rw [heq] at hbp
        exact (ih hfr.1 hbp hc.left { ht with flow := hfj }
          (ValueHasType.subst_join_iff.mpr (.inl (hv.subst_defined hu))) hvv MinLen.zero hdecl).mono
          (fun _ h => by simp [h]) (fun h => by simp [h]) (fun _ h => h)
          fun _ _ _ _ ⟨hf, hi, _⟩ => ⟨hf, hi, fun h => by simp [Pattern.containsExpression] at h⟩
    | array hr hbe =>
      rename_i elems rest
      simp only [Pattern.inFragment, Bool.and_eq_true] at hfr
      have hsum : (Pattern.array elems rest).summary = Pattern.optSummaries elems ++ Pattern.optSummary rest := by
        simp [Pattern.summary]
      have hnames : (Pattern.array elems rest).names = Pattern.optNames elems ++ Pattern.restNames rest := rfl
      cases k with
      | zero => rw [bindPattern_array, run_bind, run_getIterator_zero ht.store ht.library hv hr]; trivial
      | succ m =>
      rw [bindPattern_array, run_bind]
      obtain ⟨nf, o, hrun, hk, _, hpat⟩ := PatAt.start ht.store ht.library hv hr hn m
      rw [hrun]
      dsimp only
      have hbase : Base W s env (Pattern.array elems rest).summary (Pattern.array elems rest).names s.objs.size W
          { s with objs := s.objs.push o } :=
        ⟨ht.store, ht.library, ht.env, (Grows.push s o).step ht.store hpat.2.2.1 (ClosuresFrom.push s o hk) env _ _,
          Nat.le_refl _, ht.store.objs_none, by simp⟩
      have hdecl₁ : DeclaredIn { s with objs := s.objs.push o } env (Pattern.array elems rest).names := by
        obtain ⟨e, he, hd⟩ := hdecl
        exact ⟨e, he, hd⟩
      rw [hsum] at hc
      have hloop := safe_patLoop (k := m) ih ht elems 0 Ψ false W _ []
        (InitIn.nil (s := { s with objs := s.objs.push o }) ht.env) hfr.1 hbe
        ⟨fun x h => by rw [hsum]; simp [h], fun h => by rw [hsum]; simp [h]⟩ hc.left hbase
        ((Grows.push s o).flowOK ht.flow) (fun _ => hpat) (by simp)
        (hdecl₁.sub fun x hx => by rw [hnames]; exact List.mem_append_left _ hx)
        (fun x hx => by rw [hnames]; exact List.mem_append_left _ hx)
      refine (BOut.bind hloop (fun W₂ d s₂ hb₂ ⟨Ψ', hb', hf', hsrc', _, hinit', hn₂⟩ => ?_)).out
      simp only [Nat.zero_add] at hb' hsrc'
      exact (safe_patRest ih ht hinit' hfr.2 hb' ⟨fun x h => by rw [hsum]; simp [h], fun h => by rw [hsum]; simp [h]⟩
        hc.right hb₂ hf' hsrc' ((hdecl.preserve hb₂.step.preserves).sub fun x hx => by
          rw [hnames]; exact List.mem_append_right _ hx)
        (fun x hx => by rw [hnames]; exact List.mem_append_right _ hx)).mono
        fun _ _ _ _ ⟨hf, hi, hn⟩ => ⟨hf, by rw [hnames]; simpa using hi, fun h => by
          simp only [Pattern.containsExpression, Bool.or_eq_false_iff] at h
          exact (NoNew.push s o hk).trans ((hn₂ h.1).trans (hn h.2))⟩
    | object hbp =>
      rename_i props
      simp only [Pattern.inFragment] at hfr
      have hsum : (Pattern.object props none).summary = Pattern.propSummaries props := by simp [Pattern.summary]
      have hnames : (Pattern.object props none).names = Pattern.propNames props := by simp [Pattern.names]
      rw [hsum] at hc ⊢
      rw [hnames] at hdecl ⊢
      by_cases hnul : v = .undefined ∨ v = .null
      · obtain ⟨msg, heq⟩ := bindPattern_object_nullish (k := k) (env := env) (props := props) hnul
        rw [heq]
        exact (Out.bind (sm₂ := {}) ht.store ht.env (Out.throwError (R := fun _ _ _ => False) ht.store
          ht.library.toRealmOK .type msg) (fun _ _ _ _ h => h.elim)).mono (fun _ h => by simpa using h)
          (fun h => by simpa using h) (fun _ h => h) (fun _ _ _ _ h => h)
      · rw [not_or] at hnul
        rw [bindPattern_object_of hnul.1 hnul.2]
        exact (Out.bind (sm₂ := {}) ht.store ht.env (safe_propLoop ih props [] Ψ W s hfr hbp hc ht hv hdecl)
          (fun W₁ _ s₁ hst ⟨hf, hi, hn⟩ => Out.pure hst.ok ⟨hf, hi, fun h => hn (by
            simpa [Pattern.containsExpression] using h)⟩)).mono (fun _ h => by simpa using h)
          (fun h => by simpa using h) (fun _ h => h) (fun _ _ _ _ h => h)

/-! ## Boundnames -/

mutual

theorem Pattern.boundNames_eq : ∀ p : Pattern, p.boundNames = p.names
  | .ident _ => rfl
  | .array elems rest => by
    simp only [Pattern.boundNames, Pattern.names, Pattern.elemsBoundNames_eq elems, Pattern.restBoundNames_eq rest]
  | .object props rest => by
    simp only [Pattern.boundNames, Pattern.names, Pattern.propsBoundNames_eq props]
  | .default p _ => Pattern.boundNames_eq p

theorem Pattern.elemsBoundNames_eq : ∀ es : List (Option Pattern), Pattern.elemsBoundNames es = Pattern.optNames es
  | [] => rfl
  | none :: es => by
    simp only [Pattern.elemsBoundNames, Pattern.optNames, Pattern.restNames, List.nil_append,
      Pattern.elemsBoundNames_eq es]
  | some p :: es => by
    simp only [Pattern.elemsBoundNames, Pattern.optNames, Pattern.restNames, Pattern.boundNames_eq p,
      Pattern.elemsBoundNames_eq es]

theorem Pattern.restBoundNames_eq : ∀ r : Option Pattern, Pattern.restBoundNames r = Pattern.restNames r
  | none => rfl
  | some p => Pattern.boundNames_eq p

theorem Pattern.propsBoundNames_eq : ∀ ps : List (PropName × Pattern), Pattern.propsBoundNames ps = Pattern.propNames ps
  | [] => rfl
  | (_, p) :: ps => by
    simp only [Pattern.propsBoundNames, Pattern.propNames, Pattern.boundNames_eq p, Pattern.propsBoundNames_eq ps]

end

/-! ## Declarations -/

section

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

/-- A declarator of the fragment: a pattern of the fragment with an initializer of the fragment,
or a name without one. -/
def DeclFO (d : Pattern × Option Expr) : Prop :=
  d.1.inFragment = true ∧ (d.2 = none → ∃ x, d.1 = .ident x) ∧ ∀ e, d.2 = some e → e.inFragment = true

theorem minLength_foldl (a : String) : ∀ (bs : List (Idx × String)) (acc : Nat),
    bs.foldl (fun n => fun | (.lit m, b) => if b == a then max n (m + 1) else n | _ => n) acc = acc ∨
      ∃ m, (.lit m, a) ∈ bs ∧
        bs.foldl (fun n => fun | (.lit m, b) => if b == a then max n (m + 1) else n | _ => n) acc = m + 1
  | [], acc => .inl rfl
  | (i, b) :: bs, acc => by
    simp only [List.foldl_cons]
    rcases minLength_foldl a bs _ with h | ⟨m, hm, h⟩
    · rw [h]
      cases i with
      | var _ => exact .inl rfl
      | lit m =>
        by_cases hb : b = a
        · subst hb
          simp only [beq_self_eq_true, ↓reduceIte]
          rcases Nat.le_total acc (m + 1) with hle | hle
          · exact .inr ⟨m, by simp, Nat.max_eq_right hle⟩
          · exact .inl (Nat.max_eq_left hle)
        · simp [hb]
    · exact .inr ⟨m, by simp [hm], h⟩

/-- A positive minimum length comes from a bounds fact about the variable the expression is. -/
theorem minLength_pos {Φ : Flow} {e : Expr} (h : minLength Φ e ≠ 0) :
    ∃ a, e = .ident a ∧ ∃ m, (.lit m, a) ∈ Φ.bounds ∧ minLength Φ e = m + 1 := by
  cases e with
  | ident a =>
    refine ⟨a, rfl, ?_⟩
    rcases minLength_foldl a Φ.bounds 0 with h' | h'
    · exact absurd h' h
    · exact h'
  | _ => simp [minLength] at h

theorem declSummaries_cons (p : Pattern) (e : Option Expr) (ds : List (Pattern × Option Expr)) :
    Stmt.declSummaries ((p, e) :: ds) = p.summary ++ Expr.optSummary e ++ Stmt.declSummaries ds := by
  simp only [Stmt.declSummaries]

/-- `let` and `const` declarations of the fragment evaluate to typed outcomes. -/
theorem safe_decls {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) {kind : DeclKind}
    (hk : kind ≠ .var) :
    ∀ {ds : List (Pattern × Option Expr)} {n : Nat} {Φ : Flow} {Φ' : Fl} {W : StoreTy} {s : State},
    n ≤ k + 1 → (∀ d ∈ ds, DeclFO d) → HasDecls Γ (some Φ) kind ds Φ' →
    Γ.Covers (Stmt.declSummaries ds) → DeclaredIn s env (declNames ds) → Typed W s env Γ σ Φ →
    Out W s env (Stmt.declSummaries ds) (declNames ds)
      (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env (declNames ds))
      (run (evalDecls n env kind ds) s)
  | [], n, Φ, Φ', W, s, _, _, hd, _, _, ht => by
    cases hd
    cases n with
    | zero => simp only [evalDecls, run_throw]; trivial
    | succ n =>
      simp only [evalDecls]
      exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Φ) ∧ InitIn s env (declNames []) from
        ⟨ht.flow, InitIn.nil ht.env⟩)
  | (p, init) :: ds, n, Φ, Φ', W, s, hn, hfo, hd, hc, hdecl, ht => by
    obtain ⟨hfp, -, he⟩ := hfo (p, init) (by simp)
    have hrest : ∀ d ∈ ds, DeclFO d := fun d hd => hfo d (by simp [hd])
    have hnames : declNames ((p, init) :: ds) = p.names ++ declNames ds := by
      simp [declNames, Pattern.listNames]
    rw [hnames] at hdecl ⊢
    rw [declSummaries_cons] at hc ⊢
    cases n with
    | zero => simp only [evalDecls, run_throw]; trivial
    | succ n =>
    have hmode : (if kind = .var then BindMode.assign else .init) = .init := by simp [hk]
    have bindThen : ∀ {W₁ : StoreTy} {s₁ : State} {v : Value} {τ : Ty} {m : Nat} {Ψ : Flow} {Φ₁ : Fl},
        Typed W₁ s₁ env Γ σ Ψ → BindsPattern Γ (some Ψ) p τ m Φ₁ → ValueHasType W₁ v (τ.subst σ) →
        v.Valid s₁ → MinLen s₁ τ v m → HasDecls Γ Φ₁ kind ds Φ' →
        DeclaredIn s₁ env (p.names ++ declNames ds) →
        Out W₁ s₁ env (p.summary ++ Stmt.declSummaries ds) (p.names ++ declNames ds)
          (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧ InitIn s' env (p.names ++ declNames ds))
          (run (bindPattern n env .init p v >>= fun _ => evalDecls n env kind ds) s₁) := by
      intro W₁ s₁ v τ m Ψ Φ₁ ht₁ hb hv hvv hmin hds hdecl₁
      refine Out.bind ht₁.store ht₁.env ((safe_bindPattern n (fun j hj => ihe j (by omega)) hfp hb hc.left.left
        ht₁ hv hvv hmin (hdecl₁.sub fun _ h => List.mem_append_left _ h)).mono (fun _ h => h) (fun h => h)
        (fun _ h => List.mem_append_left _ h) (fun _ _ _ _ h => h)) (fun W₂ _ s₂ hst₂ hf₂ => ?_)
      obtain ⟨Ψ₂, rfl, hf₂'⟩ := hf₂.1.some_of
      exact (safe_decls ihe hk (by omega) hrest hds hc.right
        ((hdecl₁.preserve hst₂.preserves).sub fun _ h => List.mem_append_right _ h)
        (ht₁.next hst₂ hf₂')).mono (fun _ h => h) (fun h => h) (fun _ h => List.mem_append_right _ h)
        (fun _ _ _ hst ⟨hf, hi⟩ => ⟨hf, (hf₂.2.1.preserve hst.preserves).append hi⟩)
    cases hd with
    | init hde hb hds =>
      rename_i e sv t f Φ₁
      cases n with
      | zero =>
        simp only [evalDecls, hmode, evalNamed]
        simp only [run_bind, run_throw]; trivial
      | succ n =>
      have hfoe : e.inFragment = true := he e rfl
      simp only [evalDecls, hmode]
      have ihn : NamedSafe FragmentExpr n := namedSafe (ihe n (by omega))
      have hce : Γ.Covers e.summary := by simpa [Expr.optSummary] using hc.left.right
      have hout := ihn p.name hfoe hde hce ht
      have hout₁ : Out W s env e.summary [] (fun W₁ v s₁ => ExprR env Γ σ sv t f W₁ v s₁ ∧
          MinLen s₁ sv v (minLength Φ e)) (run (evalNamed (n + 1) env e p.name) s) := by
        by_cases h0 : minLength Φ e = 0
        · exact hout.mono (fun _ h => h) (fun h => h) (fun _ h => h) fun _ _ _ _ h => ⟨h, by rw [h0]; exact MinLen.zero⟩
        obtain ⟨a, rfl, m, hm, hlen⟩ := minLength_pos h0
        obtain ⟨_, _, la, ba, loc, len', w', n', hba, hbv, hk', hidx, hlt⟩ := ht.flow.bounds _ a hm
        cases n with
        | zero => simp only [evalNamed, evalExpr, run_throw]; trivial
        | succ n =>
        have hrun : run (evalNamed (n + 2) env (.ident a) p.name) s = (.ok (.object loc), s) := by
          simp only [evalNamed, evalExpr_ident]
          exact run_getBinding_some ht.store hba hbv
        rw [hrun] at hout ⊢
        obtain ⟨W₁, hst, hR⟩ := hout
        refine ⟨W₁, hst, hR, fun _ _ l o len w _ hl ho hok => ?_⟩
        cases hl
        rw [ho] at hk'
        simp only [Option.map_some, Option.some.injEq, hok, ObjKind.array.injEq] at hk'
        simp only [IdxValue] at hidx
        omega
      refine (Out.bind (sm₂ := p.summary ++ Stmt.declSummaries ds) ht.store ht.env
        (hout₁.mono (fun _ h => h) (fun h => h) (fun _ h => by simp at h) (fun _ _ _ _ h => h))
        (fun W₁ v s₁ hst ⟨⟨hvv, hty, hf⟩, hmin⟩ => ?_)).mono ?_ ?_ (fun _ h => h) (fun _ _ _ _ h => h)
      · obtain ⟨Φv, heq, hfv⟩ := (hf.val hst.ok).some_of
        rw [heq] at hb
        exact bindThen (ht.next hst hfv) hb hty hvv hmin hds (hdecl.preserve hst.preserves)
      · intro y hy
        simp only [Summary.append_assigned, List.mem_append, Expr.optSummary] at hy ⊢
        rcases hy with hy | hy | hy <;> simp_all
      · intro h
        simp only [Summary.append_calls, Bool.or_eq_true, Expr.optSummary] at h ⊢
        rcases h with h | h | h <;> simp_all
    | uninit hb hds =>
      simp only [evalDecls, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
      refine (bindThen ht hb (by rw [Ty.subst_undefined]; rfl) (by simp [Value.Valid]) MinLen.zero hds hdecl).mono ?_ ?_
        (fun _ h => h) (fun _ _ _ _ h => h)
      · intro y hy
        simp only [Summary.append_assigned, List.mem_append, Expr.optSummary] at hy ⊢
        simp_all
      · intro h
        simp only [Summary.append_calls, Bool.or_eq_true, Expr.optSummary] at h ⊢
        simp_all

end

end JS.Types
