import JS.Types.Safety.Put
import JS.Types.Safety.Assign
import JS.Logic.Record

/-!
# Object literals

An object literal allocates an ordinary object inheriting from `Object.prototype` and defines its
properties in order, a method as a new closure whose home object is the literal's. While its
values are evaluated the object is not yet typed: writes to it are invisible to typing, since
nothing else refers to it. At the end it is typed with the
literal's (instantiated) object type, which `storageOK` makes it agree with.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- An outcome after a step from `s`: the step composes with the outcomes of what follows. -/
theorem Out.after {α β : Type} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {sm sm₁ : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop} {c : M α} {d : α → M β}
    (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e) (hst : Step W s W₁ s₁ env sm [])
    (h₁ : Out W₁ s₁ env sm₁ [] R₁ (run c s₁)) (ha : ∀ x ∈ sm₁.assigned, x ∈ sm.assigned)
    (hc : sm₁.calls = true → sm.calls = true)
    (h₂ : ∀ W₂ a s₂, Step W s W₂ s₂ env sm [] → Step W₁ s₁ W₂ s₂ env sm₁ [] → R₁ W₂ a s₂ →
      Out W s env sm [] R (run (d a) s₂)) :
    Out W s env sm [] R (run (c >>= d) s₁) := by
  have trans : ∀ {W₂ s₂}, Step W₁ s₁ W₂ s₂ env sm₁ [] → Step W s W₂ s₂ env sm [] := fun h =>
    (Step.trans hs henv hst h).mono
      (fun x hx => by
        simp only [Summary.append_assigned, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hx
        · exact ha x hx)
      (fun h' => by
        simp only [Summary.append_calls, Bool.or_eq_true] at h'
        rcases h' with h' | h'
        · exact h'
        · exact hc h')
      (fun _ h => h)
  rw [run_bind]
  rcases hc' : run c s₁ with ⟨r, s₂⟩
  rw [hc'] at h₁
  rcases r with e | a
  · cases e with
    | throw v => obtain ⟨W₂, h, hthv⟩ := h₁; exact ⟨W₂, trans h, hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h₁
  · obtain ⟨W₂, h, hr⟩ := h₁
    exact h₂ W₂ a s₂ (trans h) h hr

/-- Outcomes from a fixed start compose along `bind`. -/
theorem Out.bind_from {α β : Type} {W : StoreTy} {s s₁ : State} {env : EnvLoc} {sm : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop} {c : M α} {d : α → M β}
    (h₁ : Out W s env sm [] R₁ (run c s₁))
    (h₂ : ∀ W₂ a s₂, Step W s W₂ s₂ env sm [] → R₁ W₂ a s₂ → Out W s env sm [] R (run (d a) s₂)) :
    Out W s env sm [] R (run (c >>= d) s₁) := by
  rw [run_bind]
  rcases hc' : run c s₁ with ⟨r, s₂⟩
  rw [hc'] at h₁
  rcases r with e | a
  · cases e with
    | throw v => exact h₁
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h₁
  · obtain ⟨W₂, h, hr⟩ := h₁
    exact h₂ W₂ a s₂ h hr

/-- Typing an object allocated after `s` keeps a step from `s`. -/
theorem Step.withObj {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} {l : Loc} {o : Obj} {d : ObjTy} (hst : Step W s W' s' env sm inits)
    (hl : s.objs.size ≤ l) (hw : W'.objs l = none) (ho : s'.obj? l = some o)
    (hd : ∀ name F, d ≠ .builtin name F) (hok : ObjOK (W'.withObj l d) s' o d) :
    Step W s (W'.withObj l d) s' env sm inits where
  ext := hst.ext.trans (StoreTy.withObj_ext hw)
  ok := by
    refine ⟨fun l' d' hd' => ?_, fun l' bs hb => ?_, hst.ok.cells,
      hst.ok.imports_of_envs (StoreTy.withObj_ext hw) (fun _ => rfl) rfl⟩
    rotate_left
    · obtain ⟨hnd, e, he, hv⟩ := hst.ok.envs l' bs hb
      exact ⟨hnd, e, he, fun x t hx => (hv x t hx).imp fun b ⟨hb, hb'⟩ =>
        ⟨hb, fun v h => ValueHasType.mono (StoreTy.withObj_ext hw) _ (hb' v h)⟩⟩
    simp only [StoreTy.withObj] at hd'
    split at hd'
    · rename_i he; subst he; cases hd'
      exact ⟨o, ho, hok⟩
    · obtain ⟨o', ho', hok'⟩ := hst.ok.objs l' d' hd'
      exact ⟨o', ho', hok'.withObj hw⟩
  preserves := hst.preserves
  assigns := hst.assigns
  newObjs := by
    intro l' d' h h'
    simp only [StoreTy.withObj] at h
    split at h
    · rename_i he; subst he; cases h
      exact ⟨hl, hd⟩
    · exact hst.newObjs l' d' h h'
  newEnvs := hst.newEnvs
  closures := hst.closures

/-- The object an object literal has filled in so far, from the names of its properties with
their static types and values. -/
def litObj (op : Loc) (dl : List (String × Ty × Value)) : Obj :=
  { kind := .ordinary, proto := some op, props := dl.map fun x => (.ofString x.1, .data x.2.2) }

theorem litProps_lookup {dl : List (String × Ty × Value)} {n : String} :
    (dl.map fun x => (PropertyKey.ofString x.1, Property.data x.2.2)).lookup (.ofString n) =
      ((dl.map fun x => (x.1, x.2)).lookup n).map fun tv => .data tv.2 := by
  induction dl with
  | nil => rfl
  | cons x dl ih =>
    by_cases h : n = x.1
    · subst h; simp
    · simp only [List.map_cons, List.lookup, beq_false_of_ne' (ofString_ne h),
        show (n == x.1) = false by simpa using h, ih]

theorem lookup_map_val {α β : Type} {Z : List (String × α)} {f : α → β} {a : String} :
    (Z.map fun p => (p.1, f p.2)).lookup a = (Z.lookup a).map f := by
  induction Z with
  | nil => rfl
  | cons p Z ih =>
    by_cases h : a = p.1
    · subst h; simp [List.lookup]
    · simp [List.lookup, show (a == p.1) = false by simpa using h, ih]

/-- The values of an object literal's properties so far have their static types and are valid. -/
def LitOK (W : StoreTy) (s : State) (σ : List (String × Ty)) (dl : List (String × Ty × Value)) : Prop :=
  ∀ x ∈ dl, ValueHasType W x.2.2 (x.2.1.subst σ) ∧ x.2.2.Valid s

theorem keyName_eq {k : JSString} {n : String} (h : keyName k = some n) : k = JSString.ofString n := by
  unfold keyName at h
  split at h
  · cases h; rename_i h; exact h.symm
  · cases h

/-- The loop of an object literal over its properties. -/
def litLoop (fuel : Nat) (env : EnvLoc) (l : Loc) (props : List PropDef) : M PUnit :=
  forIn props PUnit.unit fun p _ => do
    match p with
    | .init (.lit k) _ =>
      if k = JSString.ofString "__proto__" then unsupported "__proto__ in an object literal"
    | _ => pure ()
    match p with
    | .init key value => do
      let k ← evalPropName fuel env key
      let v ← evalNamed fuel env value (← functionName k)
      createDataPropertyOrThrow (callFunction fuel) l k v
    | .spread src => copyDataProperties (callFunction fuel) l (← evalExpr fuel env src) []
    | .method kind key f => evalMethodDefinition fuel env l kind key f true
    pure (.yield ())

theorem evalExpr_object {fuel : Nat} {env : EnvLoc} {props : List PropDef} :
    evalExpr (fuel + 1) env (.object props) = (do
      let l ← allocOrdinary
      litLoop fuel env l props
      pure (.object l)) := by
  simp only [evalExpr]; rfl

theorem litLoop_nil {fuel : Nat} {env : EnvLoc} {l : Loc} : litLoop fuel env l [] = pure () := rfl

theorem litLoop_init {fuel : Nat} {env : EnvLoc} {l : Loc} {key : JSString} {v : Expr} {ps : List PropDef}
    (hne : key ≠ JSString.ofString "__proto__") :
    litLoop fuel env l (.init (.lit key) v :: ps) = (do
      let k ← evalPropName fuel env (.lit key)
      let v ← evalNamed fuel env v (← functionName k)
      createDataPropertyOrThrow (callFunction fuel) l k v
      litLoop fuel env l ps) := by
  simp [litLoop, List.forIn_cons, hne]

theorem litLoop_method {fuel : Nat} {env : EnvLoc} {l : Loc} {key : JSString} {g : Function} {ps : List PropDef} :
    litLoop fuel env l (.method .method (.lit key) g :: ps) = (do
      evalMethodDefinition fuel env l .method (.lit key) g true
      litLoop fuel env l ps) := by
  simp [litLoop, List.forIn_cons]

/-- The function object of a method of an object literal. -/
def methodObj (f : Function) (env : EnvLoc) (home : Loc) (name : JSString) (fp : Loc) : Obj :=
  { kind := .closure { code := .function f, env, kind := .method, homeObject := some home },
    proto := some fp,
    props := [(lengthKey, .data (.number (.ofNat (expectedArgumentCount (match f with
        | .mk _ ps _ _ _ => ps)))) (writable := false) (enumerable := false)),
      (JSString.ofString "name", .data (.string name) (writable := false) (enumerable := false))] }

/-- The state after a method definition: the closure allocated and the property defined on the
object. -/
def methodState (s : State) (o : Obj) (l : Loc) (f : Function) (env : EnvLoc) (key : JSString) : State :=
  let o' : Obj := { o with props := o.props ++ [(.string key, .data (.object s.objs.size))] }
  { s with objs := (s.objs.push (methodObj f env l key s.intrinsics.functionPrototype)).set! l o' }

theorem run_methodDef {j : Nat} {env : EnvLoc} {l : Loc} {key : JSString} {nm : Option String}
    {params : List Pattern} {rest : Option Pattern} {body : List Stmt} {s : State} {o : Obj}
    (ho : s.obj? l = some o) (hk : o.kind = .ordinary) (he : o.extensible = true) (hu : o.unmodelled = [])
    (hp : o.props.lookup (.string key) = none) :
    run (evalMethodDefinition (j + 2) env l .method (.lit key) (.mk nm params rest body .method) true) s =
      (.ok (), methodState s o l (.mk nm params rest body .method) env key) := by
  have hl := Logic.lt_of_obj? ho
  have ho' : ({ s with objs := s.objs.push (methodObj (.mk nm params rest body .method) env l key
      s.intrinsics.functionPrototype) } : State).obj? l = some o := by
    simp [State.obj?, Array.getElem?_push, Nat.ne_of_lt hl]; exact ho
  have hc : run (ordinaryFunctionCreate s.intrinsics.functionPrototype
      { code := .function (.mk nm params rest body .method), env, kind := .method, homeObject := some l }
      (expectedArgumentCount params) key) s =
      (.ok s.objs.size, { s with objs := s.objs.push (methodObj (.mk nm params rest body .method) env l key
        s.intrinsics.functionPrototype) }) := by
    simp [ordinaryFunctionCreate, Logic.run_allocObj, methodObj]
  simp only [evalMethodDefinition, evalPropName, functionName, functionPrototypeOf, run_bind, run_pure,
    JS.intrinsics, Logic.run_get]
  rw [hc]
  simp [definePropertyOrThrow, defineOwnProperty, run_bind, Logic.run_getObj ho', hk, he, hu,
    defineInProps, hp, validateAndApply, Descriptor.isAccessor, setObj, methodState]

section parts

variable {Γ : Ctx} {σ : List (String × Ty)} {W : StoreTy} {st : State} {env : EnvLoc}

/-- The properties of an object literal of the fragment: initialized properties with literal keys
and methods. -/
def PropsIn (P : Expr → Prop) (props : List PropDef) : Prop :=
  ∀ p ∈ props, (∃ k e, p = .init (.lit k) e ∧ P e) ∨ ∃ k g, p = .method .method (.lit k) g ∧ g.inFragment = true

theorem props_out {j : Nat} {P : Expr → Prop} (ih : ∀ j', j' < j → NamedSafe P j') {l : Loc}
    {sm : Summary} {Φ₀ : Flow} {Φ' : Fl} (ht₀ : Typed W st env Γ σ Φ₀) (hl : st.objs.size ≤ l) :
    ∀ (props : List PropDef) (present : List (String × Ty))
      (dl : List (String × Ty × Value)) (Φ₁ : Flow) (W₁ : StoreTy) (s₁ : State),
    PropsIn P props → HasProps Γ (some Φ₁) props present Φ' →
    (dl.map (·.1) ++ present.map (·.1)).Nodup →
    Γ.Covers (PropDef.summaries props) →
    (∀ x ∈ (PropDef.summaries props).assigned, x ∈ sm.assigned) →
    ((PropDef.summaries props).calls = true → sm.calls = true) →
    Step W st W₁ s₁ env sm [] → Typed W₁ s₁ env Γ σ Φ₁ → W₁.objs l = none →
    s₁.obj? l = some (litObj st.intrinsics.objectPrototype dl) → LitOK W₁ s₁ σ dl →
    Out W st env sm [] (fun W' _ s' => ∃ dl', dl'.map (fun x => (x.1, x.2.1)) =
        dl.map (fun x => (x.1, x.2.1)) ++ present ∧ W'.objs l = none ∧
        s'.obj? l = some (litObj st.intrinsics.objectPrototype dl') ∧ LitOK W' s' σ dl' ∧
        EnvMatches W' s' env Γ σ Φ')
      (run (litLoop j env l props) s₁)
  | [], present, dl, Φ₁, W₁, s₁, _, hd, _, _, _, _, hst, ht, hw, ho, hok => by
    cases hd
    simp only [litLoop_nil, run_pure]
    exact ⟨W₁, hst, dl, by simp, hw, ho, hok, ht.flow⟩
  | p :: rest, present, dl, Φ₁, W₁, s₁, hP, hd, hnd, hc, ha, hca, hst, ht, hw, ho, hok => by
    have hP' : PropsIn P rest := fun q hq => hP q (by simp [hq])
    rcases hP p (by simp) with ⟨key, e, rfl, hPe⟩ | ⟨key, g, rfl, hg⟩
    · cases hd with
      | init hkn hne hde hrest =>
      rw [litLoop_init hne]
      cases j with
      | zero =>
        simp only [evalPropName]
        rw [run_bind, run_throw]; trivial
      | succ j =>
        simp only [evalPropName, pure_bind, functionName]
        simp only [PropDef.summaries, PropName.summary] at hc ha hca
        rename_i n s t f present'
        have hkey : (PropertyKey.string key) = .ofString n := by
          rw [keyName_eq hkn]; rfl
        rw [hkey]
        refine Out.after ht₀.store ht₀.env hst (ih j (by omega) key hPe hde hc.left.right ht)
          (fun x hx => ha x (by simp [hx])) (fun h => hca (by simp [h]))
          (fun W₂ v s₂ hstW hst₂ ⟨hvv, hvt, hvf⟩ => ?_)
        obtain ⟨Φ₂, heq, hf₂⟩ := (hvf.val hst₂.ok).some_of
        rw [heq] at hrest
        have ho₂ : s₂.obj? l = some (litObj st.intrinsics.objectPrototype dl) := by
          rcases hst₂.preserves.objs l _ ho with ⟨d, hd, _⟩ | ho₂
          · rw [hw] at hd; cases hd
          · exact ho₂
        have hw₂ : W₂.objs l = none := by
          cases h : W₂.objs l with
          | none => rfl
          | some d =>
            have := (hst₂.newObjs l d h hw).1
            have := obj?_lt ho
            lomega
        have hnd' := List.nodup_append.mp hnd
        have hnotin : n ∉ dl.map (·.1) := fun h => hnd'.2.2 n h n (by simp) rfl
        have hlook : (litObj st.intrinsics.objectPrototype dl).props.lookup (.ofString n) = none := by
          simp only [litObj, litProps_lookup, Option.map_eq_none_iff]
          apply List.lookup_eq_none_iff.mpr
          intro p hp
          simp only [bne_iff_ne, ne_eq]
          intro hpn
          apply hnotin
          simp only [List.mem_map] at hp ⊢
          obtain ⟨x, hx, rfl⟩ := hp
          exact ⟨x, hx, hpn.symm⟩
        rw [run_bind, Logic.run_createDataProperty_ordinary ho₂ rfl rfl rfl hlook]
        dsimp only
        have hobj : ({ litObj st.intrinsics.objectPrototype dl with
            props := (litObj st.intrinsics.objectPrototype dl).props ++ [(PropertyKey.ofString n, Property.data v)] } : Obj) =
            litObj st.intrinsics.objectPrototype (dl ++ [(n, s, v)]) := by
          simp [litObj]
        rw [hobj]
        obtain ⟨op, hop, _⟩ := ht₀.library.objectProto
        have hopl : st.intrinsics.objectPrototype < st.objs.size := obj?_lt hop
        have hne' : s₂.intrinsics.objectPrototype ≠ l := by
          rw [hstW.preserves.intrinsics]; intro h; rw [h] at hopl; lomega
        have hsz₁₂ : s₁.objs.size ≤ s₂.objs.size := hst₂.preserves.objs_size
        have hwf : Logic.ObjWF s₂ l (litObj st.intrinsics.objectPrototype (dl ++ [(n, s, v)])) := by
          refine ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
          · simp only [litObj, Option.some.injEq] at hp
            subst hp
            lomega
          · simp only [litObj, List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_map, List.mem_singleton] at hkp
            rcases hkp with ⟨x, hx, rfl⟩ | rfl
            · exact Value.Valid.mono hsz₁₂ (hok x hx).2
            · exact hvv
        let o₃ := litObj st.intrinsics.objectPrototype (dl ++ [(n, s, v)])
        have step₃ := Step.setObj_fresh (o' := o₃) hstW hl ho₂ hw₂ (.inl rfl) (ht₀.library.step hstW).toRealmOK hne' hwf
        have ht₃ := ht₀.next step₃ (setObj_flowOK (o' := o₃) ho₂ (.inl rfl) hf₂)
        have hok₃ : LitOK W₂ ({ s₂ with objs := s₂.objs.set! l o₃ } : State) σ (dl ++ [(n, s, v)]) := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ⟨ValueHasType.mono hst₂.ext _ (hok x hx).1,
              Value.Valid.mono (by simpa using hsz₁₂) (hok x hx).2⟩
          · simp only [List.mem_singleton] at hx
            subst hx
            exact ⟨hvt, Value.Valid.mono (by simp) hvv⟩
        have hnd₃ : ((dl ++ [(n, s, v)]).map (·.1) ++ present'.map (·.1)).Nodup := by
          simpa using hnd
        refine (props_out ih ht₀ hl rest present' (dl ++ [(n, s, v)]) Φ₂ W₂ _
          hP' hrest hnd₃ hc.right
          (fun x hx => ha x (by simp [hx])) (fun h => hca (by simp [h])) step₃ ht₃ hw₂
          (setObj_obj?_eq ho₂) hok₃).mono (fun _ h => h) (fun h => h) (fun _ h => h) ?_
        rintro W' _ s' _ ⟨dl', hdl', hrest'⟩
        exact ⟨dl', by rw [hdl']; simp, hrest'⟩
    · cases hd with
      | method hkn hne hgk hwF hgf hrest =>
      rename_i n F present'
      have hf := hgf
      simp only [PropDef.summaries, PropName.summary] at hc ha hca
      rw [litLoop_method]
      cases j with
      | zero => simp only [evalMethodDefinition]; rw [run_bind, run_throw]; trivial
      | succ j =>
      cases j with
      | zero => simp only [evalMethodDefinition, evalPropName]; rw [run_bind, run_bind, run_throw]; trivial
      | succ j =>
      rcases g with ⟨nm, params, restp, body, fk⟩
      simp only [Function.kind] at hgk
      subst hgk
      have hkey : (PropertyKey.string key) = .ofString n := by
        rw [keyName_eq hkn]; rfl
      have hnd' := List.nodup_append.mp hnd
      have hnotin : n ∉ dl.map (·.1) := fun h => hnd'.2.2 n h n (by simp) rfl
      have hlook : (litObj st.intrinsics.objectPrototype dl).props.lookup (.string key) = none := by
        rw [hkey]
        simp only [litObj, litProps_lookup, Option.map_eq_none_iff]
        apply List.lookup_eq_none_iff.mpr
        intro p hp
        simp only [bne_iff_ne, ne_eq]
        intro hpn
        apply hnotin
        simp only [List.mem_map] at hp ⊢
        obtain ⟨x, hx, rfl⟩ := hp
        exact ⟨x, hx, hpn.symm⟩
      rw [run_bind, run_methodDef ho rfl rfl rfl hlook]
      dsimp only
      obtain ⟨tps, recv, ps, rst, res, rfl⟩ : ∃ a r ps rest res, F = .fn a r ps rest res := by
        cases hf; exact ⟨_, _, _, _, _, rfl⟩
      have hFs : ∃ a r ps' rest' res', (Ty.fn tps recv ps rst res).subst σ = .fn a r ps' rest' res' :=
        ⟨_, _, _, _, _, Ty.subst_fn σ tps recv ps rst res⟩
      let g : Function := .mk nm params restp body .method
      let mo := methodObj g env l key s₁.intrinsics.functionPrototype
      let sA : State := { s₁ with objs := s₁.objs.push mo }
      have hll : l < s₁.objs.size := obj?_lt ho
      have hfp := ht.library.functionPrototype_lt
      obtain ⟨e₁, he₁⟩ := ht.env
      have henv := Logic.lt_of_env? he₁
      have hgA : Grows s₁ sA := Grows.push s₁ mo
      have hcellsA : Logic.CellsWF sA := ht.store.cells.pushObj ⟨fun p hp => (by cases hp; exact hfp),
        fun kp hkp => (by
          simp only [mo, methodObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
          rcases hkp with rfl | rfl <;> simp [Property.Valid, Value.Valid]),
        ⟨henv, fun h hh => (by cases hh; simp only [Array.size_push]; lomega), fun _ _ h => (by cases h)⟩⟩
      have hcov : Γ.Covers g.summary.closure := fun y hy => hc.left.right y hy
      have hct := closureHasType_new (c := { code := .function g, env, kind := .method, homeObject := some l })
        ht.store ht.flow ht.tvars ht.closed ht.wf hf hwF hcov hgA rfl rfl rfl
      have stepA : Step W₁ s₁ (W₁.withObj s₁.objs.size (.function ((Ty.fn tps recv ps rst res).subst σ))) sA env {} [] :=
        Step.alloc_closure (o := mo) ht.store hgA rfl hcellsA (by simp [sA]) rfl hFs hct rfl hg (by
          intro l' o' c' ho' hk'
          simp only [sA, Logic.obj?_pushObj] at ho'
          split at ho'
          · cases ho'; simp only [mo, methodObj, ObjKind.closure.injEq] at hk'; exact .inr hk'.symm
          · exact .inl ⟨o', ho', hk'⟩)
      let W₂ := W₁.withObj s₁.objs.size (.function ((Ty.fn tps recv ps rst res).subst σ))
      have hstA : Step W st W₂ sA env sm [] :=
        (Step.trans ht₀.store ht₀.env hst stepA).mono (fun x hx => by simpa using hx) (fun h => by simpa using h)
          (fun _ h => h)
      have hoA : sA.obj? l = some (litObj st.intrinsics.objectPrototype dl) := by
        simp only [sA, Logic.obj?_pushObj, Nat.ne_of_lt hll, ↓reduceIte]; exact ho
      have hw₂ : W₂.objs l = none := by
        simp only [W₂, StoreTy.withObj, Nat.ne_of_lt hll, ↓reduceIte]; exact hw
      let v : Value := .object s₁.objs.size
      have hobj : ({ litObj st.intrinsics.objectPrototype dl with
          props := (litObj st.intrinsics.objectPrototype dl).props ++ [(PropertyKey.string key, Property.data v)] } : Obj) =
          litObj st.intrinsics.objectPrototype (dl ++ [(n, Ty.fn tps recv ps rst res, v)]) := by
        simp [litObj, hkey]
      show Out W st env sm [] _ (run (litLoop (j + 2) env l rest)
        { sA with objs := sA.objs.set! l { litObj st.intrinsics.objectPrototype dl with
          props := (litObj st.intrinsics.objectPrototype dl).props ++ [(PropertyKey.string key, Property.data v)] } })
      rw [hobj]
      obtain ⟨op, hop, _⟩ := ht₀.library.objectProto
      have hopl : st.intrinsics.objectPrototype < st.objs.size := obj?_lt hop
      have hne' : sA.intrinsics.objectPrototype ≠ l := by
        rw [hstA.preserves.intrinsics]; intro h; rw [h] at hopl; lomega
      have hszA : s₁.objs.size ≤ sA.objs.size := by simp [sA]
      have hvv : v.Valid sA := by simp [v, sA, Value.Valid]
      have hwf : Logic.ObjWF sA l (litObj st.intrinsics.objectPrototype (dl ++ [(n, Ty.fn tps recv ps rst res, v)])) := by
        refine ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
        · simp only [litObj, Option.some.injEq] at hp
          subst hp
          lomega
        · simp only [litObj, List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_map, List.mem_singleton] at hkp
          rcases hkp with ⟨x, hx, rfl⟩ | rfl
          · exact Value.Valid.mono hszA (hok x hx).2
          · exact hvv
      let o₃ := litObj st.intrinsics.objectPrototype (dl ++ [(n, Ty.fn tps recv ps rst res, v)])
      have step₃ := Step.setObj_fresh (o' := o₃) hstA hl hoA hw₂ (.inl rfl) (ht₀.library.step hstA).toRealmOK hne' hwf
      have hfA : FlowOK W₂ sA env Γ σ Φ₁ := (hgA.flowOK ht.flow).withObj ht.store.objs_none
      have ht₃ := ht₀.next step₃ (FlowOK.congr (Ψ := Φ₁.capture (Function.mk nm params restp body .method).summary.closure.inner)
        (setObj_flowOK (o' := o₃) hoA (.inl rfl) hfA) rfl rfl)
      have hok₃ : LitOK W₂ ({ sA with objs := sA.objs.set! l o₃ } : State) σ (dl ++ [(n, Ty.fn tps recv ps rst res, v)]) := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨ValueHasType.mono stepA.ext _ (hok x hx).1,
            Value.Valid.mono (by simpa using hszA) (hok x hx).2⟩
        · simp only [List.mem_singleton] at hx
          subst hx
          exact ⟨ValueHasType.of_fn (d := .function ((Ty.fn tps recv ps rst res).subst σ))
            (by simp [W₂, StoreTy.withObj]) (sub_refl _) hFs, Value.Valid.mono (by simp) hvv⟩
      have hnd₃ : ((dl ++ [(n, Ty.fn tps recv ps rst res, v)]).map (·.1) ++ present'.map (·.1)).Nodup := by
        simpa using hnd
      refine (props_out ih ht₀ hl rest present' (dl ++ [(n, Ty.fn tps recv ps rst res, v)]) _ W₂ _
        hP' hrest hnd₃ hc.right
        (fun x hx => ha x (by simp [hx])) (fun h => hca (by simp [h])) step₃ ht₃ hw₂
        (setObj_obj?_eq hoA) hok₃).mono (fun _ h => h) (fun h => h) (fun _ h => h) ?_
      rintro W' _ s' _ ⟨dl', hdl', hrest'⟩
      exact ⟨dl', by rw [hdl']; simp, hrest'⟩

/-- An object literal of initialized properties and methods evaluates to a new record of its object
type. -/
theorem safe_object_lit {j : Nat} {P : Expr → Prop} (ih : ∀ j', j' < j → NamedSafe P j') {Φ : Flow}
    {props : List PropDef} (hP : PropsIn P props)
    {present : List (String × Ty)} {fs : List Field} {Φ' : Fl}
    (hd : HasProps Γ (some Φ) props present Φ')
    (hso : storageOK present fs = true)
    (hc : Γ.Covers (Expr.object props).summary)
    (ht : Typed W st env Γ σ Φ) :
    Out W st env (Expr.object props).summary []
      (ExprR env Γ σ (.object fs) Φ' Φ')
      (run (evalExpr (j + 1) env (.object props)) st) := by
  simp only [Expr.summary] at hc ⊢
  rw [evalExpr_object]
  let op := st.intrinsics.objectPrototype
  have halloc : run allocOrdinary st =
      (.ok st.objs.size, { st with objs := st.objs.push (litObj op []) }) := by
    simp [allocOrdinary, JS.intrinsics, run_bind, ordinaryObjectCreate, Logic.run_allocObj, litObj, op]
  rw [run_bind, halloc]
  dsimp only
  have hopl := ht.library.objectPrototype_lt
  have hcells : Logic.CellsWF { st with objs := st.objs.push (litObj op []) } :=
    ht.store.cells.pushObj ⟨fun p hp => by simp only [litObj, Option.some.injEq] at hp; subst hp; exact hopl,
      fun kp hkp => by simp [litObj] at hkp, trivial⟩
  have step₀ : Step W st W { st with objs := st.objs.push (litObj op []) } env
      (PropDef.summaries props) [] :=
    (Grows.push st _).step ht.store hcells (ClosuresFrom.push st _ (fun _ h => by simp [litObj] at h)) env _ []
  have ht₀ := ht.next step₀ ((Grows.push st _).flowOK ht.flow)
  simp only [storageOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hso
  obtain ⟨⟨⟨_, hpnd⟩, hpres⟩, hfs⟩ := hso
  have hloop := props_out ih ht (Nat.le_refl _) props present [] Φ W _ hP hd
    (by simpa using nodup_of_eraseDups_length _ _ (Nat.le_refl _) (by simpa using hpnd)) hc (fun _ h => h) (fun h => h) step₀ ht₀
    ht.store.objs_none (by simp [op]) (fun x hx => by cases hx)
  refine Out.bind_from hloop fun W' _ s' hstep ⟨dl', hdl, hw', ho', hok', hflow⟩ => ?_
  rw [run_pure]
  have hi : s'.intrinsics = st.intrinsics := hstep.preserves.intrinsics
  have hlib' := ht.library.step hstep
  let fsσ : List Field := fs.map fun f => (f.1, f.2.1, f.2.2.subst σ)
  have hext := StoreTy.withObj_ext (d := .record fsσ) hw'
  have hpresent : present = dl'.map fun x => (x.1, x.2.1) := by simpa using hdl.symm
  have hrec : ObjOK (W'.withObj st.objs.size (.record fsσ)) s' (litObj op dl') (.record fsσ) := by
    refine ⟨rfl, rfl, by simp [litObj, op, hi], fun n m t hl => ?_⟩
    have hl' : (fs.lookup n).map (fun ku => (ku.1, ku.2.subst σ)) = some (m, t) := by
      rw [← lookup_map_field]; exact hl
    obtain ⟨⟨m', ft⟩, hft, he⟩ := Option.map_eq_some_iff.mp hl'
    cases he
    have hmem := lookup_mem hft
    have hlook : (litObj op dl').props.lookup (.ofString n) =
        ((dl'.map fun x => (x.1, x.2)).lookup n).map fun tv => .data tv.2 := litProps_lookup
    have hpl : present.lookup n = ((dl'.map fun x => (x.1, x.2)).lookup n).map (·.1) := by
      rw [hpresent, show (dl'.map fun x => (x.1, x.2.1)) =
        (dl'.map fun x => (x.1, x.2)).map (fun p => (p.1, p.2.1)) by simp, lookup_map_val]
    rw [hlook]
    cases hdlk : (dl'.map fun x => (x.1, x.2)).lookup n with
    | some tv =>
      obtain ⟨t', v'⟩ := tv
      rw [hdlk] at hpl
      have hsub : sub t' ft = true := by
        have := hpres (n, t') (lookup_mem hpl)
        simp only [hft] at this
        exact this
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (lookup_mem hdlk)
      have hxt := (hok' x hx).1
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨_, hxe⟩ := hxe
      rw [hxe] at hxt
      exact ⟨ValueHasType.mono hext _ (hxt.of_subtype (sub_subst σ _ _ hsub)), fun _ => ⟨rfl, by simp [litObj]⟩⟩
    | none =>
      rw [hdlk] at hpl
      have := hfs (n, m', ft) hmem
      simp only [hpl, Option.map_none, Option.isSome_none, Bool.false_or, Bool.and_eq_true,
        Bool.not_eq_true'] at this
      obtain ⟨hopt, hres⟩ := this
      simp only [Option.map_none]
      refine ⟨hopt, by simp [litObj], ?_⟩
      obtain ⟨o, hop, hown⟩ := hlib'.reserved
      obtain ⟨o₁, hop₁, hopp, _⟩ := hlib'.objectProto
      rw [hop] at hop₁
      cases hop₁
      have hnr : n ∉ reservedNames := by simpa using hres
      simp only [litObj, op, ← hi]
      exact .step hop (hown n hnr).1 (hown n hnr).2 (by rw [hopp]; exact .root)
  refine ⟨_, Step.withObj hstep (Nat.le_refl _) hw' ho' (fun _ _ h => by cases h) hrec, ?_, ?_, ?_⟩
  · simp only [Value.Valid]; exact Logic.lt_of_obj? ho'
  · rw [Ty.subst_object]
    exact ⟨_, .record fsσ, rfl, by simp [StoreTy.withObj], by simp [ObjTy.view, fsσ, sub_refl]⟩
  · simp only [ite_self]
    cases Φ' with
    | none => exact hflow.elim
    | some Φ' => exact FlowOK.withObj hw' hflow

end parts

end JS.Types
