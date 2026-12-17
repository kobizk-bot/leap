import JS.Types.Safety.CallExpr

/-!
# Method lookups

The admitted methods of arrays and strings are not own properties of their values: they are found
on `Array.prototype` and `String.prototype`, where the library holds built-ins satisfying their
contracts.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem arrayMethod_name {t : Ty} {ro : Bool} {m : String} {F : Ty} (h : arrayMethod t ro m = some F) :
    m = "push" ∨ m = "slice" ∨ m = "indexOf" ∨ m = "includes" := by
  unfold arrayMethod at h
  split at h <;> simp_all

theorem stringMethod_name {m : String} {F : Ty} (h : stringMethod m = some F) :
    m ∈ stringMethodNames := by
  unfold stringMethod at h
  split at h <;> simp_all [stringMethodNames]

/-- The key of a method name, or of `constructor`, is neither a canonical numeric key nor
`length`. -/
theorem method_key {m : String}
    (h : m ∈ ["push", "constructor"] ++ stringMethodNames ++ callbackMethodNames) :
    (∀ i, PropertyKey.ofString m ≠ .ofNat i) ∧ PropertyKey.ofString m ≠ .string lengthKey := by
  have hd : JSString.decimalValue (JSString.ofString m).units 0 = none ∧
      PropertyKey.ofString m ≠ .string lengthKey := by
    have : ∀ m ∈ ["push", "constructor"] ++ stringMethodNames ++ callbackMethodNames,
        JSString.decimalValue (JSString.ofString m).units 0 = none ∧
          PropertyKey.ofString m ≠ .string lengthKey := by decide
    exact this m h
  refine ⟨fun i he => ?_, hd.2⟩
  have := JSString.decimalValue_ofNat i
  simp only [PropertyKey.ofString, PropertyKey.ofNat, PropertyKey.string.injEq] at he
  rw [← he, hd.1] at this
  cases this

theorem arrayMethod_key {t : Ty} {ro : Bool} {m : String} {F : Ty} (h : arrayMethod t ro m = some F) :
    (∀ i, PropertyKey.ofString m ≠ .ofNat i) ∧ PropertyKey.ofString m ≠ .string lengthKey := by
  apply method_key
  rcases arrayMethod_name h with rfl | rfl | rfl | rfl <;> simp [stringMethodNames]

theorem arrayCallbackMethod_name {t : Ty} {m : String} {F : Ty} (h : arrayCallbackMethod t m = some F) :
    m ∈ callbackMethodNames := by
  unfold arrayCallbackMethod at h
  split at h <;> simp_all [callbackMethodNames]

theorem arrayCallbackMethod_key {t : Ty} {m : String} {F : Ty} (h : arrayCallbackMethod t m = some F) :
    (∀ i, PropertyKey.ofString m ≠ .ofNat i) ∧ PropertyKey.ofString m ≠ .string lengthKey :=
  method_key (List.mem_append_right _ (arrayCallbackMethod_name h))

theorem stringMethod_key {m : String} {F : Ty} (h : stringMethod m = some F) :
    (∀ i, PropertyKey.ofString m ≠ .ofNat i) ∧ PropertyKey.ofString m ≠ .string lengthKey := by
  exact method_key (List.mem_append_left _ (List.mem_append_right _ (stringMethod_name h)))

theorem arrayMethod_subst (σ : List (String × Ty)) (t : Ty) (ro : Bool) (m : String) :
    (arrayMethod t ro m).map (·.subst σ) = arrayMethod (t.subst σ) ro m := by
  have hf : (σ.filter fun (x : String × Ty) => true) = σ := List.filter_eq_self.mpr (by simp)
  cases ro <;> unfold arrayMethod <;> split <;> simp [Ty.under, optNumber, hf]

theorem stringMethod_subst (σ : List (String × Ty)) (m : String) :
    (stringMethod m).map (·.subst σ) = stringMethod m := by
  unfold stringMethod
  split <;> simp [Ty.under, optNumber, optString]

section found

variable {W : StoreTy} {s : State}

/-- A key that is neither canonical numeric nor `length` is not an own property of a typed array. -/
theorem ArrayRest.ownProperty_none {o : Obj} {t : Ty} {len : Nat} {w : Bool} (hk : o.kind = .array len w)
    (hr : ArrayRest W s o t) {key : PropertyKey} (hi : ∀ i, key ≠ .ofNat i)
    (hlen : key ≠ .string lengthKey) : o.ownProperty? key = none := by
  simp only [Obj.ownProperty?, hk]
  split
  · rename_i h; exact absurd (by simpa using h) hlen
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  obtain ⟨⟨i, hki⟩, _⟩ := hr.2.2.2 p.1 p.2 hp
  simp only [bne_iff_ne, ne_eq]
  intro he
  exact hi i (he ▸ hki.1)

/-- The object of a value of an array or tuple type, with its typed representation. -/
theorem ValueHasType.array_obj {σ : List (String × Ty)} {v : Value} {st : Ty} (hs : StoreOK W s)
    (hv : ValueHasType W v (st.subst σ)) (hst : (∃ e ro, st = .array e ro) ∨ (∃ ts ro, st = .tuple ts ro)) :
    ∃ l o t len w, v = .object l ∧ s.obj? l = some o ∧ o.kind = .array len w ∧ ArrayRest W s o t := by
  have : ∃ l d, v = .object l ∧ W.objs l = some d ∧ ((∃ e, d = .array e) ∨ (∃ ts, d = .tuple ts)) := by
    rcases hst with ⟨e, ro, rfl⟩ | ⟨ts, ro, rfl⟩
    · rw [Ty.subst_array] at hv
      obtain ⟨l, d, rfl, hd, hview⟩ := hv
      refine ⟨l, d, rfl, hd, ?_⟩
      cases d with
      | array e' => exact .inl ⟨e', rfl⟩
      | tuple ts => exact .inr ⟨ts, rfl⟩
      | record _ => simp [ObjTy.view, sub] at hview
      | function F | builtin _ F =>
        obtain ⟨o, _, hok⟩ := hs.objs l _ hd
        obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
        simp [ObjTy.view, sub] at hview
      | intrinsic _ =>
        rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all
    · rw [Ty.subst_tuple] at hv
      obtain ⟨l, d, rfl, hd, hview⟩ := hv
      refine ⟨l, d, rfl, hd, ?_⟩
      cases d with
      | array e' => exact .inl ⟨e', rfl⟩
      | tuple ts => exact .inr ⟨ts, rfl⟩
      | record _ => simp [ObjTy.view, sub] at hview
      | function F | builtin _ F =>
        obtain ⟨o, _, hok⟩ := hs.objs l _ hd
        obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
        simp [ObjTy.view, sub] at hview
      | intrinsic _ =>
        rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all
  obtain ⟨l, d, rfl, hd, hdk⟩ := this
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  rcases hdk with ⟨e, rfl⟩ | ⟨ts, rfl⟩
  · obtain ⟨⟨len, hk, _, _⟩, hr⟩ := hok
    exact ⟨l, o, e, len, true, rfl, ho, hk, hr⟩
  · obtain ⟨⟨hk, _, _⟩, hr⟩ := hok
    exact ⟨l, o, _, ts.length, true, rfl, ho, hk, hr⟩

/-- An admitted array method read from a value of an array or tuple type: the library's built-in. -/
theorem array_method_found {σ : List (String × Ty)} (hs : StoreOK W s) (hl : LibraryOK W s)
    {st : Ty} {v : Value} (hv : ValueHasType W v (st.subst σ)) {t : Ty} {ro : Bool} {m : String}
    {F : Ty} (hm : arrayMethod t ro m = some F)
    (hst : (∃ e, st = .array e ro ∧ t = e) ∨ (∃ ts ro', st = .tuple ts ro' ∧ t = Ty.ofMembers ts))
    {call : CallFn} :
    ∃ f fo b, run (getMember call v (.string (JSString.ofString m))) s = (.ok (.object f), s) ∧
      s.obj? f = some fo ∧ fo.kind = .builtin b ∧ BuiltinOK b (F.subst σ) ∧
      ∀ d, W.objs f = some d → d.storage = false := by
  obtain ⟨b, hma, hb⟩ := hl.arrayMethods (t.subst σ) ro m (F.subst σ)
    (by rw [← arrayMethod_subst, hm]; rfl)
  obtain ⟨ao, w, e, c, f, fo, hao, hown, hu, hf, hfk, hns⟩ := hma
  obtain ⟨l, o, t', len, wr, rfl, ho, hk, hr⟩ := hv.array_obj hs (by
    rcases hst with ⟨e, rfl, _⟩ | ⟨ts, ro', rfl, _⟩
    · exact .inl ⟨e, ro, rfl⟩
    · exact .inr ⟨ts, ro', rfl⟩)
  obtain ⟨hki, hkl⟩ := arrayMethod_key hm
  have hfind : FindsProp s (PropertyKey.ofString m) l (some (.data (.object f) w e c)) :=
    .proto ho (hr.ownProperty_none hk hki hkl) (by rw [hr.2.2.1]; rfl) hr.1 (.own hao hown)
  refine ⟨f, fo, b, ?_, hf, hfk, hb, hns⟩
  rw [show PropertyKey.ofString m = .string (JSString.ofString m) from rfl] at hfind
  rw [run_getMember_object hs hfind, run_propertyValue_data]

/-- A method of `Array.prototype` read from a value of an array or tuple type. -/
theorem array_proto_method_found (hs : StoreOK W s) {σ : List (String × Ty)} {st : Ty} {v : Value}
    (hv : ValueHasType W v (st.subst σ)) (hst : (∃ e ro, st = .array e ro) ∨ (∃ ts ro, st = .tuple ts ro))
    {m b : String} (hma : MethodAt W s s.intrinsics.arrayPrototype m b)
    (hk : (∀ i, PropertyKey.ofString m ≠ .ofNat i) ∧ PropertyKey.ofString m ≠ .string lengthKey) {call : CallFn} :
    ∃ f fo, run (getMember call v (.string (JSString.ofString m))) s = (.ok (.object f), s) ∧
      s.obj? f = some fo ∧ fo.kind = .builtin b ∧ ∀ d, W.objs f = some d → d.storage = false := by
  obtain ⟨ao, w, e, c, f, fo, hao, hown, _, hf, hfk, hns⟩ := hma
  obtain ⟨l, o, t', len, wr, rfl, ho, hkd, hr⟩ := hv.array_obj hs hst
  have hfind : FindsProp s (PropertyKey.ofString m) l (some (.data (.object f) w e c)) :=
    .proto ho (hr.ownProperty_none hkd hk.1 hk.2) (by rw [hr.2.2.1]; rfl) hr.1 (.own hao hown)
  refine ⟨f, fo, ?_, hf, hfk, hns⟩
  rw [show PropertyKey.ofString m = .string (JSString.ofString m) from rfl] at hfind
  rw [run_getMember_object hs hfind, run_propertyValue_data]

/-- An admitted string method read from a string: the library's built-in. -/
theorem string_method_found (hs : StoreOK W s) (hl : LibraryOK W s) {str : JSString} {m : String}
    {F : Ty} (hm : stringMethod m = some F) {call : CallFn} :
    ∃ f fo b, run (getMember call (.string str) (.string (JSString.ofString m))) s = (.ok (.object f), s) ∧
      s.obj? f = some fo ∧ fo.kind = .builtin b ∧ BuiltinOK b F ∧
      ∀ d, W.objs f = some d → d.storage = false := by
  obtain ⟨b, hma, hb⟩ := hl.stringMethods m F hm
  obtain ⟨so, w, e, c, f, fo, hso, hown, _, hf, hfk, hns⟩ := hma
  obtain ⟨hki, hkl⟩ := stringMethod_key hm
  have hfind : FindsProp s (PropertyKey.ofString m) s.intrinsics.stringPrototype
      (some (.data (.object f) w e c)) := .own hso hown
  refine ⟨f, fo, b, ?_, hf, hfk, hb, hns⟩
  have hprim : primitiveOwnProperty? (.string str) (PropertyKey.ofString m) = none := by
    simp only [primitiveOwnProperty?]
    split
    · rename_i h; exact absurd (by simpa using h) hkl
    · cases h : (PropertyKey.ofString m).isArrayIndex? with
      | none => rfl
      | some i => exact absurd (Logic.PropertyKey.eq_ofNat_of_isArrayIndex? h) (hki i)
  have hprim' : primitiveOwnProperty? (.string str) (.string (JSString.ofString m)) = none := hprim
  have hfind' : FindsProp s (.string (JSString.ofString m)) s.intrinsics.stringPrototype
      (some (.data (.object f) w e c)) := hfind
  simp only [getMember, getV, getPropOf, findPrimitiveProperty?, primitivePrototype, Bool.false_eq_true,
    ↓reduceIte]
  rw [run_bind, run_toPropertyKey_string]
  simp only [hprim', run_bind, JS.intrinsics, Logic.run_get, run_pure]
  rw [run_findProperty hs hfind']
  rfl

end found

section call

variable {Γ : Ctx} {σ : List (String × Ty)} {W : StoreTy} {s : State} {env : EnvLoc}

/-- After the callee: the arguments, the check that the callee is callable, the call, and the facts
calls preserve. -/
theorem safe_call_tail {P : Expr → Prop} {j : Nat} (hargs : ArgsSafe P j)
    {args : List ArrayElem} (hP : ∀ el ∈ args, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e) {ps : List Ty}
    {rest : Option Ty} {Φ₁ : Flow} {Φa : Fl} {f thisV : Value} {τ : Ty}
    (ha : HasArgs Γ (some Φ₁) args ps rest Φa) (hc : Γ.Covers (ArrayElem.summaries args))
    (ht : Typed W s env Γ σ Φ₁) (hfv : f.Valid s)
    (hcall : ∀ W₂ s₂ vs, Step W s W₂ s₂ env (ArrayElem.summaries args) [] →
      ArgsHaveTypes W₂ vs (ps.map (·.subst σ)) (rest.map (·.subst σ)) → (∀ v ∈ vs, v.Valid s₂) →
      CallOut W₂ s₂ (τ.subst σ) (run (callFunction (j + 1) f thisV vs) s₂)) :
    Out W s env (ArrayElem.summaries args ++ { calls := true }) []
      (ExprR env Γ σ τ (Φa.map (·.afterCall Γ)) (Φa.map (·.afterCall Γ)))
      (run (do
        let argv ← evalArgs (j + 1) env args
        let c ← isCallable f
        if c = true then callFunction (j + 1) f thisV argv
        else do
          throwError .type "Value is not a function"
          callFunction (j + 1) f thisV argv) s) := by
  simp only [evalArgs, bind_assoc]
  refine Out.bind_into (sm₂ := { calls := true }) ht.store ht.env
    (hargs args (m := j) (by omega) hP ha hc ht)
    (fun W₂ vals s₂ hst₂ ⟨vs, hvs, hargs, hvv, hfa⟩ => ?_) (fun _ h => h) (fun h => h)
  subst hvs
  simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id', pure_bind]
  obtain ⟨b, hb⟩ := run_isCallable (s := s₂) (Value.Valid.mono hst₂.preserves.objs_size hfv)
  rw [run_bind, hb]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_bind, run_throwError]
    have := Out.throwError (α := Unit) (env := env) (sm := { calls := true }) (inits := [])
      (R := fun _ _ _ => True) hst₂.ok (ht.library.step hst₂).toRealmOK .type "Value is not a function"
    rw [run_throwError] at this
    exact this
  | true =>
  simp only [↓reduceIte]
  refine ((hcall W₂ s₂ vs hst₂ hargs hvv).out (env := env) (sm := { calls := true }) (inits := []) rfl).mono
    (fun _ h => h) (fun h => h) (fun _ h => h) (fun W₃ v s₃ hst₃ ⟨hvt, hvv'⟩ => ⟨hvv', hvt, ?_⟩)
  obtain ⟨Φ₂, rfl, hf₂⟩ := hfa.some_of
  simp only [ite_self, Option.map_some]
  have hfr := hf₂.frame hst₂.ok hst₃.ext hst₃.ok hst₃.preserves hst₃.assigns hst₃.newEnvs
  exact FlowOK.congr hfr (by simp [Flow.weaken, Flow.forget_nil, Flow.capture])
    (by simp [Flow.weaken, Flow.forget_nil, Flow.capture])

theorem run_evalExpr_call_member {j : Nat} {o : Expr} {name : String} {args : List ArrayElem}
    (s : State) :
    run (evalExpr (j + 2) env (.call (.member o name) args)) s =
      run (do
        let b ← evalExpr j env o
        let f ← getMember (callFunction j) b (.string (JSString.ofString name))
        let argv ← evalArgs (j + 1) env args
        let c ← isCallable f
        if c = true then callFunction (j + 1) f b argv
        else do
          throwError .type "Value is not a function"
          callFunction (j + 1) f b argv) s := by
  simp only [evalExpr, evalRef, getRef, getMember, getV, bind_assoc, pure_bind, Ref.thisValue]
  rw [run_bind, run_bind]
  rcases run (evalExpr j env o) s with ⟨r, s₁⟩
  rcases r with e | b
  · rfl
  · dsimp only
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> first
      | (simp only [run_bind, run_throwError]; done)
      | (simp only [run_bind, run_toPropertyKey_string]
         generalize run (getPropOf _ _ _ _) s₁ = r
         rcases r with ⟨r, s₂⟩
         rcases r with e | f <;> rfl)

end call

theorem Ty.members_fn (a : List String) (r : Ty) (ps : List Ty) (rest : Option Ty) (res : Ty) :
    (Ty.fn a r ps rest res).members = [.fn a r ps rest res] := by
  rw [Ty.members] <;> simp

theorem readField_method {fs : List Field} {m : String} {F : Ty}
    (h : methodTy (.object fs) m = some F) : (Ty.object fs).readField m = some F := by
  have hm : (Ty.object fs).members = [.object fs] := by rw [Ty.members] <;> simp
  simp only [methodTy, Ty.field?] at h
  cases hl : fs.lookup m with
  | none => rw [hl] at h; cases h
  | some p =>
    obtain ⟨mode, f⟩ := p
    rw [hl] at h
    cases f with
    | fn a r ps rest res =>
      simp only at h
      split at h
      · cases h
      · rename_i hmode
        cases h
        simp only [Ty.readField, hm, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mapM_cons,
          List.mapM_nil, Ty.field?, hl, hmode, Option.map_some]
        simp [Ty.ofMembers, Ty.members_fn, List.eraseDups_cons]
    | _ => simp at h

theorem Ty.under_nil (σ : List (String × Ty)) : Ty.under σ [] = σ :=
  List.filter_eq_self.mpr (by simp)

/-- Substitution passes into a callback method's type, under its type parameters. -/
theorem arrayCallbackMethod_subst (σ : List (String × Ty)) {t : Ty} {m : String} {tps : List String}
    {recv : Ty} {ps : List Ty} {rest : Option Ty} {res : Ty}
    (h : arrayCallbackMethod t m = some (.fn tps recv ps rest res)) :
    arrayCallbackMethod (t.subst (Ty.under σ tps)) m = some ((Ty.fn tps recv ps rest res).subst σ) := by
  unfold arrayCallbackMethod at h ⊢
  split at h <;> simp only [Option.some.injEq, Ty.fn.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h <;>
    simp [elemCallback, mapVar, Ty.lookup_under, Ty.under_nil]

theorem arrayMethod_tps {t : Ty} {ro : Bool} {m : String} {tps : List String} {recv : Ty}
    {ps : List Ty} {rest : Option Ty} {res : Ty} (h : arrayMethod t ro m = some (.fn tps recv ps rest res)) :
    tps = [] := by
  unfold arrayMethod at h
  split at h <;> simp_all

theorem stringMethod_tps {m : String} {tps : List String} {recv : Ty} {ps : List Ty}
    {rest : Option Ty} {res : Ty} (h : stringMethod m = some (.fn tps recv ps rest res)) : tps = [] := by
  unfold stringMethod at h
  split at h <;> simp_all

/-- A call of a built-in function object that typed code may not write, through its contract at a
type without type parameters. -/
theorem builtin_call_out {W W₂ : StoreTy} {s s₂ : State} {f : Loc} {fo : Obj} {bn : String}
    {recv : Ty} {ps : List Ty} {rest : Option Ty} {res : Ty} {thisV : Value} {vs : List Value}
    {env : EnvLoc} {sm : Summary} {k : Nat} (hb : BuiltinOK bn (.fn [] recv ps rest res))
    (hf : s.obj? f = some fo) (hk : fo.kind = .builtin bn) (hns : ∀ d, W.objs f = some d → d.storage = false)
    (hst : Step W s W₂ s₂ env sm []) (ht : ValueHasType W₂ thisV recv) (htv : thisV.Valid s₂)
    (ha : ArgsHaveTypes W₂ vs ps rest) (hav : ∀ v ∈ vs, v.Valid s₂) (hr : RealmOK W₂ s₂) :
    CallOut W₂ s₂ res (run (callFunction k (.object f) thisV vs) s₂) := by
  have hf₂ : s₂.obj? f = some fo := by
    rcases hst.preserves.objs f fo hf with ⟨d, hd, hstor⟩ | h
    · rw [hns d hd] at hstor; cases hstor
    · exact h
  obtain ⟨hout, hkeep⟩ := hb [] recv ps rest res [] rfl rfl W₂ s₂ k f fo thisV vs hst.ok hr hf₂ hk
    (by simpa using ht) htv (by simpa using ha) hav
  have := hout.callOut hkeep
  rw [Ty.subst_nil] at this
  exact this

section methodcall

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State} {env : EnvLoc}

/-- A call of a method of a value: an admitted array or string method, a callback method of an
array, whose contract holds when calls with less fuel are safe, or a function-typed property of an
object. -/
theorem safe_callMethod {P : Expr → Prop} {k : Nat} (ih : ∀ j ≤ k, ExprSafe P j)
    (hargs : ∀ n < k, ArgsSafe P n) (hcall : CallSafe k) (hcalls : ∀ n < k, CallSafe n)
    (hcb : ∀ t m F, arrayCallbackMethod t m = some F → BuiltinCallOK ("Array.prototype." ++ m) F)
    {o : Expr} {name : String} {args : List ArrayElem} (hPo : P o)
    (hP : ∀ el ∈ args, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e) {st : Ty} {tps : List String} {recv : Ty}
    {ps : List Ty} {rest : Option Ty} {res : Ty} {ot of Φa : Fl} {targs : List Ty}
    (hdo : HasType Γ (some Φ) o st ot of) (hm : methodTy st name = some (.fn tps recv ps rest res))
    (hlen : targs.length = tps.length) (hwf : targs.all Γ.wf = true)
    (hav : Ty.argsAvoid recv ps rest res targs = true)
    (hr : sub st (recv.subst (tps.zip targs)) = true)
    (ha : HasArgs Γ (Fl.val ot of) args (ps.map (·.subst (tps.zip targs)))
      (rest.map (·.subst (tps.zip targs))) Φa)
    (hc : Γ.Covers (Expr.call (.member o name) args).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.call (.member o name) args).summary []
      (ExprR env Γ σ (res.subst (tps.zip targs)) (Φa.map (·.afterCall Γ)) (Φa.map (·.afterCall Γ)))
      (run (evalExpr (k + 1) env (.call (.member o name) args)) s) := by
  cases k with
  | zero => simp only [evalExpr, evalRef, run_bind, run_throw]; trivial
  | succ j =>
  rw [run_evalExpr_call_member]
  rw [show (Expr.call (.member o name) args).summary =
    o.summary ++ ArrayElem.summaries args ++ { calls := true } by simp only [Expr.summary]] at hc ⊢
  refine Out.bind_into (sm₂ := ArrayElem.summaries args ++ { calls := true }) ht.store ht.env
    (ih j (by omega) hPo hdo hc.left.left ht) (fun W₁ b s₁ hst ⟨hbv, hbt, hbf⟩ => ?_)
    (fun y hy => by simp only [Summary.append_assigned, List.mem_append, or_assoc] at hy ⊢; exact hy)
    (fun h => by simp only [Summary.append_calls, Bool.or_eq_true, or_assoc] at h ⊢; exact h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hbf.val hst.ok).some_of
  rw [heq] at ha
  have ht₁ := ht.next hst hf₁
  have hs₁ := hst.ok
  have hl₁ := ht₁.library
  suffices hmeth : Out W₁ s₁ env {} [] (fun W' f s' => f.Valid s' ∧ ∀ W₂ s₂ vs,
      Step W' s' W₂ s₂ env (ArrayElem.summaries args) [] →
      ArgsHaveTypes W₂ vs ((ps.map (·.subst (tps.zip targs))).map (·.subst σ))
        ((rest.map (·.subst (tps.zip targs))).map (·.subst σ)) → (∀ v ∈ vs, v.Valid s₂) →
      CallOut W₂ s₂ ((res.subst (tps.zip targs)).subst σ) (run (callFunction (j + 1) f b vs) s₂))
      (run (getMember (callFunction j) b (.string (JSString.ofString name))) s₁) by
    refine Out.bind_into (sm₂ := ArrayElem.summaries args ++ { calls := true }) hs₁ ht₁.env hmeth
      (fun W₂ f s₂ hst₂ ⟨hfv, hcf⟩ => ?_) (by simp) (by simp)
    have hfl := hf₁.frame hs₁ hst₂.ext hst₂.ok hst₂.preserves hst₂.assigns hst₂.newEnvs
    have ht₂ := ht₁.next hst₂ (FlowOK.congr (Ψ := Φ₁) hfl (by simp [Flow.weaken, Flow.forget_nil, Flow.capture])
      (by simp [Flow.weaken, Flow.forget_nil, Flow.capture]))
    exact safe_call_tail (hargs j (by omega)) hP ha hc.left.right ht₂ hfv hcf
  have hthis : ValueHasType W₁ b ((recv.subst (tps.zip targs)).subst σ) :=
    hbt.of_subtype (sub_subst σ _ _ hr)
  have callback : ∀ e, arrayCallbackMethod e name = some (.fn tps recv ps rest res) →
      ((∃ e' ro, st = .array e' ro) ∨ (∃ ts ro, st = .tuple ts ro)) →
      Out W₁ s₁ env {} [] (fun W' f s' => f.Valid s' ∧ ∀ W₂ s₂ vs,
        Step W' s' W₂ s₂ env (ArrayElem.summaries args) [] →
        ArgsHaveTypes W₂ vs ((ps.map (·.subst (tps.zip targs))).map (·.subst σ))
          ((rest.map (·.subst (tps.zip targs))).map (·.subst σ)) → (∀ v ∈ vs, v.Valid s₂) →
        CallOut W₂ s₂ ((res.subst (tps.zip targs)).subst σ) (run (callFunction (j + 1) f b vs) s₂))
        (run (getMember (callFunction j) b (.string (JSString.ofString name))) s₁) := by
    intro e hm' hst
    have hσ := ht.tvars
    have hcl := ht.closed
    obtain ⟨f, fo, hrun, hf, hfk, hns⟩ := array_proto_method_found (call := callFunction j) hs₁ hbt hst
      (hl₁.callbackMethods name (arrayCallbackMethod_name hm')) (arrayCallbackMethod_key hm')
    rw [hrun]
    refine ⟨W₁, Step.refl hs₁ env {} [], Logic.lt_of_obj? hf, fun W₂ s₂ vs hst₂ hargs hvv => ?_⟩
    let σ' := tps.zip (targs.map (·.subst σ))
    have hσ' : σ'.map (·.1) = tps := List.map_fst_zip (by simp [hlen])
    have hcl' : Closed σ' := by
      intro p hp
      have hu := (List.of_mem_zip hp).2
      obtain ⟨u, hu', heq⟩ := List.mem_map.mp hu
      rw [← heq]
      exact Ty.subst_closed_of_wf hcl hσ (List.all_eq_true.mp hwf u hu')
    have hf₂ : s₂.obj? f = some fo := keep_obj hst₂.preserves hf hns
    have hco := hcb _ name _ (arrayCallbackMethod_subst σ hm') j (hcalls j (by omega))
      (Ty.subst_fn σ tps recv ps rest res) hσ' hcl' hst₂.ok (hl₁.step hst₂)
      (hst₂.closures ht₁.closures) hf₂ hfk
      (by
        rw [← inst_subst hcl hlen (argsAvoid_hyg hav (by simp))]
        exact ValueHasType.mono hst₂.ext _ hthis)
      (Value.Valid.mono hst₂.preserves.objs_size hbv)
      (by
        have e1 : (ps.map (·.subst (Ty.under σ tps))).map (·.subst σ') =
            (ps.map (·.subst (tps.zip targs))).map (·.subst σ) := by
          simp only [List.map_map]
          exact List.map_congr_left fun p hp => (inst_subst hcl hlen (argsAvoid_hyg hav (by simp [hp]))).symm
        have e2 : (rest.map (·.subst (Ty.under σ tps))).map (·.subst σ') =
            (rest.map (·.subst (tps.zip targs))).map (·.subst σ) := by
          cases rest with
          | none => rfl
          | some r =>
            simp only [Option.map_some, Option.some.injEq]
            exact (inst_subst hcl hlen (argsAvoid_hyg hav (by simp))).symm
        rw [e1, e2]; exact hargs)
      hvv
    rw [← inst_subst hcl hlen (argsAvoid_hyg hav (by simp))] at hco
    exact hco
  cases st with
  | array e ro =>
    cases harr : arrayMethod e ro name with
    | none =>
      exact callback e (by simpa [methodTy, harr] using hm) (.inl ⟨e, ro, rfl⟩)
    | some F₀ =>
    have hm' : arrayMethod e ro name = some (.fn tps recv ps rest res) := by
      simpa [methodTy, harr] using hm
    obtain ⟨f, fo, bn, hrun, hf, hfk, hbo, hns⟩ :=
      array_method_found (call := callFunction j) hs₁ hl₁ hbt hm' (.inl ⟨e, rfl, rfl⟩)
    obtain rfl := arrayMethod_tps hm'
    obtain rfl : targs = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hrun]
    refine ⟨W₁, Step.refl hs₁ env {} [], Logic.lt_of_obj? hf, fun W₂ s₂ vs hst₂ hargs hvv => ?_⟩
    rw [Ty.subst_fn, Ty.under_nil] at hbo
    simp only [List.zip_nil_left, Ty.subst_nil, List.map_id', Option.map_id'] at hargs hthis ⊢
    exact builtin_call_out hbo hf hfk hns hst₂ (ValueHasType.mono hst₂.ext _ hthis)
      (Value.Valid.mono hst₂.preserves.objs_size hbv) hargs hvv
      (hl₁.step hst₂).toRealmOK
  | tuple ts ro =>
    cases harr : arrayMethod (Ty.ofMembers ts) true name with
    | none =>
      exact callback _ (by simpa [methodTy, harr] using hm) (.inr ⟨ts, ro, rfl⟩)
    | some F₀ =>
    have hm' : arrayMethod (Ty.ofMembers ts) true name = some (.fn tps recv ps rest res) := by
      simpa [methodTy, harr] using hm
    obtain ⟨f, fo, bn, hrun, hf, hfk, hbo, hns⟩ :=
      array_method_found (call := callFunction j) hs₁ hl₁ hbt hm' (.inr ⟨ts, ro, rfl, rfl⟩)
    obtain rfl := arrayMethod_tps hm'
    obtain rfl : targs = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hrun]
    refine ⟨W₁, Step.refl hs₁ env {} [], Logic.lt_of_obj? hf, fun W₂ s₂ vs hst₂ hargs hvv => ?_⟩
    rw [Ty.subst_fn, Ty.under_nil] at hbo
    simp only [List.zip_nil_left, Ty.subst_nil, List.map_id', Option.map_id'] at hargs hthis ⊢
    exact builtin_call_out hbo hf hfk hns hst₂ (ValueHasType.mono hst₂.ext _ hthis)
      (Value.Valid.mono hst₂.preserves.objs_size hbv) hargs hvv
      (hl₁.step hst₂).toRealmOK
  | string =>
    have hm' : stringMethod name = some (.fn tps recv ps rest res) := hm
    obtain ⟨str, rfl⟩ : ∃ str, b = .string str := by simpa [ValueHasType] using hbt
    obtain ⟨f, fo, bn, hrun, hf, hfk, hbo, hns⟩ :=
      string_method_found (str := str) (call := callFunction j) hs₁ hl₁ hm'
    obtain rfl := stringMethod_tps hm'
    obtain rfl : targs = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hrun]
    refine ⟨W₁, Step.refl hs₁ env {} [], Logic.lt_of_obj? hf, fun W₂ s₂ vs hst₂ hargs hvv => ?_⟩
    have hcl := stringMethod_subst σ name
    rw [hm'] at hcl
    simp only [Option.map_some, Option.some.injEq, Ty.subst_fn, Ty.under_nil, Ty.fn.injEq,
      true_and] at hcl
    obtain ⟨hrecv, hps, hrest, hres⟩ := hcl
    simp only [List.zip_nil_left, Ty.subst_nil, List.map_id', Option.map_id'] at hargs hthis ⊢
    rw [hres]
    rw [hps, hrest] at hargs
    rw [hrecv] at hthis
    exact builtin_call_out hbo hf hfk hns hst₂ (ValueHasType.mono hst₂.ext _ hthis) trivial hargs hvv
      (hl₁.step hst₂).toRealmOK
  | lit l =>
    cases l with
    | str str0 =>
      have hm' : stringMethod name = some (.fn tps recv ps rest res) := hm
      obtain ⟨str, rfl⟩ : ∃ str, b = .string str := ⟨str0, by simpa [ValueHasType] using hbt⟩
      obtain ⟨f, fo, bn, hrun, hf, hfk, hbo, hns⟩ :=
        string_method_found (str := str) (call := callFunction j) hs₁ hl₁ hm'
      obtain rfl := stringMethod_tps hm'
      obtain rfl : targs = [] := List.eq_nil_of_length_eq_zero hlen
      rw [hrun]
      refine ⟨W₁, Step.refl hs₁ env {} [], Logic.lt_of_obj? hf, fun W₂ s₂ vs hst₂ hargs hvv => ?_⟩
      have hcl := stringMethod_subst σ name
      rw [hm'] at hcl
      simp only [Option.map_some, Option.some.injEq, Ty.subst_fn, Ty.under_nil, Ty.fn.injEq,
        true_and] at hcl
      obtain ⟨hrecv, hps, hrest, hres⟩ := hcl
      simp only [List.zip_nil_left, Ty.subst_nil, List.map_id', Option.map_id'] at hargs hthis ⊢
      rw [hres]
      rw [hps, hrest] at hargs
      rw [hrecv] at hthis
      exact builtin_call_out hbo hf hfk hns hst₂ (ValueHasType.mono hst₂.ext _ hthis) trivial hargs hvv
        (hl₁.step hst₂).toRealmOK
    | _ => simp [methodTy] at hm
  | object fs =>
    have hrf := readField_method hm
    have hσ := ht.tvars
    have hcl := ht.closed
    refine (readField_out (k := j) hs₁ hbt hrf (show EnvMatches W₁ s₁ env Γ σ (some Φ₁) from hf₁)).mono
      (fun _ h => h) (fun h => h) (fun _ h => h)
      (fun W' f s' hst' ⟨hfv, hft, _⟩ => ⟨hfv, fun W₂ s₂ vs hst₂ hargs hvv => ?_⟩)
    let σ' := tps.zip (targs.map (·.subst σ))
    have hσ' : σ'.map (·.1) = tps := List.map_fst_zip (by simp [hlen])
    have hcl' : Closed σ' := by
      intro p hp
      have hu := (List.of_mem_zip hp).2
      obtain ⟨u, hu', heq⟩ := List.mem_map.mp hu
      rw [← heq]
      exact Ty.subst_closed_of_wf hcl hσ (List.all_eq_true.mp hwf u hu')
    have hco := hcall (f := f) (F := (Ty.fn tps recv ps rest res).subst σ) (σ := σ') (thisV := b)
      (args := vs) hst₂.ok ((hl₁.step hst').step hst₂) (hst₂.closures (hst'.closures ht₁.closures))
      (ValueHasType.mono hst₂.ext _ hft) (Ty.subst_fn σ tps recv ps rest res) hσ' hcl'
      (by
        rw [← inst_subst hcl hlen (argsAvoid_hyg hav (by simp))]
        exact ValueHasType.mono (hst'.ext.trans hst₂.ext) _ hthis)
      (Value.Valid.mono (Nat.le_trans hst'.preserves.objs_size hst₂.preserves.objs_size) hbv)
      (by
        have e1 : (ps.map (·.subst (Ty.under σ tps))).map (·.subst σ') =
            (ps.map (·.subst (tps.zip targs))).map (·.subst σ) := by
          simp only [List.map_map]
          exact List.map_congr_left fun p hp => (inst_subst hcl hlen (argsAvoid_hyg hav (by simp [hp]))).symm
        have e2 : (rest.map (·.subst (Ty.under σ tps))).map (·.subst σ') =
            (rest.map (·.subst (tps.zip targs))).map (·.subst σ) := by
          cases rest with
          | none => rfl
          | some r =>
            simp only [Option.map_some, Option.some.injEq]
            exact (inst_subst hcl hlen (argsAvoid_hyg hav (by simp))).symm
        rw [e1, e2]; exact hargs)
      hvv
    rw [← inst_subst hcl hlen (argsAvoid_hyg hav (by simp))] at hco
    exact hco
  | intrinsic n c =>
    simp only [methodTy] at hm
    split at hm
    · rename_i bn F hlk
      cases hm
      have hin := lookup_mem_beq hlk
      have hF : Ty.fn tps recv ps rest res = predicateFn := by
        rcases intrinsicMembers_ty hin with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · cases h
      simp only [predicateFn, Ty.fn.injEq] at hF
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
      obtain rfl : targs = [] := List.eq_nil_of_length_eq_zero hlen
      rw [Ty.subst_intrinsic] at hbt
      obtain ⟨l, o, fv, rfl, ho, hrun, _, hfv, _, hfb⟩ :=
        hbt.intrinsic_member (call := callFunction j) hs₁ hlk
      obtain ⟨f, rfl, hWf⟩ := hfb bn rfl
      obtain ⟨fo, hf, hfok⟩ := hs₁.objs f _ hWf
      have hbo := hl₁.builtins f bn _ hWf
      rw [hrun]
      refine ⟨W₁, Step.refl hs₁ env {} [], hfv, fun W₂ s₂ vs hst₂ hargs hvv => ?_⟩
      simp only [List.zip_nil_left, Ty.subst_nil, List.map_cons, List.map_nil, Option.map_none,
        Ty.subst_unknown, Ty.subst_boolean] at hargs hthis ⊢
      exact builtin_call_out hbo hf hfok.2 (fun d hd => by rw [hWf] at hd; cases hd; rfl) hst₂
        (ValueHasType.mono hst₂.ext _ hthis) (Value.Valid.mono hst₂.preserves.objs_size hbv) hargs hvv
        (hl₁.step hst₂).toRealmOK
    · cases hm
  | _ => simp [methodTy] at hm

end methodcall

end JS.Types
