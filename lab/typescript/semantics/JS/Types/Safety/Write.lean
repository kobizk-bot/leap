import JS.Types.Safety.Library

/-!
# Writes to storage objects

Replacing an object of a storage type by one that agrees with the type, keeping its prototype and
its kind up to the growth of an array, keeps the store typing and every flow fact: environment
records are untouched, bounds facts survive since arrays only grow, and the prototype chains that
record types depend on end at `Object.prototype`, which is no storage object.
-/

namespace JS.Types

/-- An object kind after a write: the same, an array with at least as many elements, or a
built-in iterator in another state. -/
def KindGrows (k k' : ObjKind) : Prop :=
  k' = k ∨ (∃ len len' w, k = .array len w ∧ k' = .array len' w ∧ len ≤ len') ∨
    (∃ b g g', k = .generator b g ∧ k' = .generator b g') ∨
    ((∀ c, k ≠ .closure c) ∧ (∀ c, k' ≠ .closure c) ∧ (∀ n w, k ≠ .array n w) ∧ ∀ n w, k' ≠ .array n w)

section write

variable {W : StoreTy} {s : State} {l : Loc} {o o' : Obj} {d : ObjTy}
  (ho : s.obj? l = some o) (hd : W.objs l = some d) (hsd : d.storage = true)
  (hp : o'.proto = o.proto) (hk : KindGrows o.kind o'.kind)

include ho in
theorem setObj_obj?_eq : ({ s with objs := s.objs.set! l o' } : State).obj? l = some o' := by
  simp [obj?_lt ho]

theorem setObj_obj?_ne {l' : Loc} (h : l' ≠ l) :
    ({ s with objs := s.objs.set! l o' } : State).obj? l' = s.obj? l' := by
  simp [Ne.symm h]

theorem setObj_resolves {env l' : EnvLoc} {x : String} :
    Resolves ({ s with objs := s.objs.set! l o' } : State) env x l' ↔ Resolves s env x l' := by
  constructor
  · intro h
    induction h with
    | here he hx => exact .here he hx
    | outer he hx hu ho _ ih => exact .outer he hx hu ho ih
  · intro h
    induction h with
    | here he hx => exact .here he hx
    | outer he hx hu ho _ ih => exact .outer he hx hu ho ih

theorem setObj_binding {env l' : EnvLoc} {x : String} {b : Binding} :
    BindingAt ({ s with objs := s.objs.set! l o' } : State) env x l' b ↔ BindingAt s env x l' b := by
  simp only [BindingAt, setObj_resolves]
  rfl

theorem setObj_this {env : EnvLoc} {v : Value} (h : ThisIs s env v) :
    ThisIs ({ s with objs := s.objs.set! l o' } : State) env v := by
  induction h with
  | here he ht hv => exact .here he ht hv
  | outer he ht ho _ ih => exact .outer he ht ho ih

include ho hk in
theorem setObj_kind {l' : Loc} {len : Nat} {w : Bool}
    (h : (s.obj? l').map (·.kind) = some (.array len w)) :
    ∃ len', (({ s with objs := s.objs.set! l o' } : State).obj? l').map (·.kind) = some (.array len' w) ∧
      len ≤ len' := by
  by_cases hl : l' = l
  · subst hl
    rw [ho, Option.map_some, Option.some.injEq] at h
    rw [setObj_obj?_eq ho, Option.map_some]
    rcases hk with hk | ⟨len₁, len₂, w', h₁, h₂, hle⟩ | ⟨b, g, g', h₁, _⟩ | ⟨_, _, hna, _⟩
    · exact ⟨len, by rw [hk, h], Nat.le_refl _⟩
    · rw [h₁] at h
      cases h
      exact ⟨len₂, by rw [h₂], hle⟩
    · rw [h₁] at h; cases h
    · exact absurd h (hna len w)
  · rw [setObj_obj?_ne hl]
    exact ⟨len, h, Nat.le_refl _⟩

include ho hk in
theorem setObj_flowOK {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} (h : FlowOK W s env Γ σ Φ) :
    FlowOK W ({ s with objs := s.objs.set! l o' } : State) env Γ σ Φ := by
  refine ⟨fun x vt hx => ?_, fun y l bs t hr => h.scope y l bs t (setObj_resolves.mp hr), h.types,
    fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, rest⟩ := h.vars x vt hx
    exact ⟨l, b, bs, setObj_binding.mpr hb, rest⟩
  · obtain ⟨ha, hi', la, ba, loc, len, w, n, hba, hbv, hkind, hidx, hn⟩ := h.bounds i a hi
    obtain ⟨len', hkind', hle⟩ := setObj_kind ho hk hkind
    refine ⟨ha, hi', la, ba, loc, len', w, n, setObj_binding.mpr hba, hbv, hkind', ?_, by omega⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      exact ⟨li, bi, ni, setObj_binding.mpr hbi, hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    exact ⟨v, setObj_this hv, hty⟩

include ho hk in
theorem setObj_closureHasType {c : Closure} {F : Ty} (h : ClosureHasType W s c F) :
    ClosureHasType W ({ s with objs := s.objs.set! l o' } : State) c F := by
  obtain ⟨f, Γc, F₀, σ, hc, hkc, hf, hwf, hwF, hF, hσ, hcl, he, hsh⟩ := h
  exact ⟨f, Γc, F₀, σ, hc, hkc, hf, hwf, hwF, hF, hσ, hcl, setObj_flowOK ho hk he,
    fun y hy l bs t hr => hsh y hy l bs t (setObj_resolves.mp hr)⟩

include hd hsd in
/-- `Object.prototype` is no storage object. -/
theorem objectPrototype_ne (hl : RealmOK W s) : s.intrinsics.objectPrototype ≠ l := by
  rintro rfl
  have := hl.storage _ (by simp [libraryObjects]) d hd
  rw [hsd] at this
  cases this

/-- Nothing precedes `Object.prototype` on its chain. -/
theorem setObj_prototypeLacks (hl : RealmOK W s) (hne : s.intrinsics.objectPrototype ≠ l)
    {name : PropertyKey} (h : PrototypeLacks s name (some s.intrinsics.objectPrototype)) :
    PrototypeLacks ({ s with objs := s.objs.set! l o' } : State) name (some s.intrinsics.objectPrototype) := by
  obtain ⟨op, hop, hopp, _⟩ := hl.objectProto
  cases h with
  | step ho' hown hu _ =>
    rw [hop] at ho'
    cases ho'
    exact .step (by rw [setObj_obj?_ne hne]; exact hop) hown hu (by rw [hopp]; exact .root)

include ho hk in
theorem setObj_objOK (hl : RealmOK W s) (hne : s.intrinsics.objectPrototype ≠ l) {o₂ : Obj}
    {d₂ : ObjTy} (h : ObjOK W s o₂ d₂) : ObjOK W ({ s with objs := s.objs.set! l o' } : State) o₂ d₂ := by
  cases d₂ with
  | record fs =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun n m t hm => ?_⟩
    have := h.2.2.2 n m t hm
    revert this
    split
    · exact id
    · exact id
    · exact fun h' => ⟨h'.1, h'.2.1, by
        rw [h.2.2.1] at h' ⊢; exact setObj_prototypeLacks hl hne h'.2.2⟩
  | array t => exact h
  | tuple ts => exact h
  | function F =>
    refine ⟨h.1, ?_⟩
    have := h.2
    revert this
    split
    · exact setObj_closureHasType ho hk
    · exact id
  | builtin name F => exact h
  | intrinsic name => exact h

include ho hk in
/-- The write keeps the state typed when the new object agrees with the storage type, if any, and
is well-formed. -/
theorem setObj_storeOK (hs : StoreOK W s) (hl : RealmOK W s) (hne : s.intrinsics.objectPrototype ≠ l)
    (hok : ∀ d', W.objs l = some d' → ObjOK W s o' d') (hwf : Logic.ObjWF s l o') :
    StoreOK W ({ s with objs := s.objs.set! l o' } : State) := by
  refine ⟨fun l₂ d₂ hd₂ => ?_, fun l₂ bs hb => ?_, hs.cells.setObj hwf,
    hs.imports_of_envs (WorldExtends.refl W) (fun _ => rfl) rfl⟩
  · by_cases hl₂ : l₂ = l
    · subst hl₂
      exact ⟨o', setObj_obj?_eq ho, setObj_objOK ho hk hl hne (hok d₂ hd₂)⟩
    · obtain ⟨o₂, ho₂, hok₂⟩ := hs.objs l₂ d₂ hd₂
      exact ⟨o₂, by rw [setObj_obj?_ne hl₂]; exact ho₂, setObj_objOK ho hk hl hne hok₂⟩
  · exact hs.envs l₂ bs hb

include ho hd hsd hk in
theorem setObj_preserves : Preserves W s ({ s with objs := s.objs.set! l o' } : State) where
  objs_size := by simp
  envs_size := Nat.le_refl _
  envs := fun _ e he => ⟨e, he, rfl, rfl, rfl, fun _ => rfl, fun _ b hb hi => ⟨b, hb, hi⟩⟩
  objs := fun l₂ o₂ ho₂ => by
    by_cases hl₂ : l₂ = l
    · subst hl₂; exact .inl ⟨d, hd, hsd⟩
    · exact .inr (by rw [setObj_obj?_ne hl₂]; exact ho₂)
  lengths := fun l₂ len w h => by
    obtain ⟨len', h', hle⟩ := setObj_kind ho hk h
    exact ⟨len', w, h', hle⟩
  intrinsics := rfl
  globalEnv := rfl
  indirect := fun l₂ _ e' h h' => by
    change s.env? l₂ = some e' at h'
    rw [h] at h'; cases h'; rfl
  modules := rfl

include ho hk in
theorem setObj_closuresFrom : ClosuresFrom s ({ s with objs := s.objs.set! l o' } : State) := by
  intro l₂ o₂ c ho₂ hc
  by_cases hl₂ : l₂ = l
  · subst hl₂
    rw [setObj_obj?_eq ho] at ho₂
    cases ho₂
    refine ⟨o, ho, ?_⟩
    rcases hk with hk | ⟨_, _, _, _, h₂, _⟩ | ⟨_, _, _, _, h₂⟩ | ⟨_, hnc, _, _⟩
    · rw [← hk, hc]
    · rw [hc] at h₂; cases h₂
    · rw [hc] at h₂; cases h₂
    · exact absurd hc (hnc c)
  · exact ⟨o₂, by rw [setObj_obj?_ne hl₂] at ho₂; exact ho₂, hc⟩

include ho hd hsd hk in
/-- A write to a storage object is a step that assigns no bindings. -/
theorem setObj_step (hs : StoreOK W s) (hl : RealmOK W s) (hok : ObjOK W s o' d)
    (hwf : Logic.ObjWF s l o') (env : EnvLoc) (sm : Summary) (inits : List String) :
    Step W s W ({ s with objs := s.objs.set! l o' } : State) env sm inits where
  ext := WorldExtends.refl W
  ok := setObj_storeOK ho hk hs hl (objectPrototype_ne hd hsd hl) (fun d' hd' => by
    rw [hd] at hd'; cases hd'; exact hok) hwf
  preserves := setObj_preserves ho hd hsd hk
  assigns := by
    intro _ _ _ _ e e' _ _ he he'
    rw [show ({ s with objs := s.objs.set! l o' } : State).env? _ = s.env? _ from rfl, he] at he'
    cases he'
    exact .inl rfl
  newObjs := fun _ _ h h' => by rw [h] at h'; cases h'
  newEnvs := fun _ _ h h' => by rw [h] at h'; cases h'
  closures := (setObj_closuresFrom ho hk).fragment

end write

/-- A write to an object allocated after `s` that the store typing does not type keeps a step
from `s`. -/
theorem Step.setObj_fresh {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} {l : Loc} {o o' : Obj} (hst : Step W s W' s' env sm inits)
    (hl : s.objs.size ≤ l) (ho : s'.obj? l = some o) (hw : W'.objs l = none)
    (hk : KindGrows o.kind o'.kind) (hlib : RealmOK W' s')
    (hne : s'.intrinsics.objectPrototype ≠ l) (hwf : Logic.ObjWF s' l o') :
    Step W s W' ({ s' with objs := s'.objs.set! l o' } : State) env sm inits where
  ext := hst.ext
  ok := setObj_storeOK ho hk hst.ok hlib hne (fun d hd => by rw [hw] at hd; cases hd) hwf
  preserves := by
    have P := hst.preserves
    refine ⟨by simpa using P.objs_size, P.envs_size, P.envs, fun l₂ o₂ ho₂ => ?_, fun l₂ len w h => ?_,
      P.intrinsics, P.globalEnv, fun l₂ e e' h h' => P.indirect l₂ e e' h h', P.modules⟩
    · have hne₂ : l₂ ≠ l := by have := obj?_lt ho₂; lomega
      rcases P.objs l₂ o₂ ho₂ with hd | ho₂'
      · exact .inl hd
      · exact .inr (by rw [setObj_obj?_ne hne₂]; exact ho₂')
    · obtain ⟨len', w', h', hle⟩ := P.lengths l₂ len w h
      obtain ⟨len'', h'', hle'⟩ := setObj_kind ho hk h'
      exact ⟨len'', w', h'', by omega⟩
  assigns := by
    intro l₂ bs x t e e' hw₂ hx he he'
    exact hst.assigns l₂ bs x t e e' hw₂ hx he he'
  newObjs := hst.newObjs
  newEnvs := hst.newEnvs
  closures := fun hf => (setObj_closuresFrom ho hk).fragment (hst.closures hf)

/-! ## Writes outside the library -/

section other

variable {W : StoreTy} {s : State} {l : Loc} {o o' : Obj}
  (ho : s.obj? l = some o) (hb : ∀ b, o.kind ≠ .builtin b) (hord : o.kind ≠ .ordinary)

include ho hb in
theorem MethodAtKey.setObj_other {proto : Loc} {key : PropertyKey} {b : String}
    (h : MethodAtKey W s proto key b) (hp : proto ≠ l) :
    MethodAtKey W ({ s with objs := s.objs.set! l o' } : State) proto key b := by
  obtain ⟨po, w, e, c, f, fo, hpo, hown, hu, hf, hk, hfs⟩ := h
  have hfl : f ≠ l := by
    rintro rfl
    rw [ho] at hf
    cases hf
    exact hb b hk
  exact ⟨po, w, e, c, f, fo, by rw [setObj_obj?_ne hp]; exact hpo, hown, hu,
    by rw [setObj_obj?_ne hfl]; exact hf, hk, hfs⟩

include ho hb hord in
/-- A write to an object other than the library's prototypes, built-in functions and ordinary
objects keeps the realm typed. -/
theorem RealmOK.setObj_other (h : RealmOK W s) (hlib : l ∉ libraryObjects s) :
    RealmOK W ({ s with objs := s.objs.set! l o' } : State) := by
  obtain ⟨hgt, hgs, hgb, hobj, harrp, hstrp, hstorage, hprotos, hres,
    hvalues, hnext, haip, hip, hsvalues, hsnext, hsip, hctor, hnat, hsym, herr⟩ := h
  have hne : ∀ p ∈ libraryObjects s, p ≠ l := fun p hp h => hlib (h ▸ hp)
  have hop := hne s.intrinsics.objectPrototype (by simp [libraryObjects])
  have hap := hne s.intrinsics.arrayPrototype (by simp [libraryObjects])
  have hsp := hne s.intrinsics.stringPrototype (by simp [libraryObjects])
  have haip' := hne s.intrinsics.arrayIteratorPrototype (by simp [libraryObjects])
  have hip' := hne s.intrinsics.iteratorPrototype (by simp [libraryObjects])
  have hsip' := hne s.intrinsics.stringIteratorPrototype (by simp [libraryObjects])
  refine ⟨hgt, hgs, fun x vt hx => ?_, ?_, ?_, ?_, hstorage, fun l' hl' => by simpa using hprotos l' hl', ?_,
    hvalues.setObj_other ho hb hap, hnext.setObj_other ho hb haip', ?_, ?_,
    hsvalues.setObj_other ho hb hsp, hsnext.setObj_other ho hb hsip', ?_, ?_, fun l' hl' o₂ ho₂ => ?_,
    fun l' hl' o₂ ho₂ => ?_, fun n hn => ?_⟩
  · obtain ⟨b', hb', hv⟩ := hgb x vt hx
    exact ⟨b', setObj_binding.mpr hb', hv⟩
  · obtain ⟨o₁, ho₁, hp₁, hn₁⟩ := hobj
    exact ⟨o₁, by rw [setObj_obj?_ne hop]; exact ho₁, hp₁, hn₁⟩
  · obtain ⟨o₁, ho₁, hp₁, hn₁⟩ := harrp
    exact ⟨o₁, by rw [setObj_obj?_ne hap]; exact ho₁, hp₁, hn₁⟩
  · obtain ⟨o₁, ho₁, hp₁, hn₁⟩ := hstrp
    exact ⟨o₁, by rw [setObj_obj?_ne hsp]; exact ho₁, hp₁, hn₁⟩
  · obtain ⟨o₁, ho₁, hn₁⟩ := hres
    exact ⟨o₁, by rw [setObj_obj?_ne hop]; exact ho₁, hn₁⟩
  · obtain ⟨o₁, ho₁, hp₁, hl₁⟩ := haip
    exact ⟨o₁, by rw [setObj_obj?_ne haip']; exact ho₁, hp₁, hl₁⟩
  · obtain ⟨o₁, ho₁, hp₁, hl₁⟩ := hip
    exact ⟨o₁, by rw [setObj_obj?_ne hip']; exact ho₁, hp₁, hl₁⟩
  · obtain ⟨o₁, ho₁, hp₁, hl₁⟩ := hsip
    exact ⟨o₁, by rw [setObj_obj?_ne hsip']; exact ho₁, hp₁, hl₁⟩
  · obtain ⟨ao, f, w, e, c, fo, g, ge, gc, go, hao, hf, hfo, hfk, hfs, hspc, hgo, hgk, hgs'⟩ := hctor
    have hfl : f ≠ l := by rintro rfl; rw [ho] at hfo; cases hfo; exact hb _ hfk
    have hgl : g ≠ l := by rintro rfl; rw [ho] at hgo; cases hgo; exact hb _ hgk
    exact ⟨ao, f, w, e, c, fo, g, ge, gc, go, by rw [setObj_obj?_ne hap]; exact hao, hf,
      by rw [setObj_obj?_ne hfl]; exact hfo, hfk, hfs, hspc, by rw [setObj_obj?_ne hgl]; exact hgo, hgk, hgs'⟩
  · have hl'l : l' ≠ l := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · exact hop
      · exact hap
    rw [setObj_obj?_ne hl'l] at ho₂
    exact hnat l' (by simpa using hl') o₂ ho₂
  · have hl'l : l' ≠ l := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · exact hop
      · exact hsp
    rw [setObj_obj?_ne hl'l] at ho₂
    exact hsym l' (by simpa using hl') o₂ ho₂
  · obtain ⟨o₁, ho₁, hk₁, hs₁⟩ := herr n hn
    have hl₁ : errorPrototypeOf s.intrinsics n ≠ l := by
      rintro he; rw [he, ho] at ho₁; cases ho₁; exact hord hk₁
    exact ⟨o₁, by rw [setObj_obj?_ne hl₁]; exact ho₁, hk₁, hs₁⟩

include ho hb hord in
theorem LibraryOK.setObj_other (h : LibraryOK W s) (hlib : l ∉ libraryObjects s) :
    LibraryOK W ({ s with objs := s.objs.set! l o' } : State) :=
  ⟨h.toRealmOK.setObj_other ho hb hord hlib, h.builtins,
    fun t ro m F hm => (h.arrayMethods t ro m F hm).imp fun _ ⟨hf, hc⟩ =>
      ⟨hf.setObj_other ho hb (fun h' => hlib (h' ▸ by simp [libraryObjects])), hc⟩,
    fun m F hm => (h.stringMethods m F hm).imp fun _ ⟨hf, hc⟩ =>
      ⟨hf.setObj_other ho hb (fun h' => hlib (h' ▸ by simp [libraryObjects])), hc⟩, h.intrinsicCalls,
    fun m hm => (h.callbackMethods m hm).setObj_other ho hb (fun h' => hlib (h' ▸ by simp [libraryObjects]))⟩

end other

end JS.Types
