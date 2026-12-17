import JS.Types.Metatheory.Facts

/-!
# Frames

How flow facts survive evaluation: environment structure is preserved (`Preserves`), so
resolution and `this` are stable; the facts that hold anywhere in code with a summary hold
after it, when it changes only the typed bindings its summary allows (`Assigns`).
-/

namespace JS.Types

theorem lookup_isSome_eq {vs vs' : List (String × Binding)}
    (h : ∀ x, (vs'.lookup x).map (·.mutable) = (vs.lookup x).map (·.mutable))
    (x : String) : (vs'.lookup x).isSome = (vs.lookup x).isSome := by
  have := congrArg Option.isSome (h x)
  simpa using this

theorem Resolves.exists_env {s : State} {env l : EnvLoc} {x : String} (h : Resolves s env x l) :
    ∃ e, s.env? env = some e := by
  cases h with
  | here he => exact ⟨_, he⟩
  | outer he => exact ⟨_, he⟩

theorem Resolves.exists_target {s : State} {env l : EnvLoc} {x : String} (h : Resolves s env x l) :
    ∃ e, s.env? l = some e := by
  induction h with
  | here he => exact ⟨_, he⟩
  | outer _ _ _ _ _ ih => exact ih

theorem ThisIs.exists_env {s : State} {env : EnvLoc} {v : Value} (h : ThisIs s env v) :
    ∃ e, s.env? env = some e := by
  cases h with
  | here he => exact ⟨_, he⟩
  | outer he => exact ⟨_, he⟩

theorem env?_lt {s : State} {l : EnvLoc} {e : EnvRec} (h : s.env? l = some e) : l < s.envs.size := by
  simp only [State.env?] at h
  exact (Array.getElem?_eq_some_iff.1 h).1

theorem env?_of_lt {s : State} {l : EnvLoc} (h : l < s.envs.size) : ∃ e, s.env? l = some e :=
  ⟨s.envs[l], by simp [State.env?, h]⟩

section preserves

variable {W : StoreTy} {s s' : State} (hp : Preserves W s s')
include hp

theorem Preserves.resolves {env l : EnvLoc} {x : String} (h : Resolves s env x l) :
    Resolves s' env x l := by
  induction h with
  | here he hx =>
    obtain ⟨e', he', _, _, _, hvars, _⟩ := hp.envs _ _ he
    exact .here he' (by rw [lookup_isSome_eq hvars]; exact hx)
  | outer he hx hu ho _ ih =>
    obtain ⟨e', he', hout, _, hunm, hvars, _⟩ := hp.envs _ _ he
    refine .outer he' ?_ (by rw [hunm]; exact hu) (by rw [hout]; exact ho) ih
    simp only [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none] at hx ⊢
    rw [lookup_isSome_eq hvars]; exact hx

/-- Resolution in a later state is resolution in the earlier one, for an environment that
existed then, in a state whose environment chains point backwards. -/
theorem Preserves.resolves_back (hs : StoreOK W s) {env l : EnvLoc} {x : String}
    (h : Resolves s' env x l) (he : ∃ e, s.env? env = some e) : Resolves s env x l := by
  induction h with
  | here he' hx =>
    obtain ⟨e, he⟩ := he
    obtain ⟨e'', he'', _, _, _, hvars, _⟩ := hp.envs _ _ he
    cases Option.some.inj (he'.symm.trans he'')
    exact .here he (by rw [← lookup_isSome_eq hvars]; exact hx)
  | outer he' hx hu ho _ ih =>
    obtain ⟨e, he⟩ := he
    obtain ⟨e'', he'', hout, _, hunm, hvars, _⟩ := hp.envs _ _ he
    cases Option.some.inj (he'.symm.trans he'')
    rw [hout] at ho
    have ho' := (hs.cells.envs _ e he).outer _ ho
    refine .outer he ?_ (by rw [← hunm]; exact hu) ho (ih (env?_of_lt (Nat.lt_trans ho' (env?_lt he))))
    simp only [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none] at hx ⊢
    rw [← lookup_isSome_eq hvars]; exact hx

theorem Preserves.binding {env l : EnvLoc} {x : String} {b : Binding} (h : BindingAt s env x l b) :
    ∃ b', BindingAt s' env x l b' ∧ b'.mutable = b.mutable ∧
      (b.value.isSome = true → b'.value.isSome = true) := by
  obtain ⟨hr, e, he, hb⟩ := h
  obtain ⟨e', he', _, _, _, hvars, hinit⟩ := hp.envs _ _ he
  have hm := hvars x
  rw [hb] at hm
  cases hb' : e'.vars.lookup x with
  | none => rw [hb'] at hm; cases hm
  | some b' =>
    rw [hb'] at hm
    refine ⟨b', ⟨hp.resolves hr, e', he', hb'⟩, Option.some.inj hm, fun hi => ?_⟩
    obtain ⟨b'', hb'', hi'⟩ := hinit x b hb hi
    cases Option.some.inj (hb'.symm.trans hb'')
    exact hi'

/-- An import's facts survive: the import binding stays immutable, the records' outer records
and the global record stay, and the imported binding stays initialized and typed. -/
theorem ImportOK.preserve {W' : StoreTy} {l t : EnvLoc} {e e' : EnvRec} {bs : List (String × Ty)}
    {x y : String} (h : ImportOK W s l e bs x t y) (hw : W ≼ W') (he : s.env? l = some e)
    (he' : s'.env? l = some e') : ImportOK W' s' l e' bs x t y := by
  obtain ⟨e₁, he₁, hout, hthis, _, hvars, _⟩ := hp.envs _ _ he
  rw [he'] at he₁
  cases he₁
  obtain ⟨g, hg, hgo⟩ := h.global
  obtain ⟨g', hg', hgo', _⟩ := hp.envs _ _ hg
  obtain ⟨ty, bs', et, hx, hwt, hy, hsh, het, heto, hb⟩ := h.target
  obtain ⟨et', het', hto', _, _, hvars', _⟩ := hp.envs _ _ het
  obtain ⟨hwt', hsh'⟩ := hw.2 t bs' hwt
  refine ⟨by rw [hvars]; exact h.immutable, by rw [hout, hp.globalEnv]; exact h.outer,
    by rw [hthis]; exact h.this, ⟨g', by rw [hp.globalEnv]; exact hg', by rw [hgo']; exact hgo⟩, h.lt,
    ⟨ty, bs', et', hx, hwt', hy, by rw [hsh']; exact hsh, het', by rw [hto', hp.globalEnv]; exact heto,
      by rw [lookup_isSome_eq hvars']; exact hb⟩⟩

/-- The import bindings of the records a store typing types, after a step that preserves them. -/
theorem StoreOK.imports_preserve {W' : StoreTy} (hs : StoreOK W s) (hw : W ≼ W') :
    ∀ l bs, W.envs l = some bs → ∃ e, s'.env? l = some e ∧
      ∀ x t y, e.indirect.lookup x = some (t, y) → ImportOK W' s' l e bs x t y := by
  intro l bs hb
  obtain ⟨e, he, hi⟩ := hs.imports l bs hb
  obtain ⟨e', he', _⟩ := hp.envs l e he
  refine ⟨e', he', fun x t y hx => (hi x t y (hp.indirect l e e' he he' ▸ hx)).preserve hp hw he he'⟩

theorem Preserves.this {env : EnvLoc} {v : Value} (h : ThisIs s env v) : ThisIs s' env v := by
  induction h with
  | here he ht hv =>
    obtain ⟨e', he', _, hthis, _⟩ := hp.envs _ _ he
    exact .here he' (by rw [hthis]; exact ht) hv
  | outer he ht ho _ ih =>
    obtain ⟨e', he', hout, hthis, _⟩ := hp.envs _ _ he
    exact .outer he' (by rw [hthis]; exact ht) (by rw [hout]; exact ho) ih

end preserves

/-! ## Import bindings -/

theorem Resolves.global_eq {s : State} {g : EnvRec} {y : String} {t : EnvLoc}
    (hg : s.env? s.globalEnv = some g) (hgo : g.outer = none) (h : Resolves s s.globalEnv y t) :
    t = s.globalEnv := by
  generalize hG : s.globalEnv = G at hg h
  cases h with
  | here => rfl
  | outer he _ _ ho _ => rw [hg] at he; cases he; rw [hgo] at ho; cases ho

/-- No environment resolves names to both the record of an import binding and the record it
imports from: the outer record of both is the global one, which has no outer record. -/
theorem Resolves.not_both {s : State} (hc : Logic.CellsWF s) {env l t : EnvLoc} {x y : String}
    {el et g : EnvRec} (hx : Resolves s env x l) (hy : Resolves s env y t) (hel : s.env? l = some el)
    (het : s.env? t = some et) (hlo : el.outer = some s.globalEnv) (hto : et.outer = some s.globalEnv)
    (hg : s.env? s.globalEnv = some g) (hgo : g.outer = none) (hne : t ≠ l) : False := by
  have hgl : s.globalEnv < l := (hc.envs _ _ hel).outer _ hlo
  have hgt : s.globalEnv < t := (hc.envs _ _ het).outer _ hto
  revert hy hne hgl hlo hel
  induction hx with
  | here he _ =>
    intro hy hel hlo hne hgl
    cases hy with
    | here => exact hne rfl
    | outer he' _ _ ho hr =>
      rw [hel] at he; cases he; rw [he'] at hel; cases hel
      rw [hlo] at ho; cases ho
      exact absurd (Resolves.global_eq hg hgo hr) (Nat.ne_of_gt hgt)
  | outer he _ _ ho hr ih =>
    intro hy hel hlo hne hgl
    cases hy with
    | here he' _ =>
      rw [het] at he'; cases he'; rw [he] at het; cases het
      rw [hto] at ho; cases ho
      exact absurd (Resolves.global_eq hg hgo hr) (Nat.ne_of_gt hgl)
    | outer he' _ _ ho' hr' =>
      rw [he] at he'; cases he'; rw [ho] at ho'; cases ho'
      exact ih hr' hel hlo hne hgl

/-- The value of a typed binding is unchanged by code that keeps the binding: an import binding's
imported binding is out of reach of the code's names and not shared. -/
theorem Assigns.bindingValue {W : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (ha : Assigns W s s' env sm inits) (hp : Preserves W s s') (hs : StoreOK W s)
    {x : String} {l : EnvLoc} {b : Binding} {bs : List (String × Ty)}
    (hb : BindingAt s env x l b) (hw : W.envs l = some bs) :
    _root_.JS.Types.bindingValue s' l x b = _root_.JS.Types.bindingValue s l x b := by
  obtain ⟨hr, e, he, _⟩ := hb
  obtain ⟨e', he', _⟩ := hp.envs l e he
  have hind := hp.indirect l e e' he he'
  obtain ⟨e₂, he₂, himp⟩ := hs.imports l bs hw
  rw [he] at he₂
  cases he₂
  unfold JS.Types.bindingValue
  rw [he, he']
  simp only [Option.bind_some, hind]
  cases hx : e.indirect.lookup x with
  | none => rfl
  | some p =>
    obtain ⟨t, y⟩ := p
    have hi := himp x t y hx
    obtain ⟨ty, bs', et, _, hwt, hyty, hsh, het, heto, hy⟩ := hi.target
    obtain ⟨g, hg, hgo⟩ := hi.global
    obtain ⟨et', het', -⟩ := hp.envs t et het
    have hyy : et'.vars.lookup y = et.vars.lookup y := by
      rcases ha t bs' y ty et et' hwt hyty het het' with h | ⟨_, hr'⟩ | ⟨_, h⟩ | ⟨_, rfl⟩
      · exact h
      · exact (Resolves.not_both hs.cells hr hr' he het hi.outer heto hg hgo (Nat.ne_of_lt hi.lt)).elim
      · exact absurd h hsh
      · exact (Resolves.not_both hs.cells hr (Resolves.here (x := y) het hy) he het hi.outer
          heto hg hgo (Nat.ne_of_lt hi.lt)).elim
    simp [het, het', hyy]

/-- A typed binding's value is unchanged in a state that keeps the existing records. -/
theorem ImportsOK.bindingValue_old {W : StoreTy} {s s' : State} (hi : ImportsOK W s)
    (hold : ∀ l, l < s.envs.size → s'.env? l = s.env? l) {l : EnvLoc} {x : String} {b : Binding}
    {bs : List (String × Ty)} (hw : W.envs l = some bs) :
    bindingValue s' l x b = bindingValue s l x b := by
  obtain ⟨e, he, himp⟩ := hi l bs hw
  refine bindingValue_congr (hold l (env?_lt he)) (fun e' t y he' hx => ?_)
  rw [he] at he'
  cases he'
  obtain ⟨_, _, et, _, _, _, _, het, _⟩ := (himp x t y hx).target
  exact hold t (env?_lt het)

theorem StoreOK.bindingValue_old {W : StoreTy} {s s' : State} (hs : StoreOK W s)
    (hold : ∀ l, l < s.envs.size → s'.env? l = s.env? l) {l : EnvLoc} {x : String} {b : Binding}
    {bs : List (String × Ty)} (hw : W.envs l = some bs) :
    bindingValue s' l x b = bindingValue s l x b :=
  hs.imports.bindingValue_old hold hw

/-! ## Weakened facts -/

theorem Flow.weaken_typeOf (Γ : Ctx) (Ψ : Flow) (sm : Summary) (inits : List String) (x : String) :
    ((Ψ.weaken Γ sm).forget inits).typeOf Γ x =
      if inits.contains x || sm.assigned.contains x || (sm.calls && !Γ.stable x) then
        (Γ.lookup x).map (·.ty)
      else Ψ.typeOf Γ x := by
  rw [Flow.forget_typeOf]
  by_cases hi : inits.contains x <;> simp only [hi, Bool.true_or, Bool.false_or, ↓reduceIte]
  have hc : ∀ Φ : Flow, (Φ.capture sm.inner).typeOf Γ x = Φ.typeOf Γ x := fun _ => rfl
  simp only [Flow.weaken, hc]
  cases hcalls : sm.calls
  · simp only [Bool.false_eq_true, ↓reduceIte, Flow.forget_typeOf, Bool.false_and, Bool.or_false]
  · simp only [↓reduceIte, Flow.afterCall_typeOf, Flow.forget_typeOf, Bool.true_and]
    by_cases ha : sm.assigned.contains x <;> by_cases hst : Γ.stable x <;> simp_all

theorem Flow.weaken_bounds {Γ : Ctx} {Ψ : Flow} {sm : Summary} {inits : List String} {i : Idx}
    {a : String} (h : (i, a) ∈ ((Ψ.weaken Γ sm).forget inits).bounds) :
    (i, a) ∈ Ψ.bounds ∧ (a ∉ sm.assigned ∧ a ∉ inits) ∧
      (∀ y, i = .var y → y ∉ sm.assigned ∧ y ∉ inits) ∧
      (sm.calls = true → Γ.stable a = true ∧ ∀ y, i = .var y → Γ.stable y = true) := by
  simp only [Flow.forget, Flow.weaken, Flow.capture] at h
  obtain ⟨h, hpi⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hpi
  have hai : a ∉ inits := by simpa using hpi.1
  have hii : ∀ y, i = .var y → y ∉ inits := fun y hy => by subst hy; simpa [Idx.mentions] using hpi.2 y
  cases hc : sm.calls <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · obtain ⟨h, hp⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hp
    refine ⟨h, ⟨by simpa using hp.1, hai⟩, fun y hy => ⟨?_, hii y hy⟩, fun h => by cases h⟩
    subst hy
    simpa [Idx.mentions] using hp.2 y
  · simp only [Flow.afterCall] at h
    obtain ⟨h, hst⟩ := List.mem_filter.mp h
    obtain ⟨h, hp⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hp
    simp only [Bool.and_eq_true] at hst
    refine ⟨h, ⟨by simpa using hp.1, hai⟩, fun y hy => ⟨?_, hii y hy⟩, fun _ => ⟨hst.1, fun y hy => ?_⟩⟩
    · subst hy
      simpa [Idx.mentions] using hp.2 y
    · subst hy
      simpa using hst.2

theorem Flow.weaken_types {Γ : Ctx} {Ψ : Flow} {sm : Summary} {inits : List String} {x : String}
    {t : Ty} (h : (x, t) ∈ ((Ψ.weaken Γ sm).forget inits).types) : (x, t) ∈ Ψ.types := by
  simp only [Flow.forget, Flow.weaken, Flow.capture] at h
  obtain ⟨h, _⟩ := List.mem_filter.mp h
  cases hc : sm.calls <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · exact (List.mem_filter.mp h).1
  · simp only [Flow.afterCall] at h
    exact (List.mem_filter.mp (List.mem_filter.mp h).1).1

/-- A typed binding of the context, unchanged or excused by `Assigns`. -/
theorem Assigns.binding {W : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (ha : Assigns W s s' env sm inits) (hp : Preserves W s s')
    {x : String} {l : EnvLoc} {b : Binding} {bs : List (String × Ty)} {t : Ty}
    (hb : BindingAt s env x l b) (hw : W.envs l = some bs) (hm : (x, t) ∈ bs)
    (hkeep : x ∉ sm.assigned) (hinit : x ∉ inits) (hshared : sm.calls = true → x ∉ W.shared l) :
    BindingAt s' env x l b := by
  obtain ⟨hr, e, he, hxb⟩ := hb
  obtain ⟨e', he', _⟩ := hp.envs _ _ he
  refine ⟨hp.resolves hr, e', he', ?_⟩
  rcases ha l bs x t e e' hw hm he he' with h | ⟨h, _⟩ | ⟨hc, h⟩ | ⟨h, _⟩
  · rw [h, hxb]
  · exact absurd h hkeep
  · exact absurd h (hshared hc)
  · exact absurd h hinit

/-- The facts that hold anywhere in code with summary `sm` hold after it, when it changes only
the typed bindings `Assigns` allows, and the later store typing types no older records. -/
theorem FlowOK.frame {W W' : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ} {Ψ : Flow}
    {sm : Summary} {inits : List String} (h : FlowOK W s env Γ σ Ψ) (hs : StoreOK W s)
    (hw : W ≼ W') (hs' : StoreOK W' s') (hp : Preserves W s s')
    (ha : Assigns W s s' env sm inits)
    (hnew : ∀ l bs, W'.envs l = some bs → W.envs l = none → s.envs.size ≤ l) :
    FlowOK W' s' env Γ σ ((Ψ.weaken Γ sm).forget inits) := by
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hwl hm => ?_, fun x t hx => h.types x t (Flow.weaken_types hx),
    fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
    obtain ⟨b', hb', hmut', _⟩ := hp.binding hb
    obtain ⟨hwl', hsh'⟩ := hw.2 l bs hwl
    refine ⟨l, b', bs, hb', hwl', hm, fun hm => hmut' ▸ hmut hm, fun v hv t ht => ?_,
      fun hs => hsh' ▸ hst hs, fun hm hc => hsh' ▸ hsh hm hc⟩
    rw [Flow.weaken_typeOf] at ht
    split at ht
    · simp only [hx, Option.map_some, Option.some.injEq] at ht
      subst t
      exact hs'.binding hb' hwl' hm hv
    · rename_i hkeep
      simp only [Bool.or_eq_true, List.contains_iff_mem, Bool.and_eq_true, Bool.not_eq_true',
        not_or, not_and, Bool.not_eq_false] at hkeep
      obtain ⟨⟨hi, hasg⟩, hcl⟩ := hkeep
      have hb'' := ha.binding hp hb hwl hm hasg hi (fun hc => hst (by simpa using hcl hc))
      obtain ⟨-, rfl⟩ := hb'.unique hb''
      rw [ha.bindingValue hp hs hb hwl] at hv
      exact ValueHasType.mono hw _ (hval v hv t ht)
  · have hr0 := hp.resolves_back hs hr (h.this.elim fun _ hv => hv.1.exists_env)
    cases hwl0 : W.envs l with
    | some bs0 =>
      have := (hw.2 l bs0 hwl0).1
      rw [hwl] at this
      exact h.scope y l bs0 t hr0 hwl0 (Option.some.inj this ▸ hm)
    | none =>
      have hge := hnew l bs hwl hwl0
      obtain ⟨e, he⟩ := hr0.exists_target
      exact absurd (env?_lt he) (Nat.not_lt.mpr hge)
  · obtain ⟨hin, ⟨hasg, hainit⟩, hiasg, hcalls⟩ := Flow.weaken_bounds hi
    obtain ⟨hga, hgi, la, ba, loc, len, w, n, hba, hbv, ho, hidx, hn⟩ := h.bounds i a hin
    refine ⟨hga, hgi, ?_⟩
    have keep {y : String} {l : EnvLoc} {b : Binding} (hy : (Γ.lookup y).isSome = true)
        (hyasg : y ∉ sm.assigned) (hyinit : y ∉ inits) (hyst : sm.calls = true → Γ.stable y = true)
        (hyb : BindingAt s env y l b) :
        BindingAt s' env y l b ∧ JS.Types.bindingValue s' l y b = JS.Types.bindingValue s l y b := by
      obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hy
      obtain ⟨l', b', bs, hb', hwl, hm, _, _, hst, _⟩ := h.vars y vt hvt
      obtain ⟨rfl, rfl⟩ := hyb.unique hb'
      exact ⟨ha.binding hp hyb hwl hm hyasg hyinit (fun hc => hst (hyst hc)), ha.bindingValue hp hs hyb hwl⟩
    obtain ⟨len', w', ho', hle⟩ := hp.lengths loc len w ho
    have hka := keep hga hasg hainit (fun hc => (hcalls hc).1) hba
    refine ⟨la, ba, loc, len', w', n, hka.1, hka.2 ▸ hbv, ho', ?_, Nat.lt_of_lt_of_le hn hle⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      have hki := keep (hgi y rfl) (hiasg y rfl).1 (hiasg y rfl).2 (fun hc => (hcalls hc).2 y rfl) hbi
      exact ⟨li, bi, ni, hki.1, hki.2 ▸ hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    exact ⟨v, hp.this hv, ValueHasType.mono hw _ hty⟩

end JS.Types
