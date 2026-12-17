import JS.Types.Safety.MathLib

/-!
# Binding writes

Writing a typed binding with a value of its declared type keeps the store typed, and the flow
facts after an assignment are those before it with the variable's fact replaced.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw writeBinding updateVars)

theorem lookup_updateVars (vars : List (String × Binding)) (x y : String) (b : Binding) :
    (updateVars vars x b).lookup y =
      if y = x then (vars.lookup x).map fun _ => b else vars.lookup y := by
  induction vars with
  | nil => by_cases h : y = x <;> simp [updateVars, h]
  | cons p vars ih =>
    rcases p with ⟨z, c⟩
    simp only [updateVars, List.map_cons] at ih ⊢
    by_cases hzx : z = x
    · subst hzx
      by_cases hy : y = z
      · subst hy; simp
      · simp [List.lookup_cons, hy, show (y == z) = false by simp [hy], ih]
    · simp only [hzx, ↓reduceIte, List.lookup_cons]
      by_cases hy : y = z
      · subst hy
        simp [hzx]
      · simp only [show (y == z) = false by simp [hy], show (x == z) = false by simp [Ne.symm hzx]]
        exact ih

theorem mem_updateVars {vars : List (String × Binding)} {x : String} {b : Binding}
    {p : String × Binding} (h : p ∈ updateVars vars x b) : p.2 = b ∨ p ∈ vars := by
  simp only [updateVars, List.mem_map] at h
  obtain ⟨⟨z, c⟩, hz, he⟩ := h
  split at he
  · cases he; exact .inl rfl
  · cases he; exact .inr hz

section write

variable {W : StoreTy} {s : State} {l : EnvLoc} {e : EnvRec} {x : String} {b b' : Binding}

theorem writeBinding_env?' (he : s.env? l = some e) (l' : EnvLoc) :
    (writeBinding s l e x b').env? l' =
      if l = l' then some { e with vars := updateVars e.vars x b' } else s.env? l' := by
  rw [Logic.writeBinding_env?]
  split
  · rw [ite_eq_left_iff.mpr (fun h => absurd (Logic.lt_of_env? he) h)]
  · rfl

theorem Preserves.write (he : s.env? l = some e) (hb : e.vars.lookup x = some b)
    (hm : b'.mutable = b.mutable) (hi : b'.value.isSome = true) :
    Preserves W s (writeBinding s l e x b') where
  objs_size := by simp
  envs_size := by simp
  envs := by
    intro l' e' he'
    rw [writeBinding_env?' he]
    split
    · rename_i hl
      subst hl
      cases Option.some.inj (he.symm.trans he')
      refine ⟨_, rfl, rfl, rfl, rfl, fun y => ?_, fun y c hc hci => ?_⟩
      · rw [lookup_updateVars]
        split
        · rename_i hy; subst hy; rw [hb]; simp [hm]
        · rfl
      · rw [lookup_updateVars]
        split
        · rename_i hy; subst hy; rw [hb]; exact ⟨b', rfl, hi⟩
        · exact ⟨c, hc, hci⟩
    · exact ⟨e', he', rfl, rfl, rfl, fun _ => rfl, fun _ c hc hci => ⟨c, hc, hci⟩⟩
  objs := fun _ _ ho => .inr (by simpa using ho)
  lengths := fun _ len w h => ⟨len, w, by simpa using h, Nat.le_refl _⟩
  intrinsics := rfl
  globalEnv := rfl
  indirect := by
    intro l' e' e'' he' he''
    rw [writeBinding_env?' he] at he''
    split at he''
    · rename_i hl
      subst hl
      cases Option.some.inj (he.symm.trans he')
      cases he''
      rfl
    · rw [he'] at he''; cases he''; rfl
  modules := rfl

/-- The binding a name resolves to after a write: the written one, or the one before. -/
theorem write_binding (he : s.env? l = some e) (hb : e.vars.lookup x = some b) {env l' : EnvLoc}
    {y : String} {c : Binding} (h : BindingAt (writeBinding s l e x b') env y l' c) :
    (l' = l ∧ y = x ∧ c = b') ∨ (¬ (l' = l ∧ y = x) ∧ ∃ e'', s.env? l' = some e'' ∧ e''.vars.lookup y = some c) := by
  obtain ⟨_, e', he', hc⟩ := h
  rw [writeBinding_env?' he] at he'
  split at he'
  · rename_i hl
    subst hl
    cases Option.some.inj he'
    rw [lookup_updateVars] at hc
    split at hc
    · rename_i hy
      subst hy
      rw [hb] at hc
      exact .inl ⟨rfl, rfl, (Option.some.inj hc).symm⟩
    · rename_i hy
      exact .inr ⟨fun h => hy h.2, e, he, hc⟩
  · rename_i hl
    exact .inr ⟨fun h => hl h.1.symm, e', he', hc⟩

theorem ObjOK.write_data {o : Obj} {d : ObjTy} (hd : ∀ F, d ≠ .function F) (h : ObjOK W s o d) :
    ObjOK W (writeBinding s l e x b') o d := by
  have hg : ∀ {name p}, PrototypeLacks s name p → PrototypeLacks (writeBinding s l e x b') name p := by
    intro name p h
    induction h with
    | root => exact .root
    | step ho hown hu _ ih => exact .step (by simpa using ho) hown hu ih
  cases d with
  | record fs =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun n m t hm => ?_⟩
    have := h.2.2.2 n m t hm
    revert this
    split
    · exact id
    · exact id
    · exact fun h => ⟨h.1, h.2.1, hg h.2.2⟩
  | array => exact h
  | tuple => exact h
  | function F => exact absurd rfl (hd F)
  | builtin => exact h
  | intrinsic => exact h

theorem nodup_mem_eq {bs : List (String × Ty)} (hnd : (bs.map (·.1)).Nodup) {x : String} {t t' : Ty}
    (h : (x, t) ∈ bs) (h' : (x, t') ∈ bs) : t = t' := by
  induction bs with
  | nil => simp at h
  | cons p bs ih =>
    rcases p with ⟨y, u⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at h h'
    rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨hy, rfl⟩ | h'
    · rfl
    · exact absurd ⟨_, h', rfl⟩ hnd.1
    · subst hy; exact absurd ⟨_, h, rfl⟩ hnd.1
    · exact ih hnd.2 h h'

/-- After a write of a value of its declared type, a typed binding's value still has its
declared type; an import binding may import the written binding. -/
theorem StoreOK.binding_write {bs bs' : List (String × Ty)} {t t' : Ty} {v v' : Value} {env l' : EnvLoc}
    {y : String} {c : Binding} (hs : StoreOK W s) (he : s.env? l = some e) (hb : e.vars.lookup x = some b)
    (hw : W.envs l = some bs) (hm : (x, t) ∈ bs) (hv : ValueHasType W v t) (hc : BindingAt s env y l' c)
    (hw' : W.envs l' = some bs') (hm' : (y, t') ∈ bs')
    (hv' : bindingValue (writeBinding s l e x { b with value := some v }) l' y c = some v') :
    ValueHasType W v' t' := by
  cases hcv : c.value with
  | some w =>
    rw [bindingValue_of_value hcv] at hv'
    cases hv'
    exact hs.binding hc hw' hm' (bindingValue_of_value hcv)
  | none =>
    obtain ⟨e₁, t₁, z, et, b₁, he₁, hx₁, het, hz, hv₁⟩ := bindingValue_import hcv hv'
    obtain ⟨_, e₀, he₀, _⟩ := hc
    have hi₀ : e₀.indirect.lookup y = some (t₁, z) := by
      rw [writeBinding_env?' he] at he₁
      split at he₁
      · rename_i hl; subst hl; cases Option.some.inj (he.symm.trans he₀); cases he₁; exact hx₁
      · rw [he₀] at he₁; cases he₁; exact hx₁
    obtain ⟨e₂, he₂, himp⟩ := hs.imports l' bs' hw'
    rw [he₀] at he₂
    cases he₂
    obtain ⟨ty, bs₁, et₀, hyty, hwt, hzty, _, het₀, _, hz₀'⟩ := (himp y t₁ z hi₀).target
    obtain ⟨b₀, hz₀⟩ := Option.isSome_iff_exists.mp hz₀'
    have htt : ty = t' := nodup_keys_eq (hs.envs l' bs' hw').1 hyty hm'
    subst htt
    rw [writeBinding_env?' he] at het
    split at het
    · rename_i hl
      subst hl
      cases Option.some.inj (he.symm.trans het₀)
      cases het
      rw [lookup_updateVars] at hz
      split at hz
      · rename_i hzx
        subst hzx
        rw [hb] at hz
        cases hz
        cases hv₁
        rw [hw] at hwt
        cases hwt
        exact nodup_keys_eq (hs.envs l bs hw).1 hm hzty ▸ hv
      · rw [hz₀] at hz
        cases hz
        exact hs.binding (env := l) ⟨.here he (by simp [hz₀]), e, he, hz₀⟩ hwt hzty
          (bindingValue_of_value hv₁)
    · rw [het₀] at het
      cases het
      rw [hz₀] at hz
      cases hz
      exact hs.binding (env := t₁) ⟨.here het₀ (by simp [hz₀]), _, het₀, hz₀⟩ hwt hzty
        (bindingValue_of_value hv₁)

/-- A write of a value of the binding's declared type keeps flow facts that have no current
types or bounds, such as those a closure's environment matches. -/
theorem FlowOK.write_declared {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
    {bs : List (String × Ty)} {t : Ty} {v : Value} (hs : StoreOK W s) (he : s.env? l = some e)
    (hb : e.vars.lookup x = some b) (hw : W.envs l = some bs) (hm : (x, t) ∈ bs)
    (hv : ValueHasType W v t) (h : FlowOK W s env Γ σ Φ) (hty : Φ.types = [])
    (hbd : Φ.bounds = []) :
    FlowOK W (writeBinding s l e x { b with value := some v }) env Γ σ Φ := by
  have hp : Preserves W s (writeBinding s l e x { b with value := some v }) :=
    Preserves.write he hb rfl rfl
  refine ⟨fun y vt hy => ?_, fun y l' bs' t' hr => h.scope y l' bs' t'
      (hp.resolves_back hs hr (h.this.elim fun _ hv => hv.1.exists_env)),
    fun y t' hy => (by rw [hty] at hy; cases hy), fun i a hi => (by rw [hbd] at hi; cases hi), ?_⟩
  · obtain ⟨l', c, bs', hc, hw', hm', hmut, hval, hst, hsh⟩ := h.vars y vt hy
    obtain ⟨c', hc', hmut', _⟩ := hp.binding hc
    refine ⟨l', c', bs', hc', hw', hm', fun hm => hmut' ▸ hmut hm, fun v' hv' t' ht' => ?_, hst, hsh⟩
    have ht'' : t' = vt.ty := by
      simp only [Flow.typeOf, hty, List.lookup_nil, hy, Option.map_some, Option.some.injEq] at ht'
      exact ht'.symm
    subst ht''
    rcases write_binding he hb hc' with ⟨rfl, rfl, rfl⟩ | ⟨_, e'', he'', hc''⟩
    · rw [bindingValue_of_value rfl] at hv'
      cases hv'
      rw [hw] at hw'
      cases hw'
      obtain ⟨hnd, _⟩ := hs.envs _ _ hw
      exact (nodup_mem_eq hnd hm hm') ▸ hv
    · obtain ⟨hr0, e0, he0, hc0⟩ := hc
      have he0' := he0
      cases Option.some.inj (he0.symm.trans he'')
      cases Option.some.inj (hc0.symm.trans hc'')
      exact hs.binding_write he hb hw hm hv ⟨hr0, _, he0', hc0⟩ hw' hm' hv'
  · obtain ⟨u, hu, hty'⟩ := h.this
    exact ⟨u, hp.this hu, hty'⟩

theorem ClosureHasType.write_declared {c : Closure} {F : Ty} {bs : List (String × Ty)} {t : Ty}
    {v : Value} (hs : StoreOK W s) (he : s.env? l = some e) (hb : e.vars.lookup x = some b)
    (hw : W.envs l = some bs) (hm : (x, t) ∈ bs) (hv : ValueHasType W v t)
    (h : ClosureHasType W s c F) : ClosureHasType W (writeBinding s l e x { b with value := some v }) c F := by
  have hp : Preserves W s (writeBinding s l e x { b with value := some v }) :=
    Preserves.write he hb rfl rfl
  obtain ⟨f, Γc, F₀, σ, hc, hk, hf, hwf, hwF, hF, hσ, hcl, henv, hsh⟩ := h
  have henv' : FlowOK W s c.env Γc σ (entryFlow []) := henv
  refine ⟨f, Γc, F₀, σ, hc, hk, hf, hwf, hwF, hF, hσ, hcl,
    henv'.write_declared hs he hb hw hm hv rfl rfl, fun y hy l' bs' t' hr => hsh y hy l' bs' t'
      (hp.resolves_back hs hr (henv'.this.elim fun _ hv => hv.1.exists_env))⟩

/-- Writing a typed binding with a value of its declared type keeps the store typed. -/
theorem StoreOK.write {bs : List (String × Ty)} {t : Ty} {v : Value} (hs : StoreOK W s)
    (he : s.env? l = some e) (hb : e.vars.lookup x = some b) (hw : W.envs l = some bs)
    (hm : (x, t) ∈ bs) (hv : ValueHasType W v t) (hvv : v.Valid s) :
    StoreOK W (writeBinding s l e x { b with value := some v }) := by
  refine ⟨fun l' d hd => ?_, fun l' bs' hw' => ?_, ?_, fun l' bs' hw' => ?_⟩
  · obtain ⟨o, ho, hok⟩ := hs.objs l' d hd
    refine ⟨o, by simpa using ho, ?_⟩
    cases d with
    | function F =>
      refine ⟨hok.1, ?_⟩
      have := hok.2
      revert this
      split
      · exact ClosureHasType.write_declared hs he hb hw hm hv
      · exact id
    | _ => exact hok.write_data (fun _ h => by cases h)
  · obtain ⟨hnd, e', he', hvars⟩ := hs.envs l' bs' hw'
    refine ⟨hnd, ?_⟩
    rw [writeBinding_env?' he]
    split
    · rename_i hl
      subst hl
      cases Option.some.inj (he.symm.trans he')
      rw [hw] at hw'
      cases hw'
      refine ⟨_, rfl, fun y t' hy => ?_⟩
      rw [lookup_updateVars]
      split
      · rename_i hyx
        subst hyx
        rw [hb]
        refine ⟨_, rfl, fun v' hv' => ?_⟩
        cases hv'
        exact nodup_mem_eq hnd hm hy ▸ hv
      · exact hvars y t' hy
    · exact ⟨e', he', hvars⟩
  · apply hs.cells.setEnv
    have hwf := hs.cells.envs l e he
    refine ⟨hwf.outer, fun p hp v' hv' => ?_, hwf.this⟩
    rcases mem_updateVars hp with hp' | hp'
    · rw [hp'] at hv'; cases hv'; exact hvv
    · exact hwf.vars p hp' v' hv'
  · exact hs.imports_preserve (Preserves.write (b' := { b with value := some v }) he hb rfl rfl)
      (WorldExtends.refl W) l' bs' hw'

end write

end JS.Types
