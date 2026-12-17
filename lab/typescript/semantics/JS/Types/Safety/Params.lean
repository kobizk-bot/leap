import JS.Types.Safety.Scope

/-!
# Binding patterns of parameters

A call binds its parameters in its function record, where they are declared and in their
temporal dead zone, as a typed step within the record. Without parameter expressions the body's
declarations then join that record: its typing grows, which typed steps cannot do, but binding
such parameters creates no closures and no records, so the state without the record is a typed
state, and the record with all its bindings enters in one step from there.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

mutual

/-- Value typing depends on the typing of objects only. -/
theorem ValueHasType.mono_objs {W W' : StoreTy} (hw : ∀ l d, W.objs l = some d → W'.objs l = some d)
    {v : Value} : (t : Ty) → ValueHasType W v t → ValueHasType W' v t
  | .never, h | .var _, h => by simp [ValueHasType] at h
  | .unknown, _ => by simp [ValueHasType]
  | .undefined, h | .null, h | .boolean, h | .number, h | .nat, h | .string, h => by
    simpa [ValueHasType] using h
  | .lit (.bool _), h | .lit (.num _), h | .lit (.str _), h => by simpa [ValueHasType] using h
  | .union ms, h => by
    simp only [ValueHasType] at h ⊢
    exact AnyHasType.mono_objs hw ms h
  | .array .., h | .tuple .., h | .object _, h | .fn .., h | .intrinsic .., h => by
    simp only [ValueHasType] at h ⊢
    obtain ⟨l, d, hv, hd, hs⟩ := h
    exact ⟨l, d, hv, hw l d hd, hs⟩

theorem AnyHasType.mono_objs {W W' : StoreTy} (hw : ∀ l d, W.objs l = some d → W'.objs l = some d)
    {v : Value} : (ts : List Ty) → AnyHasType W v ts → AnyHasType W' v ts
  | [], h => by simp [AnyHasType] at h
  | t :: ts, h => by
    simp only [AnyHasType] at h ⊢
    rcases h with h | h
    · exact Or.inl (ValueHasType.mono_objs hw t h)
    · exact Or.inr (AnyHasType.mono_objs hw ts h)

end

/-! ## Steps within a later record -/

/-- A step within a record allocated after `s`, whose outer record is `env`, is a step of `env`
from `s`. -/
theorem Step.within {W W₁ W₃ : StoreTy} {s s₁ s₃ : State} {env n : EnvLoc} {r : EnvRec}
    {sm₀ sm : Summary} {inits : List String} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (hpre : Step W s W₁ s₁ env sm₀ []) (hle : s.envs.size ≤ n) (hn₁ : s₁.env? n = some r)
    (hr : r.outer = some env) (hst : Step W₁ s₁ W₃ s₃ n sm inits) :
    Step W s W₃ s₃ env (sm₀ ++ sm) [] where
  ext := hpre.ext.trans hst.ext
  ok := hst.ok
  preserves := hpre.preserves.trans hpre.ext (fun l d h h' => (hpre.newObjs l d h h').1) hst.preserves
  assigns := by
    intro l bs x t e e₃ hwl hm he he₃
    have hlt := Logic.lt_of_env? he
    obtain ⟨e₁, he₁, _⟩ := hpre.preserves.envs l e he
    have hwl₁ := (hpre.ext.2 l bs hwl).1
    have hln : l ≠ n := fun h => by subst h; exact absurd hle (Nat.not_le.mpr hlt)
    have hres : ∀ {y}, Resolves s₁ n y l → Resolves s env y l := by
      intro y hres
      cases hres with
      | here _ _ => exact absurd rfl hln
      | outer he' _ _ ho hres' =>
        rw [hn₁] at he'; cases he'
        rw [hr] at ho; cases ho
        exact hpre.preserves.resolves_back hs hres' henv
    have step₂ : e₃.vars.lookup x = e₁.vars.lookup x ∨ (x ∈ sm.assigned ∧ Resolves s env x l) ∨
        (sm.calls = true ∧ x ∈ W.shared l) := by
      rcases hst.assigns l bs x t e₁ e₃ hwl₁ hm he₁ he₃ with h | ⟨ha, hr'⟩ | ⟨hc, hsh⟩ | ⟨_, hl⟩
      · exact .inl h
      · exact .inr (.inl ⟨ha, hres hr'⟩)
      · exact .inr (.inr ⟨hc, by rw [← (hpre.ext.2 l bs hwl).2]; exact hsh⟩)
      · exact absurd hl hln
    rcases hpre.assigns l bs x t e e₁ hwl hm he he₁ with h₁ | ⟨ha, hr₁⟩ | ⟨hc, hsh⟩ | ⟨hi, _⟩
    · rcases step₂ with h | ⟨ha, hr'⟩ | ⟨hc, hsh⟩
      · exact .inl (h.trans h₁)
      · exact .inr (.inl ⟨by simp [ha], hr'⟩)
      · exact .inr (.inr (.inl ⟨by simp [hc], hsh⟩))
    · exact .inr (.inl ⟨by simp [ha], hr₁⟩)
    · exact .inr (.inr (.inl ⟨by simp [hc], hsh⟩))
    · cases hi
  newObjs := by
    intro l d h h'
    cases h₁ : W₁.objs l with
    | none =>
      obtain ⟨hge, hk⟩ := hst.newObjs l d h h₁
      exact ⟨Nat.le_trans hpre.preserves.objs_size hge, hk⟩
    | some d₁ =>
      have hd := hst.ext.1 l d₁ h₁
      rw [h] at hd
      exact Option.some.inj hd ▸ hpre.newObjs l d₁ h₁ h'
  newEnvs := by
    intro l bs h h'
    cases h₁ : W₁.envs l with
    | none => exact Nat.le_trans hpre.preserves.envs_size (hst.newEnvs l bs h h₁)
    | some bs₁ => exact hpre.newEnvs l bs₁ h₁ h'
  closures := hst.closures ∘ hpre.closures

/-- An outcome within a record allocated after `s`, seen from its outer record; its results keep
the steps within the record. -/
theorem Out.within {α : Type} {W W₁ W₂ : StoreTy} {s s₁ s₂ : State} {env n : EnvLoc} {r : EnvRec}
    {sm₀ sm₁ sm₂ : Summary} {inits : List String} {R : StoreTy → α → State → Prop}
    {o : Except Abort α × State} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (hpre : Step W s W₁ s₁ env sm₀ []) (hle : s.envs.size ≤ n) (hn₁ : s₁.env? n = some r)
    (hr : r.outer = some env) (hin : Step W₁ s₁ W₂ s₂ n sm₁ inits) (h : Out W₂ s₂ n sm₂ inits R o) :
    Out W s env (sm₀ ++ (sm₁ ++ sm₂)) []
      (fun W' a s' => Step W₁ s₁ W' s' n (sm₁ ++ sm₂) inits ∧ Step W₂ s₂ W' s' n sm₂ inits ∧ R W' a s') o := by
  have hfull : ∀ W' s', Step W₂ s₂ W' s' n sm₂ inits → Step W₁ s₁ W' s' n (sm₁ ++ sm₂) inits :=
    fun W' s' hst => Step.trans hpre.ok ⟨r, hn₁⟩ hin hst
  rcases o with ⟨res, s'⟩
  rcases res with e | a
  · cases e with
    | throw v =>
      obtain ⟨W', hst, hv⟩ := h
      exact ⟨W', Step.within hs henv hpre hle hn₁ hr (hfull W' s' hst), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hRa⟩ := h
    exact ⟨W', Step.within hs henv hpre hle hn₁ hr (hfull W' s' hst), hfull W' s' hst, hst, hRa⟩

/-- Outcomes from an earlier state compose along `bind` after a step from it. -/
theorem Out.bindVia {α β : Type} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {sm₀ sm₁ sm : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop} {c : M α} {d : α → M β}
    (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e) (hpre : Step W s W₁ s₁ env sm₀ [])
    (h₁ : Out W₁ s₁ env sm₁ [] R₁ (run c s₁))
    (h₂ : ∀ W₂ a s₂, Step W₁ s₁ W₂ s₂ env sm₁ [] → R₁ W₂ a s₂ → Out W s env sm [] R (run (d a) s₂))
    (ha : ∀ x ∈ (sm₀ ++ sm₁).assigned, x ∈ sm.assigned) (hc : (sm₀ ++ sm₁).calls = true → sm.calls = true) :
    Out W s env sm [] R (run (c >>= d) s₁) := by
  rw [run_bind]
  generalize run c s₁ = o at h₁ ⊢
  rcases o with ⟨res, s₂⟩
  rcases res with e | a
  · cases e with
    | throw v =>
      obtain ⟨W', hst, hv⟩ := h₁
      exact ⟨W', (Step.trans hs henv hpre hst).mono ha hc (fun _ h => h), hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h₁
  · obtain ⟨W', hst, hR⟩ := h₁; exact h₂ W' a s₂ hst hR

/-! ## Dropping the newest record -/

/-- The store typing without the record `n`. -/
def StoreTy.dropEnv (W : StoreTy) (n : EnvLoc) : StoreTy :=
  { W with envs := fun l => if l = n then none else W.envs l, shared := fun l => if l = n then [] else W.shared l }

/-- The state without its newest record. -/
def _root_.JS.State.popEnv (s : State) : State := { s with envs := s.envs.pop }

section pop

variable {s : State} {n : EnvLoc} (hn : s.envs.size = n + 1) (hc : Logic.CellsWF s)

include hn in
theorem popEnv_env? {l : EnvLoc} (hl : l < n) : s.popEnv.env? l = s.env? l := by
  simp [State.popEnv, State.env?, hn, hl]

include hn in
theorem popEnv_env?_some {l : EnvLoc} {r : EnvRec} (h : s.popEnv.env? l = some r) : l < n ∧ s.env? l = some r := by
  simp only [State.popEnv, State.env?, Array.getElem?_pop, hn, Nat.add_sub_cancel] at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

@[simp] theorem popEnv_obj? {l : Loc} : s.popEnv.obj? l = s.obj? l := rfl

@[simp] theorem popEnv_envs_size : s.popEnv.envs.size = s.envs.size - 1 := by simp [State.popEnv]

theorem dropEnv_envs {W : StoreTy} {l : EnvLoc} (hl : l ≠ n) : (W.dropEnv n).envs l = W.envs l ∧
    (W.dropEnv n).shared l = W.shared l := by
  simp [StoreTy.dropEnv, hl]

include hn hc in
theorem Resolves.pop {e l : EnvLoc} {x : String} (h : Resolves s e x l) :
    e < n → Resolves s.popEnv e x l ∧ l ≤ e := by
  induction h with
  | here hr hx => exact fun he => ⟨.here (by rw [popEnv_env? hn he]; exact hr) hx, Nat.le_refl _⟩
  | @outer e₀ r₀ x₀ o₀ l₀ hr hx hu ho _ ih =>
    intro he
    have hlt : o₀ < e₀ := (hc.envs _ _ hr).outer _ ho
    obtain ⟨h₁, h₂⟩ := ih (Nat.lt_trans hlt he)
    exact ⟨.outer (by rw [popEnv_env? hn he]; exact hr) hx hu ho h₁, Nat.le_trans h₂ (Nat.le_of_lt hlt)⟩

include hn in
theorem Resolves.unpop {e l : EnvLoc} {x : String} (h : Resolves s.popEnv e x l) : Resolves s e x l := by
  induction h with
  | here hr hx => exact .here (popEnv_env?_some hn hr).2 hx
  | outer hr hx hu ho _ ih => exact .outer (popEnv_env?_some hn hr).2 hx hu ho ih

include hn hc in
theorem BindingAt.pop {e l : EnvLoc} {x : String} {b : Binding} (h : BindingAt s e x l b) (he : e < n) :
    BindingAt s.popEnv e x l b ∧ l ≤ e := by
  obtain ⟨hr, r, hl, hb⟩ := h
  obtain ⟨hr', hle⟩ := hr.pop hn hc he
  exact ⟨⟨hr', r, by rw [popEnv_env? (l := l) hn (Nat.lt_of_le_of_lt hle he)]; exact hl, hb⟩, hle⟩

include hn hc in
theorem ThisIs.pop {e : EnvLoc} {v : Value} (h : ThisIs s e v) (he : e < n) : ThisIs s.popEnv e v := by
  induction h with
  | here hr ht hv => exact .here (by rw [popEnv_env? hn he]; exact hr) ht hv
  | outer hr ht ho _ ih =>
    have hlt := (hc.envs _ _ hr).outer _ ho
    exact .outer (by rw [popEnv_env? hn he]; exact hr) ht ho (ih (Nat.lt_trans hlt he))

include hn in
/-- A typed binding of a record older than the newest one reads the same without the newest: the
records an import binding imports from are older. -/
theorem bindingValue_pop {W : StoreTy} (himp : ImportsOK W s) {l : EnvLoc} {x : String} {b : Binding}
    {bs : List (String × Ty)} (hw : W.envs l = some bs) (hl : l < n) :
    bindingValue s.popEnv l x b = bindingValue s l x b := by
  obtain ⟨e, he, hi⟩ := himp l bs hw
  refine bindingValue_congr (popEnv_env? hn hl) (fun e' t y he' hx => ?_)
  rw [he] at he'
  cases he'
  exact popEnv_env? hn (Nat.lt_trans (hi x t y hx).lt hl)

include hn hc in
/-- Flow facts of a record older than the newest one hold without the newest. -/
theorem FlowOK.pop {W : StoreTy} {e : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} (himp : ImportsOK W s)
    (h : FlowOK W s e Γ σ Φ) (he : e < n) :
    FlowOK (W.dropEnv n) s.popEnv e Γ σ Φ := by
  have hobjs : ∀ l d, W.objs l = some d → (W.dropEnv n).objs l = some d := fun _ _ h => h
  have hold : ∀ {y l b}, (Γ.lookup y).isSome = true → BindingAt s e y l b →
      bindingValue s.popEnv l y b = bindingValue s l y b := by
    intro y l b hy hb
    obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hy
    obtain ⟨l', b', bs, hb', hwl, _⟩ := h.vars y vt hvt
    obtain ⟨rfl, rfl⟩ := hb.unique hb'
    exact bindingValue_pop hn himp hwl (Nat.lt_of_le_of_lt (hb.pop hn hc he).2 he)
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hw hm => ?_, h.types, fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
    have hbv := hold (by simp [hx]) hb
    obtain ⟨hb', hle⟩ := hb.pop hn hc he
    have hl : l ≠ n := Nat.ne_of_lt (Nat.lt_of_le_of_lt hle he)
    rw [← (dropEnv_envs hl).1] at hwl
    exact ⟨l, b, bs, hb', hwl, hm, hmut, fun v hv t ht => ValueHasType.mono_objs hobjs _ (hval v (hbv ▸ hv) t ht),
      fun hs => by rw [(dropEnv_envs hl).2]; exact hst hs, fun hm hc => by rw [(dropEnv_envs hl).2]; exact hsh hm hc⟩
  · have hr' := hr.unpop hn
    have hl : l ≠ n := by
      rintro rfl
      simp [StoreTy.dropEnv] at hw
    rw [(dropEnv_envs hl).1] at hw
    exact h.scope y l bs t hr' hw hm
  · obtain ⟨ha, hgi, la, ba, loc, len, w, m, hba, hbv, ho, hidx, hlt⟩ := h.bounds i a hi
    refine ⟨ha, hgi, la, ba, loc, len, w, m, (hba.pop hn hc he).1, (hold ha hba).symm ▸ hbv, ho, ?_, hlt⟩
    cases i with
    | lit _ => exact hidx
    | var y =>
      obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
      exact ⟨li, bi, ni, (hbi.pop hn hc he).1, (hold (hgi y rfl) hbi).symm ▸ hvi, hni⟩
  · obtain ⟨v, hv, hty⟩ := h.this
    exact ⟨v, hv.pop hn hc he, ValueHasType.mono_objs hobjs _ hty⟩

theorem PrototypeLacks.popEnv {name : PropertyKey} {p : Option Loc} (h : PrototypeLacks s name p) :
    PrototypeLacks s.popEnv name p := by
  induction h with
  | root => exact .root
  | step ho hown hu _ ih => exact .step ho hown hu ih

include hn hc in
/-- An object that is not a closure over the newest record agrees with its type without it. -/
theorem ObjOK.pop {W : StoreTy} {o : Obj} {d : ObjTy} (himp : ImportsOK W s) (h : ObjOK W s o d)
    (hclo : ∀ c, o.kind = .closure c → c.env < n) : ObjOK (W.dropEnv n) s.popEnv o d := by
  have hobjs : ∀ l d, W.objs l = some d → (W.dropEnv n).objs l = some d := fun _ _ h => h
  cases d with
  | record fs =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun n' m t hm => ?_⟩
    have := h.2.2.2 n' m t hm
    revert this
    split
    · exact fun h => ⟨ValueHasType.mono_objs hobjs _ h.1, h.2⟩
    · exact id
    · exact fun h => ⟨h.1, h.2.1, h.2.2.popEnv⟩
  | array t =>
    obtain ⟨⟨len, hk, hlen, hel⟩, hp, hext, hunm, hprops⟩ := h
    refine ⟨⟨len, hk, hlen, fun i hi => ?_⟩, hp, hext, hunm, fun k p hkp => ?_⟩
    · obtain ⟨v, hv, hty⟩ := hel i hi
      exact ⟨v, hv, ValueHasType.mono_objs hobjs _ hty⟩
    · obtain ⟨hk', v, rfl, hty⟩ := hprops k p hkp
      exact ⟨hk', v, rfl, ValueHasType.mono_objs hobjs _ hty⟩
  | tuple ts =>
    obtain ⟨⟨hk, hlen, hel⟩, hp, hext, hunm, hprops⟩ := h
    refine ⟨⟨hk, hlen, fun i hi => ?_⟩, hp, hext, hunm, fun k p hkp => ?_⟩
    · obtain ⟨v, hv, hty⟩ := hel i hi
      exact ⟨v, hv, ValueHasType.mono_objs hobjs _ hty⟩
    · obtain ⟨hk', v, rfl, hty⟩ := hprops k p hkp
      exact ⟨hk', v, rfl, ValueHasType.mono_objs hobjs _ hty⟩
  | function F =>
    obtain ⟨hF, hk⟩ := h
    refine ⟨hF, ?_⟩
    cases hko : o.kind with
    | closure c =>
      rw [hko] at hk
      obtain ⟨f, Γc, F₀, σ, hcode, hkind, hf, hwf, hwF, hF₀, hσ, hcl, henv, hsh⟩ := hk
      have hce := hclo c hko
      refine ⟨f, Γc, F₀, σ, hcode, hkind, hf, hwf, hwF, hF₀, hσ, hcl, FlowOK.pop hn hc himp henv hce, ?_⟩
      intro y hy l bs t hr hw hm
      have hl : l ≠ n := by
        rintro rfl
        simp [StoreTy.dropEnv] at hw
      rw [(dropEnv_envs hl).1] at hw
      rw [(dropEnv_envs hl).2]
      exact hsh y hy l bs t (hr.unpop hn) hw hm
    | _ => rw [hko] at hk; exact hk.elim
  | builtin name F => exact h
  | intrinsic name =>
    refine ⟨h.1, fun m b t hm => ?_, h.2.2⟩
    obtain ⟨v, w, e, c, hown, hu, hv⟩ := h.2.1 m b t hm
    refine ⟨v, w, e, c, hown, hu, ?_⟩
    cases b with
    | none => exact ValueHasType.mono_objs hobjs t hv
    | some bn =>
      obtain ⟨f, rfl, hf⟩ := hv
      exact ⟨f, rfl, hobjs f _ hf⟩

include hn in
theorem CellsWF.pop (hc : Logic.CellsWF s) (hclo : ∀ l o c, s.obj? l = some o → o.kind = .closure c → c.env < n) :
    Logic.CellsWF s.popEnv := by
  refine ⟨fun l o ho => ?_, fun e r he => ?_⟩
  · have h := hc.objs l o ho
    refine ⟨h.proto, h.props, ?_⟩
    have hk := h.kind
    revert hk
    cases hko : o.kind with
    | closure c =>
      intro hk
      exact ⟨by simp [hn, hclo l o c ho hko], hk.2⟩
    | _ => exact id
  · obtain ⟨_, he'⟩ := popEnv_env?_some hn he
    have h := hc.envs e r he'
    exact ⟨h.outer, h.vars, h.this⟩

include hn in
/-- The store agrees with its typing without the newest record when no closure is over it. -/
theorem StoreOK.pop {W : StoreTy} (h : StoreOK W s)
    (hclo : ∀ l o c, s.obj? l = some o → o.kind = .closure c → c.env < n) :
    StoreOK (W.dropEnv n) s.popEnv := by
  have hobjs : ∀ l d, W.objs l = some d → (W.dropEnv n).objs l = some d := fun _ _ h => h
  refine ⟨fun l d hd => ?_, fun l bs hb => ?_, CellsWF.pop hn h.cells hclo, fun l bs hb => ?_⟩
  rotate_right
  · have hl : l ≠ n := by
      rintro rfl
      simp [StoreTy.dropEnv] at hb
    rw [(dropEnv_envs hl).1] at hb
    obtain ⟨e, he, hi⟩ := h.imports l bs hb
    have hlt : l < n := by
      have h₁ : l < s.envs.size := Logic.lt_of_env? he
      rw [hn] at h₁
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h₁) hl
    refine ⟨e, by rw [popEnv_env? hn hlt]; exact he, fun x t y hx => ?_⟩
    obtain ⟨him, ho, hth, ⟨g, hg, hgo⟩, htl, ⟨ty, bs', et, hxt, hwt, hyt, hsh, het, heto, hb'⟩⟩ := hi x t y hx
    have htn : t < n := Nat.lt_trans htl hlt
    have hgn : s.globalEnv < n := Nat.lt_trans ((h.cells.envs _ _ he).outer _ ho) hlt
    have htn' : t ≠ n := Nat.ne_of_lt htn
    exact ⟨him, ho, hth, ⟨g, by rw [show s.popEnv.globalEnv = s.globalEnv from rfl, popEnv_env? hn hgn]; exact hg, hgo⟩, htl,
      ⟨ty, bs', et, hxt, by rw [(dropEnv_envs htn').1]; exact hwt, hyt, by rw [(dropEnv_envs htn').2]; exact hsh,
        by rw [popEnv_env? hn htn]; exact het, heto, hb'⟩⟩
  · obtain ⟨o, ho, hok⟩ := h.objs l d hd
    exact ⟨o, ho, hok.pop hn h.cells h.imports (fun c hk => hclo l o c ho hk)⟩
  · have hl : l ≠ n := by
      rintro rfl
      simp [StoreTy.dropEnv] at hb
    rw [(dropEnv_envs hl).1] at hb
    obtain ⟨hnd, e, he, hv⟩ := h.envs l bs hb
    have hlt : l < n := by
      have h₁ : l < s.envs.size := Logic.lt_of_env? he
      rw [hn] at h₁
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h₁) hl
    exact ⟨hnd, e, by rw [popEnv_env? hn hlt]; exact he, fun x t hm => by
      obtain ⟨b, hb', hbv⟩ := hv x t hm
      exact ⟨b, hb', fun v hv => ValueHasType.mono_objs hobjs _ (hbv v hv)⟩⟩

end pop

/-- A step that adds one record no closure is over is a step without that record. -/
theorem Step.pop {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    (hst : Step W s W' s' env sm []) (hs : StoreOK W s) (hn : s'.envs.size = s.envs.size + 1)
    (hclo : ∀ l o c, s'.obj? l = some o → o.kind = .closure c → c.env < s.envs.size) :
    Step W s (W'.dropEnv s.envs.size) s'.popEnv env sm [] where
  ext := ⟨fun l d h => hst.ext.1 l d h, fun l bs h => by
    have hl : l ≠ s.envs.size := by rintro rfl; rw [hs.envs_none] at h; cases h
    rw [(dropEnv_envs hl).1, (dropEnv_envs hl).2]
    exact hst.ext.2 l bs h⟩
  ok := hst.ok.pop hn hclo
  preserves := by
    have hp := hst.preserves
    refine ⟨hp.objs_size, by simp [hn], fun l e he => ?_, hp.objs, hp.lengths, hp.intrinsics, hp.globalEnv,
      fun l e e' he he' => hp.indirect l e e' he (popEnv_env?_some hn he').2, hp.modules⟩
    rw [popEnv_env? hn (Logic.lt_of_env? he)]
    exact hp.envs l e he
  assigns := fun l bs x t e e' hw hm he he' =>
    hst.assigns l bs x t e e' hw hm he (popEnv_env?_some hn he').2
  newObjs := hst.newObjs
  newEnvs := fun l bs h h' => by
    have hl : l ≠ s.envs.size := by rintro rfl; simp [StoreTy.dropEnv] at h
    rw [(dropEnv_envs hl).1] at h
    exact hst.newEnvs l bs h h'
  closures := fun hf => hst.closures hf

/-! ## Binding the parameters -/

section params

variable {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}

theorem ArgsHaveTypes.rest {W : StoreTy} {r : Ty} :
    ∀ {args : List Value}, ArgsHaveTypes W args [] (some r) → ∀ v ∈ args, ValueHasType W v r
  | [], _, _, hv => by cases hv
  | a :: as, h, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact h.1
    · exact ArgsHaveTypes.rest h.2 v hv

/-- Parameters of the fragment, and a rest parameter, bound to arguments of their types; those
without parameter expressions create no closures and no records. -/
theorem safe_bindParams {K : Nat} (ihe : ∀ j < K, ExprSafe FragmentExpr j) {rest : Option Pattern}
    {rt : Option Ty} (hfrr : Pattern.optInFragment rest = true) :
    ∀ (params : List Pattern) (ts : List Ty) (args : List Value) (m : Nat) (Ψ : Flow) (Φp Φ' : Fl)
      (W : StoreTy) (s : State), m ≤ K → Pattern.listInFragment params = true →
    BindsParams Γ (some Ψ) params ts Φp → BindsRest Γ Φp rest rt Φ' →
    Γ.Covers (Pattern.summaries params ++ Pattern.optSummary rest) → Typed W s env Γ σ Ψ →
    ArgsHaveTypes W args (ts.map (·.subst σ)) (rt.map (·.subst σ)) → (∀ v ∈ args, v.Valid s) →
    DeclaredIn s env (Pattern.listNames params ++ Pattern.restNames rest) →
    Out W s env (Pattern.summaries params ++ Pattern.optSummary rest)
      (Pattern.listNames params ++ Pattern.restNames rest)
      (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧
        InitIn s' env (Pattern.listNames params ++ Pattern.restNames rest) ∧
        ((params ++ rest.toList).any (·.containsExpression) = false → NoNew s s'))
      (run (bindParams m env params rest args) s)
  | [], ts, args, m, Ψ, Φp, Φ', W, s, hm, _, hb, hr, hc, ht, ha, hav, hdecl => by
    cases hb
    cases m with
    | zero => simp only [bindParams, run_throw]; trivial
    | succ m =>
    cases hr with
    | none =>
      simp only [bindParams]
      exact Out.pure ht.store (show EnvMatches W s env Γ σ (some Ψ) ∧ InitIn s env _ ∧ _ from
        ⟨ht.flow, by simpa [Pattern.listNames, Pattern.restNames] using InitIn.nil ht.env, fun _ => NoNew.refl s⟩)
    | some hrb =>
      rename_i r u
      simp only [Pattern.optInFragment] at hfrr
      simp only [bindParams]
      have hsum : Pattern.summaries [] ++ Pattern.optSummary (some r) = {} ++ r.summary := by
        simp [Pattern.summaries, Pattern.optSummary]
      have hnames : Pattern.listNames [] ++ Pattern.restNames (some r) = r.names := by
        simp [Pattern.listNames, Pattern.restNames]
      rw [hsum] at hc ⊢
      rw [hnames] at hdecl ⊢
      have hvs := ArgsHaveTypes.rest (by simpa using ha)
      exact ((safe_allocRest (safe_bindPattern m (fun j hj => ihe j (by omega))) ht hfrr hrb hc.right hdecl args
        (fun v hv => ⟨hvs v hv, hav v hv⟩)).mono (fun _ h => by simpa using h) (fun h => by simpa using h)
        (fun _ h => h) (fun _ _ _ _ ⟨hf, hi, hn⟩ => ⟨hf, hi, fun h => hn (by simpa using h)⟩))
  | p :: ps, ts, args, m, Ψ, Φp, Φ', W, s, hm, hfr, hb, hr, hc, ht, ha, hav, hdecl => by
    cases hb with
    | cons hp hrest =>
    rename_i τ Φ₁ ts'
    simp only [Pattern.listInFragment, Bool.and_eq_true] at hfr
    have hsum : Pattern.summaries (p :: ps) ++ Pattern.optSummary rest =
        p.summary ++ (Pattern.summaries ps ++ Pattern.optSummary rest) := by
      simp [Pattern.summaries, Summary.append_assoc]
    have hnames : Pattern.listNames (p :: ps) ++ Pattern.restNames rest =
        p.names ++ (Pattern.listNames ps ++ Pattern.restNames rest) := by
      simp [Pattern.listNames]
    rw [hsum] at hc ⊢
    rw [hnames] at hdecl ⊢
    cases m with
    | zero => simp only [bindParams, run_throw]; trivial
    | succ m =>
    have hP : PatternSafe m := safe_bindPattern m (fun j hj => ihe j (by omega))
    have step : ∀ (a : Value) (as : List Value), ValueHasType W a (τ.subst σ) → a.Valid s →
        ArgsHaveTypes W as (ts'.map (·.subst σ)) (rt.map (·.subst σ)) → (∀ v ∈ as, v.Valid s) →
        Out W s env (p.summary ++ (Pattern.summaries ps ++ Pattern.optSummary rest))
          (p.names ++ (Pattern.listNames ps ++ Pattern.restNames rest))
          (fun W' _ s' => EnvMatches W' s' env Γ σ Φ' ∧
            InitIn s' env (p.names ++ (Pattern.listNames ps ++ Pattern.restNames rest)) ∧
            ((p :: ps ++ rest.toList).any (·.containsExpression) = false → NoNew s s'))
          (run (bindPattern m env .init p a >>= fun _ => bindParams m env ps rest as) s) := by
      intro a as hat hav' has hvs
      refine Out.bind ht.store ht.env ((hP hfr.1 hp hc.left ht hat hav' MinLen.zero
        (hdecl.sub fun _ h => List.mem_append_left _ h)).mono (fun _ h => h) (fun h => h)
        (fun _ h => List.mem_append_left _ h) (fun _ _ _ _ h => h)) (fun W₁ _ s₁ hst ⟨hf₁, hi₁, hn₁⟩ => ?_)
      obtain ⟨Ψ₁, rfl, hf₁'⟩ := hf₁.some_of
      exact (safe_bindParams ihe hfrr ps ts' as m Ψ₁ Φp Φ' W₁ s₁ (by omega) hfr.2 hrest hr hc.right
        (ht.next hst hf₁') (ArgsHaveTypes.mono hst.ext _ _ _ has) (fun v hv => Value.Valid.of_step hst (hvs v hv))
        ((hdecl.preserve hst.preserves).sub fun _ h => List.mem_append_right _ h)).mono (fun _ h => h) (fun h => h)
        (fun _ h => List.mem_append_right _ h)
        (fun _ _ _ hst' ⟨hf, hi, hn⟩ => ⟨hf, (hi₁.preserve hst'.preserves).append hi, fun h => by
          simp only [List.cons_append, List.any_cons, Bool.or_eq_false_iff] at h
          exact (hn₁ h.1).trans (hn h.2)⟩)
    cases args with
    | nil =>
      simp only [bindParams]
      exact step .undefined [] (ha _ (by simp)) trivial (fun _ h => ha _ (by simp [h])) (fun _ h => by cases h)
    | cons a as =>
      simp only [bindParams]
      exact step a as ha.1 (hav a (by simp)) ha.2 (fun v h => hav v (by simp [h]))

end params

/-! ## Flow facts after binding parameters without expressions -/

/-- The flow facts after binding names `xs` from `Φ`: those of `Φ`, and current types of the names. -/
def FlowFrom (Φ : Flow) (xs : List String) (Φ' : Fl) : Prop :=
  ∃ Ψ, Φ' = some Ψ ∧ (∀ q ∈ Ψ.types, q ∈ Φ.types ∨ q.1 ∈ xs) ∧ (∀ q ∈ Ψ.bounds, q ∈ Φ.bounds)

theorem FlowFrom.refl (Φ : Flow) (xs : List String) : FlowFrom Φ xs (some Φ) :=
  ⟨Φ, rfl, fun _ h => .inl h, fun _ h => h⟩

theorem FlowFrom.trans {Φ Ψ : Flow} {xs ys : List String} {Φ' : Fl} (h₁ : FlowFrom Φ xs (some Ψ))
    (h₂ : FlowFrom Ψ ys Φ') : FlowFrom Φ (xs ++ ys) Φ' := by
  obtain ⟨Ψ₁, he, ht₁, hb₁⟩ := h₁
  cases he
  obtain ⟨Ψ₂, rfl, ht₂, hb₂⟩ := h₂
  refine ⟨Ψ₂, rfl, fun q hq => ?_, fun q hq => hb₁ q (hb₂ q hq)⟩
  rcases ht₂ q hq with h | h
  · rcases ht₁ q h with h' | h'
    · exact .inl h'
    · exact .inr (List.mem_append_left _ h')
  · exact .inr (List.mem_append_right _ h)

theorem FlowFrom.init (Φ : Flow) (x : String) (τ : Ty) : FlowFrom Φ [x] (some (Φ.init x τ)) := by
  refine ⟨_, rfl, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [Flow.init, Flow.assign, Flow.forget, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact .inr (by simp)
    · exact .inl (List.mem_filter.mp hq).1
  · simp only [Flow.init, Flow.assign, Flow.forget] at hq
    exact (List.mem_filter.mp hq).1

mutual

theorem BindsPattern.flowFrom {Γ : Ctx} : ∀ {p : Pattern} {Φ : Flow} {τ : Ty} {n : Nat} {Φ' : Fl},
    p.containsExpression = false → BindsPattern Γ (some Φ) p τ n Φ' → FlowFrom Φ p.names Φ'
  | .ident x, Φ, τ, n, Φ', _, h => by
    cases h with
    | ident _ _ _ => exact FlowFrom.init Φ x τ
  | .default _ _, _, _, _, _, hp, _ => by simp [Pattern.containsExpression] at hp
  | .array elems rest, Φ, τ, n, Φ', hp, h => by
    simp only [Pattern.containsExpression, Bool.or_eq_false_iff] at hp
    cases h with
    | array _ he => exact BindsElems.flowFrom hp.1 hp.2 he
  | .object props r, Φ, τ, n, Φ', hp, h => by
    simp only [Pattern.containsExpression] at hp
    cases h with
    | object hps =>
      have := BindsProps.flowFrom hp hps
      simpa [Pattern.names] using this
termination_by p => sizeOf p

theorem BindsElems.flowFrom {Γ : Ctx} {src : Ty} {n : Nat} : ∀ {es : List (Option Pattern)}
    {rest : Option Pattern} {i : Nat} {Φ : Flow} {Φ' : Fl},
    Pattern.elemsContainExpression es = false → Pattern.restContainsExpression rest = false →
    BindsElems Γ (some Φ) src n i es rest Φ' → FlowFrom Φ (Pattern.optNames es ++ Pattern.restNames rest) Φ'
  | [], none, _, Φ, Φ', _, _, h => by
    cases h
    exact FlowFrom.refl Φ _
  | [], some r, _, Φ, Φ', _, hr, h => by
    simp only [Pattern.restContainsExpression] at hr
    cases h with
    | rest _ hb => simpa [Pattern.optNames, Pattern.restNames] using BindsPattern.flowFrom hr hb
  | none :: es, rest, i, Φ, Φ', he, hr, h => by
    simp only [Pattern.elemsContainExpression] at he
    cases h with
    | hole h' => simpa [Pattern.optNames, Pattern.restNames] using BindsElems.flowFrom he hr h'
  | some q :: es, rest, i, Φ, Φ', he, hr, h => by
    simp only [Pattern.elemsContainExpression, Bool.or_eq_false_iff] at he
    cases h with
    | elem _ hq hes =>
      obtain ⟨Ψ₁, rfl, h₁⟩ := BindsPattern.flowFrom he.1 hq
      have := (show FlowFrom Φ q.names (some Ψ₁) from ⟨Ψ₁, rfl, h₁⟩).trans (BindsElems.flowFrom he.2 hr hes)
      simpa [Pattern.optNames, Pattern.restNames, List.append_assoc] using this
termination_by es rest => sizeOf es + sizeOf rest

theorem BindsProps.flowFrom {Γ : Ctx} {τ : Ty} : ∀ {ps : List (PropName × Pattern)} {Φ : Flow} {Φ' : Fl},
    Pattern.propsContainExpression ps = false → BindsProps Γ (some Φ) τ ps Φ' →
    FlowFrom Φ (Pattern.propNames ps) Φ'
  | [], Φ, Φ', _, h => by
    cases h
    exact FlowFrom.refl Φ _
  | (.computed _, _) :: _, _, _, hp, _ => by simp [Pattern.propsContainExpression] at hp
  | (.lit _, q) :: ps, Φ, Φ', hp, h => by
    simp only [Pattern.propsContainExpression, Bool.or_eq_false_iff] at hp
    cases h with
    | cons _ _ hq hrest =>
      obtain ⟨Ψ₁, rfl, h₁⟩ := BindsPattern.flowFrom hp.1 hq
      exact (show FlowFrom Φ q.names (some Ψ₁) from ⟨Ψ₁, rfl, h₁⟩).trans (BindsProps.flowFrom hp.2 hrest)
termination_by ps => sizeOf ps

end

theorem BindsParams.flowFrom {Γ : Ctx} : ∀ {params : List Pattern} {ts : List Ty} {Φ : Flow} {Φ' : Fl},
    params.any (·.containsExpression) = false → BindsParams Γ (some Φ) params ts Φ' →
    FlowFrom Φ (Pattern.listNames params) Φ'
  | [], _, Φ, _, _, h => by cases h; exact FlowFrom.refl Φ _
  | p :: ps, _, Φ, _, hp, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hp
    cases h with
    | cons hb hrest =>
      obtain ⟨Ψ₁, rfl, h₁⟩ := BindsPattern.flowFrom hp.1 hb
      exact (show FlowFrom Φ p.names (some Ψ₁) from ⟨Ψ₁, rfl, h₁⟩).trans (BindsParams.flowFrom hp.2 hrest)

theorem Fl.join_some_left (Φ : Flow) (Ψ : Fl) : ∃ Φ', Fl.join (some Φ) Ψ = some Φ' := by
  cases Ψ <;> exact ⟨_, rfl⟩

mutual

/-- Binding a pattern in reachable code leaves the code reachable. -/
theorem BindsPattern.reach {Γ : Ctx} : ∀ {p : Pattern} {Φ : Flow} {τ : Ty} {n : Nat} {Φ' : Fl},
    BindsPattern Γ (some Φ) p τ n Φ' → ∃ Ψ, Φ' = some Ψ
  | .ident _, _, _, _, _, h => by cases h with | ident _ _ _ => exact ⟨_, rfl⟩
  | .default q d, Φ, _, _, _, h => by
    cases h with
    | default _ hb =>
      obtain ⟨Φj, hj⟩ := Fl.join_some_left Φ _
      rw [hj] at hb
      exact BindsPattern.reach hb
  | .array elems rest, _, _, _, _, h => by cases h with | array _ he => exact BindsElems.reach he
  | .object props _, _, _, _, _, h => by cases h with | object hps => exact BindsProps.reach hps
termination_by p => sizeOf p

theorem BindsElems.reach {Γ : Ctx} {src : Ty} {n : Nat} : ∀ {es : List (Option Pattern)}
    {rest : Option Pattern} {i : Nat} {Φ : Flow} {Φ' : Fl},
    BindsElems Γ (some Φ) src n i es rest Φ' → ∃ Ψ, Φ' = some Ψ
  | [], none, _, _, _, h => by cases h; exact ⟨_, rfl⟩
  | [], some _, _, _, _, h => by cases h with | rest _ hb => exact BindsPattern.reach hb
  | none :: _, _, _, _, _, h => by cases h with | hole h' => exact BindsElems.reach h'
  | some _ :: _, _, _, _, _, h => by
    cases h with
    | elem _ hq hes =>
      obtain ⟨Ψ₁, rfl⟩ := BindsPattern.reach hq
      exact BindsElems.reach hes
termination_by es rest => sizeOf es + sizeOf rest

theorem BindsProps.reach {Γ : Ctx} {τ : Ty} : ∀ {ps : List (PropName × Pattern)} {Φ : Flow} {Φ' : Fl},
    BindsProps Γ (some Φ) τ ps Φ' → ∃ Ψ, Φ' = some Ψ
  | [], _, _, h => by cases h; exact ⟨_, rfl⟩
  | _ :: _, _, _, h => by
    cases h with
    | cons _ _ hq hrest =>
      obtain ⟨Ψ₁, rfl⟩ := BindsPattern.reach hq
      exact BindsProps.reach hrest
termination_by ps => sizeOf ps

end

theorem BindsRest.reach {Γ : Ctx} {Φ : Flow} {rest : Option Pattern} {rt : Option Ty} {Φ' : Fl}
    (h : BindsRest Γ (Option.some Φ) rest rt Φ') : ∃ Ψ, Φ' = Option.some Ψ := by
  cases h with
  | none => exact ⟨_, rfl⟩
  | some hb => exact BindsPattern.reach hb

/-- The flow facts after binding parameters and a rest parameter without expressions. -/
theorem BindsRest.flowFrom {Γ : Ctx} {params : List Pattern} {rest : Option Pattern} {ts : List Ty}
    {rt : Option Ty} {Φ : Flow} {Φp Φ' : Fl} (hp : (params ++ rest.toList).any (·.containsExpression) = false)
    (hb : BindsParams Γ (Option.some Φ) params ts Φp) (hr : BindsRest Γ Φp rest rt Φ') :
    FlowFrom Φ (Pattern.listNames params ++ Pattern.restNames rest) Φ' := by
  simp only [List.any_append, Bool.or_eq_false_iff] at hp
  obtain ⟨Ψ, rfl, hty, hbd⟩ := BindsParams.flowFrom hp.1 hb
  cases hr with
  | none => simp only [Pattern.restNames, List.append_nil]; exact ⟨Ψ, rfl, hty, hbd⟩
  | some hrb =>
    exact FlowFrom.trans ⟨Ψ, rfl, hty, hbd⟩ (BindsPattern.flowFrom (by simpa using hp.2) hrb)

theorem BindsParams.reach {Γ : Ctx} : ∀ {params : List Pattern} {ts : List Ty} {Φ : Flow} {Φ' : Fl},
    BindsParams Γ (some Φ) params ts Φ' → ∃ Ψ, Φ' = some Ψ
  | [], _, _, _, h => by cases h; exact ⟨_, rfl⟩
  | _ :: _, _, _, _, h => by
    cases h with
    | cons hb hrest =>
      obtain ⟨Ψ₁, rfl⟩ := BindsPattern.reach hb
      exact BindsParams.reach hrest

/-! ## Entering the record again -/

theorem popEnv_pushEnv {s : State} {n : EnvLoc} {r : EnvRec} (hn : s.envs.size = n + 1)
    (he : s.env? n = some r) : s.popEnv.pushEnv r = s := by
  cases s
  simp only [State.popEnv, State.pushEnv, State.mk.injEq, and_true, true_and]
  apply Array.ext
  · simp_all
  · intro i h1 h2
    simp only [Array.getElem_push, Array.size_pop, Array.getElem_pop]
    split
    · rfl
    · have : i = n := by simp_all; omega
      subst this
      simp only [State.env?] at he
      rw [Array.getElem?_eq_getElem h2] at he
      exact (Option.some.inj he).symm

theorem fnState_nil {s : State} {r : EnvRec} : fnState s r [] = s.pushEnv r := by
  simp [fnState, State.pushEnv, Logic.functionBindings, fnObjs]

theorem ThisIs.pushEnv' {s : State} {r : EnvRec} {e : EnvLoc} {v : Value} (h : ThisIs s e v) :
    ThisIs (s.pushEnv r) e v := by
  induction h with
  | here he ht hv => exact .here (by rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he) ht hv
  | outer he ht ho _ ih => exact .outer (by rw [pushEnv_env?_old (Logic.lt_of_env? he)]; exact he) ht ho ih

/-- `this` in the newest record, entered again with the same `this` binding and outer record. -/
theorem ThisIs.reenter {s : State} {n : EnvLoc} {r r' : EnvRec} {v : Value} {fds : List (String × Function)}
    (hn : s.envs.size = n + 1) (hc : Logic.CellsWF s) (he : s.env? n = some r) (h : ThisIs s n v)
    (ht : r'.thisBinding = r.thisBinding) (ho : r'.outer = r.outer) :
    ThisIs (fnState s.popEnv r' fds) n v := by
  have hsz : s.popEnv.envs.size = n := by simp [hn]
  have hnew : (fnState s.popEnv r' fds).env? n =
      some { r' with vars := r'.vars ++ Logic.functionBindings s.popEnv.objs.size fds } := by
    rw [← hsz]; exact fnState_env?_new
  cases h with
  | here he' htb hv =>
    rw [he] at he'; cases he'
    exact .here hnew (by rw [ht]; exact htb) hv
  | outer he' htb ho' h' =>
    rw [he] at he'; cases he'
    have hlt := (hc.envs n _ he).outer _ ho'
    have h₁ : ThisIs s.popEnv _ v := h'.pop hn hc hlt
    have h₂ := (fnState_grows (s := s.popEnv) (r := r') (fds := fds)).this (ThisIs.pushEnv' h₁)
    exact .outer hnew (by rw [ht]; exact htb) (by rw [ho]; exact ho') h₂

end JS.Types
