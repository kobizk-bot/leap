import JS.Types.Soundness
import JS.Types.Metatheory
import JS.Logic.Env


/-!
# Typed steps

`Step W s W' s' env sm inits`: evaluation from `s`, typed by `W`, to `s'`, typed by `W'`, keeps
the store typed, extends the store typing only with new cells, changes the store only as
`Preserves` allows and the typed bindings only as the summary `sm` allows (`Assigns`). The
outcome of an evaluation (`Out`) is a step, and for a normal result also a property of the
result. Steps compose, so outcomes do along `bind`.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error)

/-- The closures of a state run functions of the fragment. -/
def FragmentClosures (s : State) : Prop :=
  ∀ l o c, s.obj? l = some o → o.kind = .closure c → ∃ f, c.code = .function f ∧ f.inFragment = true

/-- Each closure of `s'` is one of `s`. -/
def ClosuresFrom (s s' : State) : Prop :=
  ∀ l o c, s'.obj? l = some o → o.kind = .closure c → ∃ o', s.obj? l = some o' ∧ o'.kind = .closure c

theorem ClosuresFrom.fragment {s s' : State} (h : ClosuresFrom s s') (hf : FragmentClosures s) :
    FragmentClosures s' := by
  intro l o c ho hk
  obtain ⟨o', ho', hk'⟩ := h l o c ho hk
  exact hf l o' c ho' hk'

structure Step (W : StoreTy) (s : State) (W' : StoreTy) (s' : State) (env : EnvLoc)
    (sm : Summary) (inits : List String) : Prop where
  ext : W ≼ W'
  ok : StoreOK W' s'
  preserves : Preserves W s s'
  assigns : Assigns W s s' env sm inits
  newObjs : ∀ l d, W'.objs l = some d → W.objs l = none →
    s.objs.size ≤ l ∧ ∀ name F, d ≠ .builtin name F
  newEnvs : ∀ l bs, W'.envs l = some bs → W.envs l = none → s.envs.size ≤ l
  closures : FragmentClosures s → FragmentClosures s'

/-- The outcome of an evaluation: a typed step, for a normal result `R` of the result, and for a
`throw` a valid thrown value. -/
def Out {α : Type} (W : StoreTy) (s : State) (env : EnvLoc) (sm : Summary) (inits : List String)
    (R : StoreTy → α → State → Prop) : Except Abort α × State → Prop
  | (.ok a, s') => ∃ W', Step W s W' s' env sm inits ∧ R W' a s'
  | (.error (.throw v), s') => ∃ W', Step W s W' s' env sm inits ∧ v.Valid s'
  | (.error .outOfFuel, _) => True
  | (.error (.limit _), _) => True
  | (.error (.unsupported _), _) => False

@[simp] theorem Summary.append_assigned (a b : Summary) : (a ++ b).assigned = a.assigned ++ b.assigned := rfl
@[simp] theorem Summary.append_calls (a b : Summary) : (a ++ b).calls = (a.calls || b.calls) := rfl
@[simp] theorem Summary.append_inner (a b : Summary) : (a ++ b).inner = a.inner ++ b.inner := rfl
@[simp] theorem Summary.append_innerAssigned (a b : Summary) :
    (a ++ b).innerAssigned = a.innerAssigned ++ b.innerAssigned := rfl
@[simp] theorem Summary.append_reads (a b : Summary) : (a ++ b).reads = a.reads ++ b.reads := rfl

/-! ## Preservation -/

theorem Preserves.refl (W : StoreTy) (s : State) : Preserves W s s where
  objs_size := Nat.le_refl _
  envs_size := Nat.le_refl _
  envs := fun _ e he => ⟨e, he, rfl, rfl, rfl, fun _ => rfl, fun _ b hb hi => ⟨b, hb, hi⟩⟩
  objs := fun _ _ ho => .inr ho
  lengths := fun _ len w h => ⟨len, w, h, Nat.le_refl _⟩
  intrinsics := rfl
  globalEnv := rfl
  indirect := fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl
  modules := rfl

theorem obj?_lt {s : State} {l : Loc} {o : Obj} (h : s.obj? l = some o) : l < s.objs.size := by
  simp only [State.obj?] at h
  exact (Array.getElem?_eq_some_iff.1 h).1

theorem Preserves.trans {W W₁ : StoreTy} {s s₁ s₂ : State} (h₁ : Preserves W s s₁)
    (hw : W ≼ W₁) (hnew : ∀ l d, W₁.objs l = some d → W.objs l = none → s.objs.size ≤ l)
    (h₂ : Preserves W₁ s₁ s₂) : Preserves W s s₂ where
  objs_size := Nat.le_trans h₁.objs_size h₂.objs_size
  envs_size := Nat.le_trans h₁.envs_size h₂.envs_size
  envs := by
    intro l e he
    obtain ⟨e₁, he₁, ho₁, ht₁, hu₁, hv₁, hi₁⟩ := h₁.envs l e he
    obtain ⟨e₂, he₂, ho₂, ht₂, hu₂, hv₂, hi₂⟩ := h₂.envs l e₁ he₁
    refine ⟨e₂, he₂, ho₂.trans ho₁, ht₂.trans ht₁, hu₂.trans hu₁, fun x => (hv₂ x).trans (hv₁ x), ?_⟩
    intro x b hb hi
    obtain ⟨b₁, hb₁, hi'⟩ := hi₁ x b hb hi
    exact hi₂ x b₁ hb₁ hi'
  objs := by
    intro l o ho
    rcases h₁.objs l o ho with h | h
    · exact .inl h
    · rcases h₂.objs l o h with ⟨d, hd, hst⟩ | h'
      · cases hw0 : W.objs l with
        | none => exact absurd (obj?_lt ho) (Nat.not_lt.mpr (hnew l d hd hw0))
        | some d₀ =>
          have hd' := hw.1 l d₀ hw0
          rw [hd] at hd'
          exact .inl ⟨d₀, rfl, Option.some.inj hd' ▸ hst⟩
      · exact .inr h'
  lengths := by
    intro l len w h
    obtain ⟨len₁, w₁, h₁', hle₁⟩ := h₁.lengths l len w h
    obtain ⟨len₂, w₂, h₂', hle₂⟩ := h₂.lengths l len₁ w₁ h₁'
    exact ⟨len₂, w₂, h₂', Nat.le_trans hle₁ hle₂⟩
  intrinsics := h₂.intrinsics.trans h₁.intrinsics
  globalEnv := h₂.globalEnv.trans h₁.globalEnv
  indirect := by
    intro l e e₂ he he₂
    obtain ⟨e₁, he₁, _⟩ := h₁.envs l e he
    exact (h₂.indirect l e₁ e₂ he₁ he₂).trans (h₁.indirect l e e₁ he he₁)
  modules := h₂.modules.trans h₁.modules

/-! ## Assignments -/

theorem Assigns.refl (W : StoreTy) (s : State) (env : EnvLoc) (sm : Summary) (inits : List String) :
    Assigns W s s env sm inits := by
  intro l bs x t e e' _ _ he he'
  rw [he] at he'
  cases he'
  exact .inl rfl

theorem Assigns.mono {W : StoreTy} {s s' : State} {env : EnvLoc} {sm sm' : Summary}
    {inits inits' : List String} (h : Assigns W s s' env sm inits)
    (ha : ∀ x ∈ sm.assigned, x ∈ sm'.assigned) (hc : sm.calls = true → sm'.calls = true)
    (hi : ∀ x ∈ inits, x ∈ inits') : Assigns W s s' env sm' inits' := by
  intro l bs x t e e' hw hm he he'
  rcases h l bs x t e e' hw hm he he' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr (.inl ⟨ha x h1, h2⟩)
  · exact .inr (.inr (.inl ⟨hc h1, h2⟩))
  · exact .inr (.inr (.inr ⟨hi x h1, h2⟩))

theorem Assigns.trans {W W₁ : StoreTy} {s s₁ s₂ : State} {env : EnvLoc} {sm₁ sm₂ : Summary}
    {inits : List String} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (hp : Preserves W s s₁) (hw : W ≼ W₁) (h₁ : Assigns W s s₁ env sm₁ inits)
    (h₂ : Assigns W₁ s₁ s₂ env sm₂ inits) : Assigns W s s₂ env (sm₁ ++ sm₂) inits := by
  intro l bs x t e e₂ hwl hm he he₂
  obtain ⟨e₁, he₁, _⟩ := hp.envs l e he
  obtain ⟨hwl₁, hsh⟩ := hw.2 l bs hwl
  have lift : (e₁.vars.lookup x = e.vars.lookup x ∨ (x ∈ sm₁.assigned ∧ Resolves s env x l) ∨
      (sm₁.calls = true ∧ x ∈ W.shared l) ∨ (x ∈ inits ∧ l = env)) := h₁ l bs x t e e₁ hwl hm he he₁
  rcases lift with h' | ⟨ha, hr⟩ | ⟨hc, hsh'⟩ | hi
  · rcases h₂ l bs x t e₁ e₂ hwl₁ hm he₁ he₂ with h | ⟨ha, hr⟩ | ⟨hc, hsh'⟩ | hi
    · exact .inl (h.trans h')
    · exact .inr (.inl ⟨List.mem_append_right _ ha, hp.resolves_back hs hr henv⟩)
    · exact .inr (.inr (.inl ⟨by simp [hc], hsh ▸ hsh'⟩))
    · exact .inr (.inr (.inr hi))
  · exact .inr (.inl ⟨List.mem_append_left _ ha, hr⟩)
  · exact .inr (.inr (.inl ⟨by simp [hc], hsh'⟩))
  · exact .inr (.inr (.inr hi))

/-! ## Steps -/

theorem Step.refl {W : StoreTy} {s : State} (hs : StoreOK W s) (env : EnvLoc) (sm : Summary)
    (inits : List String) : Step W s W s env sm inits where
  ext := WorldExtends.refl W
  ok := hs
  preserves := Preserves.refl W s
  assigns := Assigns.refl W s env sm inits
  newObjs := fun _ _ h h' => by rw [h] at h'; cases h'
  newEnvs := fun _ _ h h' => by rw [h] at h'; cases h'
  closures := id

theorem Step.mono {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm sm' : Summary}
    {inits inits' : List String} (h : Step W s W' s' env sm inits)
    (ha : ∀ x ∈ sm.assigned, x ∈ sm'.assigned) (hc : sm.calls = true → sm'.calls = true)
    (hi : ∀ x ∈ inits, x ∈ inits') : Step W s W' s' env sm' inits' :=
  { h with assigns := h.assigns.mono ha hc hi }

theorem Step.trans {W W₁ W₂ : StoreTy} {s s₁ s₂ : State} {env : EnvLoc} {sm₁ sm₂ : Summary}
    {inits : List String} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (h₁ : Step W s W₁ s₁ env sm₁ inits) (h₂ : Step W₁ s₁ W₂ s₂ env sm₂ inits) :
    Step W s W₂ s₂ env (sm₁ ++ sm₂) inits where
  ext := h₁.ext.trans h₂.ext
  ok := h₂.ok
  preserves := h₁.preserves.trans h₁.ext (fun l d h h' => (h₁.newObjs l d h h').1) h₂.preserves
  assigns := Assigns.trans hs henv h₁.preserves h₁.ext h₁.assigns h₂.assigns
  newObjs := by
    intro l d h h'
    cases h₁w : W₁.objs l with
    | none =>
      obtain ⟨hge, hk⟩ := h₂.newObjs l d h h₁w
      exact ⟨Nat.le_trans h₁.preserves.objs_size hge, hk⟩
    | some d₁ =>
      have hd := h₂.ext.1 l d₁ h₁w
      rw [h] at hd
      exact Option.some.inj hd ▸ h₁.newObjs l d₁ h₁w h'
  newEnvs := by
    intro l bs h h'
    cases h₁w : W₁.envs l with
    | none => exact Nat.le_trans h₁.preserves.envs_size (h₂.newEnvs l bs h h₁w)
    | some bs₁ => exact h₁.newEnvs l bs₁ h₁w h'
  closures := h₂.closures ∘ h₁.closures

/-! ## Outcomes -/

theorem Out.mono {α : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm sm' : Summary}
    {inits inits' : List String} {R R' : StoreTy → α → State → Prop} {o : Except Abort α × State}
    (h : Out W s env sm inits R o) (ha : ∀ x ∈ sm.assigned, x ∈ sm'.assigned)
    (hc : sm.calls = true → sm'.calls = true) (hi : ∀ x ∈ inits, x ∈ inits')
    (hR : ∀ W' a s', Step W s W' s' env sm inits → R W' a s' → R' W' a s') :
    Out W s env sm' inits' R' o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v => obtain ⟨W', hst, hthv⟩ := h; exact ⟨W', hst.mono ha hc hi, hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hr⟩ := h
    exact ⟨W', hst.mono ha hc hi, hR W' a s' hst hr⟩

theorem Out.pure {α : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} {R : StoreTy → α → State → Prop} {a : α} (hs : StoreOK W s)
    (hr : R W a s) : Out W s env sm inits R (run (Pure.pure a : M α) s) :=
  ⟨W, Step.refl hs env sm inits, hr⟩

/-- Outcomes compose along `bind`: the first part's outcome, and for each of its results the
second part's outcome from there. -/
theorem Out.bind {α β : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm₁ sm₂ : Summary}
    {inits : List String} {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop}
    {c : M α} {d : α → M β} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (h₁ : Out W s env sm₁ inits R₁ (run c s))
    (h₂ : ∀ W₁ a s₁, Step W s W₁ s₁ env sm₁ inits → R₁ W₁ a s₁ →
      Out W₁ s₁ env sm₂ inits R (run (d a) s₁)) :
    Out W s env (sm₁ ++ sm₂) inits R (run (c >>= d) s) := by
  rw [run_bind]
  rcases hc : run c s with ⟨r, s₁⟩
  rw [hc] at h₁
  rcases r with e | a
  · cases e with
    | throw v =>
      obtain ⟨W₁, hst, hthv⟩ := h₁
      exact ⟨W₁, hst.mono (fun x hx => List.mem_append_left _ hx)
        (fun h => by simp [h]) (fun _ h => h), hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h₁
  · obtain ⟨W₁, hst₁, hr₁⟩ := h₁
    have h := h₂ W₁ a s₁ hst₁ hr₁
    dsimp only
    rcases hd : run (d a) s₁ with ⟨r₂, s₂⟩
    rw [hd] at h
    rcases r₂ with e₂ | b
    · cases e₂ with
      | throw v => obtain ⟨W₂, hst₂, hthv⟩ := h; exact ⟨W₂, Step.trans hs henv hst₁ hst₂, hthv⟩
      | outOfFuel => trivial
      | limit _ => trivial
      | unsupported => exact h
    · obtain ⟨W₂, hst₂, hr₂⟩ := h
      exact ⟨W₂, Step.trans hs henv hst₁ hst₂, hr₂⟩

end JS.Types
