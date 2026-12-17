import JS.Types.Safety.Closure

/-!
# Calls

A call of a typed function value from a typed state: the store typing grows by new cells, the
caller's typed bindings change only where shared, and a result has the instantiated result
type. A function value of a function type is a closure, typed by its code, or a built-in, typed
by its contract; a subtype's parameters accept the arguments, and its result is a subtype.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- A call from `s`, typed by `W`, to `s'`, typed by `W'`. -/
structure CallStep (W : StoreTy) (s : State) (W' : StoreTy) (s' : State) : Prop where
  ext : W ≼ W'
  ok : StoreOK W' s'
  preserves : Preserves W s s'
  unshared : Unshared W s s'
  newObjs : ∀ l d, W'.objs l = some d → W.objs l = none →
    s.objs.size ≤ l ∧ ∀ name F, d ≠ .builtin name F
  newEnvs : ∀ l bs, W'.envs l = some bs → W.envs l = none → s.envs.size ≤ l
  closures : FragmentClosures s → FragmentClosures s'

/-- The outcome of a call with result type `res`. -/
def CallOut (W : StoreTy) (s : State) (res : Ty) : Except Abort Value × State → Prop
  | (.ok v, s') => ∃ W', CallStep W s W' s' ∧ ValueHasType W' v res ∧ v.Valid s'
  | (.error (.throw v), s') => ∃ W', CallStep W s W' s' ∧ v.Valid s'
  | (.error .outOfFuel, _) => True
  | (.error (.limit _), _) => True
  | (.error (.unsupported _), _) => False

section steps

variable {W W' : StoreTy} {s s' : State}

/-- A call is a typed step of code that calls functions. -/
theorem CallStep.step (h : CallStep W s W' s') (env : EnvLoc) {sm : Summary} (hc : sm.calls = true)
    (inits : List String) : Step W s W' s' env sm inits where
  ext := h.ext
  ok := h.ok
  preserves := h.preserves
  assigns := fun l bs x t e e' hw hm he he' => by
    by_cases hx : x ∈ W.shared l
    · exact .inr (.inr (.inl ⟨hc, hx⟩))
    · exact .inl (h.unshared l bs x t e e' hw hm hx he he')
  newObjs := h.newObjs
  newEnvs := h.newEnvs
  closures := h.closures

/-- A step of the call from the caller's state is a typed call when what it assigns through the
closure's environment is shared. -/
theorem CallStep.of_step {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    (hst : Step W s W' s' env sm [])
    (hsh : ∀ y ∈ sm.assigned, ∀ l bs t, Resolves s env y l → W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l) :
    CallStep W s W' s' := by
  refine ⟨hst.ext, hst.ok, hst.preserves, fun l bs x t e e' hwl hm hx he he' => ?_, hst.newObjs, hst.newEnvs,
    hst.closures⟩
  rcases hst.assigns l bs x t e e' hwl hm he he' with h | ⟨hxa, hres⟩ | ⟨_, hsh₁⟩ | ⟨h, _⟩
  · exact h
  · exact absurd (hsh x hxa l bs t hres hwl hm) hx
  · exact absurd hsh₁ hx
  · cases h

theorem CallOut.out {τ : Ty} {o : Except Abort Value × State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (h : CallOut W s τ o) (hc : sm.calls = true) :
    Out W s env sm inits (fun W' v s' => ValueHasType W' v τ ∧ v.Valid s') o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | v
  · cases e with
    | throw v => obtain ⟨W', hst, hthv⟩ := h; exact ⟨W', hst.step env hc inits, hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hv, hvv⟩ := h
    exact ⟨W', hst.step env hc inits, hv, hvv⟩

theorem CallOut.mono {τ τ' : Ty} {o : Except Abort Value × State} (h : CallOut W s τ o)
    (hsub : sub τ τ' = true) : CallOut W s τ' o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | v
  · cases e <;> exact h
  · obtain ⟨W', hst, hv, hvv⟩ := h
    exact ⟨W', hst, hv.of_subtype hsub, hvv⟩

end steps

/-- Calls of closure objects of the fragment are safe with fuel `k`. -/
def ClosureCallSafe (k : Nat) : Prop :=
  ∀ {W s l F tps recv ps rest res σ thisV args}, StoreOK W s → LibraryOK W s → FragmentClosures s →
    W.objs l = some (.function F) → F = .fn tps recv ps rest res → σ.map (·.1) = tps → Closed σ →
    ValueHasType W thisV (recv.subst σ) → thisV.Valid s →
    ArgsHaveTypes W args (ps.map (·.subst σ)) (rest.map (·.subst σ)) → (∀ a ∈ args, a.Valid s) →
    CallOut W s (res.subst σ) (run (callFunction k (.object l) thisV args) s)

/-- Calls of typed function values are safe with fuel `k`. -/
def CallSafe (k : Nat) : Prop :=
  ∀ {W s f F tps recv ps rest res σ thisV args}, StoreOK W s → LibraryOK W s → FragmentClosures s →
    ValueHasType W f F → F = .fn tps recv ps rest res → σ.map (·.1) = tps → Closed σ →
    ValueHasType W thisV (recv.subst σ) → thisV.Valid s →
    ArgsHaveTypes W args (ps.map (·.subst σ)) (rest.map (·.subst σ)) → (∀ a ∈ args, a.Valid s) →
    CallOut W s (res.subst σ) (run (callFunction k f thisV args) s)

/-- A built-in function that calls typed function values back behaves as `F` says, when it is
called with fuel `k + 1`, as long as calls with fuel `k`, which it makes, are safe. -/
def BuiltinCallOK (name : String) (F : Ty) : Prop :=
  ∀ k, CallSafe k → ∀ {tps recv ps rest res σ}, F = .fn tps recv ps rest res → σ.map (·.1) = tps → Closed σ →
  ∀ {W s l o thisV args}, StoreOK W s → LibraryOK W s → FragmentClosures s → s.obj? l = some o →
    o.kind = .builtin name → ValueHasType W thisV (recv.subst σ) → thisV.Valid s →
    ArgsHaveTypes W args (ps.map (·.subst σ)) (rest.map (·.subst σ)) → (∀ a ∈ args, a.Valid s) →
    CallOut W s (res.subst σ) (run (callFunction (k + 1) (.object l) thisV args) s)

/-- A built-in's contract gives the outcome of its call. -/
theorem CallOutcome.callOut {W : StoreTy} {s : State} {τ : Ty} {o : Except Abort Value × State}
    (h : CallOutcome W s τ o) (hk : KeepsClosures s o) : CallOut W s τ o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | v
  · cases e with
    | throw v =>
      obtain ⟨W', hw, ⟨hno, hne⟩, hs', hp, hu, hvv⟩ := h
      exact ⟨W', ⟨hw, hs', hp, hu, hno, hne, ClosuresFrom.fragment hk⟩, hvv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hw, ⟨hno, hne⟩, hs', hp, hu, hv, hvv⟩ := h
    exact ⟨W', ⟨hw, hs', hp, hu, hno, hne, ClosuresFrom.fragment hk⟩, hv, hvv⟩

/-- Calls of typed function values are safe where calls of closures are: a value of a function
type is a closure or a built-in function of a subtype. -/
theorem callSafe_of {k : Nat} (hcl : ClosureCallSafe k) : CallSafe k := by
  intro W s f F tps recv ps rest res σ thisV args hs hl hfc hf hF hσ hcls ht htv ha hav
  subst hF
  obtain ⟨l, d, rfl, hd, hsub⟩ := hf
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  cases d with
  | record fs => simp [ObjTy.view, sub] at hsub
  | array t => simp [ObjTy.view, sub] at hsub
  | tuple ts => simp [ObjTy.view, sub] at hsub
  | function F' =>
    obtain ⟨tps', recv', ps', rest', res', rfl⟩ := hok.1
    simp only [ObjTy.view, sub, Bool.and_eq_true, beq_iff_eq] at hsub
    obtain ⟨⟨⟨rfl, hr⟩, hres⟩, hps⟩ := hsub
    exact (hcl hs hl hfc hd rfl hσ hcls (ht.of_subtype (sub_subst σ _ _ hr)) htv
      (ArgsHaveTypes.of_paramsSub _ _ _ _ _ (paramsSub_subst_of σ hps) ha) hav).mono
      (sub_subst σ _ _ hres)
  | builtin name F' =>
    obtain ⟨⟨tps', recv', ps', rest', res', rfl⟩, hk⟩ := hok
    simp only [ObjTy.view, sub, Bool.and_eq_true, beq_iff_eq] at hsub
    obtain ⟨⟨⟨rfl, hr⟩, hres⟩, hps⟩ := hsub
    obtain ⟨hout, hkeep⟩ := hl.builtins l name _ hd _ recv' ps' rest' res' σ rfl hσ W s k l o thisV
      args hs hl.toRealmOK ho hk (ht.of_subtype (sub_subst σ _ _ hr)) htv
      (ArgsHaveTypes.of_paramsSub _ _ _ _ _ (paramsSub_subst_of σ hps) ha) hav
    exact (hout.callOut hkeep).mono (sub_subst σ _ _ hres)
  | intrinsic name =>
    have hsub' : sub (ObjTy.intrinsic name).view (.fn tps recv ps rest res) = true := hsub
    simp only [ObjTy.view] at hsub'
    generalize hI : intrinsicTy name = I at hsub'
    have hIn : ∃ c, I = .intrinsic name c := ⟨_, by rw [← hI]; rfl⟩
    obtain ⟨c, rfl⟩ := hIn
    cases c with
    | none => simp [sub] at hsub'
    | some g =>
      have hg : sub g (.fn tps recv ps rest res) = true := by simpa only [sub] using hsub'
      have hb := hl.intrinsicCalls name g hI
      have hgfn : ∃ tps' recv' ps' rest' res', g = .fn tps' recv' ps' rest' res' := by
        simp only [intrinsicTy, Ty.intrinsic.injEq, true_and] at hI
        split at hI
        · cases hI; exact ⟨_, _, _, _, _, rfl⟩
        · cases hI
      obtain ⟨tps', recv', ps', rest', res', rfl⟩ := hgfn
      simp only [sub, Bool.and_eq_true, beq_iff_eq] at hg
      obtain ⟨⟨⟨rfl, hr⟩, hres⟩, hps⟩ := hg
      obtain ⟨hout, hkeep⟩ := hb _ recv' ps' rest' res' σ rfl hσ W s k l o thisV
        args hs hl.toRealmOK ho hok.1 (ht.of_subtype (sub_subst σ _ _ hr)) htv
        (ArgsHaveTypes.of_paramsSub _ _ _ _ _ (paramsSub_subst_of σ hps) ha) hav
      exact (hout.callOut hkeep).mono (sub_subst σ _ _ hres)

end JS.Types
