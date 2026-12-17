import JS.Types.Safety.ArrayLib

/-!
# Callback methods of arrays

`forEach`, `some`, `every`, `find`, `findIndex`, `filter` and `map` read the array's length once,
then call the callback with each element below it, its index and the array. The callback may run
any typed code, which keeps the array's elements typed and never shrinks it, so each element below
the length read is there when it is read. `filter` and `map` collect into a new array that no
typed code can reach until it is returned: the callbacks leave it unchanged, and it is typed once
complete.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)
open _root_.JS.JSString (ofString)

/-! ## Calls from one state -/

section calls

variable {W W₁ W₂ : StoreTy} {s s₁ s₂ : State}

theorem CallStep.refl (hs : StoreOK W s) : CallStep W s W s :=
  CallStep.of_step (Step.refl hs s.globalEnv { calls := true } []) (by simp)

/-- Calls compose. -/
theorem CallStep.trans (hs : StoreOK W s) (henv : ∃ e, s.env? s.globalEnv = some e)
    (h₁ : CallStep W s W₁ s₁) (h₂ : CallStep W₁ s₁ W₂ s₂) : CallStep W s W₂ s₂ :=
  CallStep.of_step (Step.trans hs henv (h₁.step s.globalEnv (sm := { calls := true }) rfl [])
    (h₂.step s.globalEnv (sm := { calls := true }) rfl [])) (by simp)

theorem CallStep.trans' (h₁ : CallStep W s W₁ s₁) (hs : StoreOK W s) (hl : LibraryOK W s)
    (h₂ : CallStep W₁ s₁ W₂ s₂) : CallStep W s W₂ s₂ := by
  obtain ⟨_, e, he, _⟩ := hs.envs _ _ hl.globalTy
  exact CallStep.trans hs ⟨e, he⟩ h₁ h₂

/-- A step that only allocates is a call. -/
theorem CallStep.grows (hs : StoreOK W s) (hg : Grows s s₁) (hc : Logic.CellsWF s₁) (hcl : ClosuresFrom s s₁)
    (hm : s₁.modules = s.modules) : CallStep W s W s₁ :=
  CallStep.of_step (hg.step hs hc hcl s.globalEnv { calls := true } [] hm) (by simp)

/-- A write to an object allocated since a call began, which the store typing does not type,
keeps the call typed. -/
theorem CallStep.setFresh (h : CallStep W s W₁ s₁) (hl : LibraryOK W₁ s₁) {r : Loc} {o o' : Obj}
    (hr : s.objs.size ≤ r) (hW : W₁.objs r = none) (ho : s₁.obj? r = some o)
    (hk : KindGrows o.kind o'.kind) (hb : ∀ b, o.kind ≠ .builtin b) (hord : o.kind ≠ .ordinary)
    (hc : ∀ c, o'.kind ≠ .closure c)
    (hwf : Logic.ObjWF s₁ r o') (hlib : r ∉ libraryObjects s₁) :
    CallStep W s W₁ { s₁ with objs := s₁.objs.set! r o' } ∧
      LibraryOK W₁ { s₁ with objs := s₁.objs.set! r o' } := by
  have hne : s₁.intrinsics.objectPrototype ≠ r := fun he => hlib (he ▸ by simp [libraryObjects])
  have hst : StoreOK W₁ { s₁ with objs := s₁.objs.set! r o' } :=
    setObj_storeOK ho hk h.ok hl.toRealmOK hne (fun d hd => by rw [hW] at hd; cases hd) hwf
  have hold : ∀ l, s.obj? l ≠ none → ({ s₁ with objs := s₁.objs.set! r o' } : State).obj? l = s₁.obj? l := by
    intro l hl
    have : l < s.objs.size := by
      cases h' : s.obj? l with
      | none => exact absurd h' hl
      | some _ => exact obj?_lt h'
    exact setObj_obj?_ne (s := s₁) (l := r) (o' := o') (fun he => by
      have h2 := Nat.lt_of_lt_of_le this hr
      rw [he] at h2
      exact Nat.lt_irrefl _ h2)
  refine ⟨⟨h.ext, hst, ?_, fun l bs x t e e' hw hm hx he he' => h.unshared l bs x t e e' hw hm hx he he',
    h.newObjs, h.newEnvs, fun hf => ?_⟩, hl.setObj_other ho hb hord hlib⟩
  · have hp := h.preserves
    refine ⟨by simpa using hp.objs_size, hp.envs_size, hp.envs, fun l o₀ ho₀ => ?_, fun l len w hlen => ?_,
      hp.intrinsics, hp.globalEnv, hp.indirect, hp.modules⟩
    · rcases hp.objs l o₀ ho₀ with h' | h'
      · exact .inl h'
      · exact .inr (by rw [hold l (by rw [ho₀]; simp)]; exact h')
    · obtain ⟨len', w', h', hle⟩ := hp.lengths l len w hlen
      refine ⟨len', w', ?_, hle⟩
      rw [hold l (by intro hn; simp [hn] at hlen)]
      exact h'
  · intro l₂ o₂ c₂ ho₂ hk₂
    by_cases hl : l₂ = r
    · subst hl
      rw [setObj_obj?_eq ho] at ho₂
      cases ho₂
      exact absurd hk₂ (hc c₂)
    · rw [setObj_obj?_ne hl] at ho₂
      exact h.closures hf l₂ o₂ c₂ ho₂ hk₂

/-- The global environment record exists. -/
theorem LibraryOK.globalEnv_exists (hs : StoreOK W s) (hl : LibraryOK W s) : ∃ e, s.env? s.globalEnv = some e := by
  obtain ⟨_, e, he, _⟩ := hs.envs _ _ hl.globalTy
  exact ⟨e, he⟩

theorem LibraryOK.call (hl : LibraryOK W s) (h : CallStep W s W₁ s₁) : LibraryOK W₁ s₁ :=
  hl.step (h.step s.globalEnv (sm := { calls := true }) rfl [])

/-- An abrupt outcome of a call made later in a call is one of the call. -/
theorem CallOut.error_after {τ τ' : Ty} {e : Abort} (hs : StoreOK W s) (hl : LibraryOK W s)
    (h : CallStep W s W₁ s₁) (h' : CallOut W₁ s₁ τ' (.error e, s₂)) : CallOut W s τ (.error e, s₂) := by
  cases e with
  | throw v => obtain ⟨W₂, h₂, hv⟩ := h'; exact ⟨W₂, h.trans' hs hl h₂, hv⟩
  | outOfFuel => trivial
  | limit _ => trivial
  | unsupported => exact h'.elim

/-- The library's objects precede any allocation. -/
theorem RealmOK.libraryObjects_lt (hr : RealmOK W s) {l : Loc} (hl : l ∈ libraryObjects s) : l < s.objs.size := by
  simp only [libraryObjects, List.mem_cons, List.not_mem_nil, or_false] at hl
  obtain ⟨o₁, h₁, _⟩ := hr.objectProto
  obtain ⟨o₂, h₂, _⟩ := hr.arrayProto
  obtain ⟨o₃, h₃, _⟩ := hr.stringProto
  obtain ⟨o₄, h₄, _⟩ := hr.arrayIterProto
  obtain ⟨o₅, h₅, _⟩ := hr.iterProto
  obtain ⟨o₆, h₆, _⟩ := hr.stringIterProto
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact obj?_lt h₁ | exact obj?_lt h₂ | exact obj?_lt h₃ | exact obj?_lt h₄ | exact obj?_lt h₅
    | exact obj?_lt h₆

/-- An array prefix of valid values whose prototype is older is well-formed. -/
theorem arrayPrefix_wf {r p n : Nat} {vals : List Value} (hp : p < r) (hn : n ≤ 2^32 - 1)
    (hv : ∀ v ∈ vals, v.Valid s) : Logic.ObjWF s r (Logic.arrayPrefix p n vals) := by
  refine ⟨fun q hq => ?_, fun kp hkp => ?_, hn⟩
  · simp only [Logic.arrayPrefix, Option.some.injEq] at hq; subst hq; exact hp
  · obtain ⟨i, hi, _, hkp'⟩ := mem_denseProps_inv (k := kp.1) (p := kp.2) hkp
    rw [hkp']
    exact hv _ (List.getElem_mem hi)

/-- Typing an object allocated since a call began, which agrees with its storage type, keeps the
call typed. -/
theorem CallStep.typeFresh (h : CallStep W s W₁ s₁) {r : Loc} {o : Obj} {d : ObjTy}
    (hr : s.objs.size ≤ r) (hW : W₁.objs r = none) (ho : s₁.obj? r = some o) (hb : ∀ name F, d ≠ .builtin name F)
    (hok : ObjOK (W₁.withObj r d) s₁ o d) : CallStep W s (W₁.withObj r d) s₁ := by
  have hext := StoreTy.withObj_ext (d := d) hW
  refine ⟨h.ext.trans hext, ?_, h.preserves, h.unshared, fun l d' hd' hl => ?_, fun l bs hb' hl => ?_, h.closures⟩
  · have hs := h.ok
    refine ⟨fun l d' hd' => ?_, fun l bs hb' => ?_, hs.cells, hs.imports_of_envs hext (fun _ => rfl) rfl⟩
    · simp only [StoreTy.withObj] at hd'
      split at hd'
      · rename_i he; subst he; cases hd'; exact ⟨o, ho, hok⟩
      · obtain ⟨o', ho', hok'⟩ := hs.objs l d' hd'
        exact ⟨o', ho', hok'.withObj hW⟩
    · obtain ⟨hnd, e, he, hv⟩ := hs.envs l bs hb'
      refine ⟨hnd, e, he, fun x t hm => ?_⟩
      obtain ⟨b, hb'', hbv⟩ := hv x t hm
      exact ⟨b, hb'', fun v hv' => ValueHasType.mono hext _ (hbv v hv')⟩
  · simp only [StoreTy.withObj] at hd'
    split at hd'
    · rename_i he; subst he; cases hd'; exact ⟨hr, hb⟩
    · exact h.newObjs l d' hd' hl
  · exact h.newEnvs l bs hb' hl

end calls

/-! ## Loops -/

/-- A loop over a range followed by a continuation, from facts `I 0 init` on: each step either
continues with the facts at the next index or ends the loop, and the end of the range continues
with the facts at its end. Contracts of built-ins whose loops return early apply it to the goal;
restating the elaborated `do` body does not match it (`MProd` loop state, match auxiliaries). -/
theorem forIn_range_bind {β γ : Type} {n : Nat} {f : Nat → β → M (ForInStep β)} {k : β → M γ}
    {Q : Except Abort γ × State → Prop} (I : Nat → β → State → Prop)
    (hstep : ∀ i acc s, i < n → I i acc s →
      match run (f i acc) s with
      | (.ok (.yield b), s') => I (i + 1) b s'
      | (.ok (.done b), s') => Q (run (k b) s')
      | (.error e, s') => Q (.error e, s'))
    (hend : ∀ acc s, I n acc s → Q (run (k acc) s)) {init : β} {s : State} (hi : I 0 init s) :
    Q (run (forIn [:n] init f >>= k) s) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have : ∀ m a acc s, a + m = n → I a acc s → Q (run (forIn (List.range' a m) acc f >>= k) s) := by
    intro m
    induction m with
    | zero => intro a acc s ha hi; simp only [Nat.add_zero] at ha; subst ha; simpa using hend acc s hi
    | succ m ih =>
      intro a acc s ha hi
      rw [List.range'_succ, List.forIn_cons, bind_assoc, run_bind]
      have hs := hstep a acc s (by omega) hi
      revert hs
      rcases run (f a acc) s with ⟨r, s'⟩
      rcases r with e | b
      · exact id
      · cases b with
        | done b => intro hq; simpa [run_bind, run_pure] using hq
        | yield b => intro hb; simpa only [] using ih (a + 1) b s' (by omega) hb
  exact this n 0 init s (by omega) hi

/-! ## One element -/

section element

variable {W W' : StoreTy} {s s' : State}

/-- A value of a function type is callable. -/
theorem ValueHasType.run_isCallable {v : Value} {a : List String} {r : Ty} {ps : List Ty} {rest : Option Ty}
    {res : Ty} (hs : StoreOK W s) (hv : ValueHasType W v (.fn a r ps rest res)) :
    run (isCallable v) s = (.ok true, s) := by
  obtain ⟨l, d, rfl, hd, hview⟩ := hv
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  have hk : (∃ c, o.kind = .closure c) ∨ ∃ b, o.kind = .builtin b := by
    cases d with
    | record _ | array _ | tuple _ => simp [ObjTy.view, sub] at hview
    | function F =>
      have := hok.2
      split at this
      · rename_i c hc; exact .inl ⟨c, hc⟩
      · exact this.elim
    | builtin b F => exact .inr ⟨b, hok.2⟩
    | intrinsic b => exact .inr ⟨b, hok.1⟩
  rcases hk with ⟨c, hc⟩ | ⟨b, hb⟩
  · simp [isCallable, run_bind, run_getObj ho, hc]
  · simp [isCallable, run_bind, run_getObj ho, hb]

/-- At index `i` below the length an array had when a call began, a later state of the call has
an element of the array's element type, and calling a callback with it, its index and the array is
a typed call. -/
theorem element_call {k : Nat} (hcs : CallSafe k) {O : Loc} {len i : Nat} {w : Bool} {tt rt : Ty}
    {cbv thisArg : Value} (h : CallStep W s W' s') (hl : LibraryOK W' s') (hf : FragmentClosures s')
    (hO : ValueHasType W (.object O) (.array tt true)) (hlen : (s.obj? O).map (·.kind) = some (.array len w))
    (hi : i < len) (hcb : ValueHasType W cbv (elemCallback tt rt)) (hthis : thisArg.Valid s) :
    ∃ v, run (Builtins.Array.hasIndex O i) s' = (.ok true, s') ∧
      run (Builtins.Array.getIndex (callFunction k) O i) s' = (.ok v, s') ∧ ValueHasType W' v tt ∧
      v.Valid s' ∧ CallOut W' s' rt
        (run (callValue (callFunction k) cbv thisArg [v, Builtins.Array.num i, .object O]) s') := by
  have hs' := h.ok
  have hO' := ValueHasType.mono h.ext _ hO
  obtain ⟨l, hl', hview⟩ := ValueHasType.arrayView (σ := []) hs' (by simpa using hO')
  cases hl'
  rw [Ty.subst_nil] at hview
  obtain ⟨o, len', w', ho, hk, hlt, _⟩ := hview.obj
  obtain ⟨len'', w'', hlen', hle⟩ := h.preserves.lengths O len w hlen
  rw [ho] at hlen'
  simp only [Option.map_some, Option.some.injEq, hk, ObjKind.array.injEq] at hlen'
  obtain ⟨rfl, rfl⟩ := hlen'
  have hi' : i < len' := by omega
  obtain ⟨v, hfind, hvt⟩ := hview.element ho hk hi'
  have hget : Logic.getPropP s' O (.ofNat i) = some v := by unfold Logic.getPropP; rw [hfind]; rfl
  have hvv : v.Valid s' := by
    have hne : PropertyKey.ofNat i ≠ .string lengthKey := Logic.PropertyKey.ofNat_ne_lengthKey (by omega)
    obtain ⟨o₂, len₂, w₂, ho₂, hk₂, _, hel, _⟩ := hview.obj
    rw [ho] at ho₂; cases ho₂
    rw [hk] at hk₂; cases hk₂
    obtain ⟨v', hv', _⟩ := hel i hi'
    have : Logic.findPropertyP s' O (.ofNat i) = some (some (.data v' true true true)) :=
      Logic.findPropertyP_own ho (by simp [Obj.ownProperty?, hk, hne, hv'])
    rw [hfind] at this
    cases this
    exact (hs'.cells.objs O o ho).props (.ofNat i, .data v true true true) (lookup_mem_beq hv')
  refine ⟨v, hview.hasIndex ho hk hi', Logic.run_getProp hget, hvt, hvv, ?_⟩
  have hcb' := ValueHasType.mono h.ext _ hcb
  simp only [callValue, run_bind, hcb'.run_isCallable hs']
  have := hcs (W := W') (s := s') (f := cbv) (σ := []) (thisV := thisArg)
    (args := [v, Builtins.Array.num i, .object O]) hs' hl hf hcb' rfl rfl (by simp [Closed])
    (by simp [ValueHasType]) (Value.Valid.mono h.preserves.objs_size hthis)
    (by
      simp only [List.map_cons, List.map_nil, Ty.subst_nil, Option.map_none]
      refine ⟨hvt, ⟨_, rfl, Number.isNatValued_ofNat (by omega)⟩, hO', fun p hp => by simp at hp⟩)
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hvv
      · trivial
      · exact obj?_lt ho)
  simpa using this

end element

/-! ## The contracts -/

theorem elemCallback_subst (σ : List (String × Ty)) (t r : Ty) :
    (elemCallback t r).subst σ = elemCallback (t.subst σ) (r.subst σ) := by
  simp [elemCallback, Ty.under_nil]

/-- What a callback method finds before its loop: the array, its length, and a callable callback
and its receiver, valid. -/
theorem callback_setup {W : StoreTy} {s : State} {σ : List (String × Ty)} {t r : Ty} {thisV : Value}
    {args : List Value} {call : CallFn} (hs : StoreOK W s)
    (hthis : ValueHasType W thisV ((Ty.array t true).subst σ))
    (hargs : ArgsHaveTypes W args [(elemCallback t r).subst σ] none) (hav : ∀ a ∈ args, a.Valid s) :
    ∃ O len w, thisV = .object O ∧ (s.obj? O).map (·.kind) = some (.array len w) ∧ len < 2^32 ∧
      run (Builtins.Object.lengthOfArrayLike call O) s = (.ok len, s) ∧
      ValueHasType W (.object O) (.array (t.subst σ) true) ∧
      ValueHasType W (arg args 0) (elemCallback (t.subst σ) (r.subst σ)) ∧
      run (isCallable (arg args 0)) s = (.ok true, s) ∧ (arg args 1).Valid s := by
  obtain ⟨O, rfl, hview⟩ := ValueHasType.arrayView hs hthis
  obtain ⟨o, len, w, ho, hk, hlt, _⟩ := hview.obj
  rw [elemCallback_subst] at hargs
  have hcb : ValueHasType W (arg args 0) (elemCallback (t.subst σ) (r.subst σ)) := by
    cases args with
    | nil =>
      have := hargs _ (List.mem_singleton_self _)
      simp only [elemCallback, ValueHasType] at this
      obtain ⟨_, _, h, _⟩ := this
      cases h
    | cons a _ => exact hargs.1
  refine ⟨O, len, w, rfl, by simp [ho, hk], hlt, hview.length ho hk call, by rw [Ty.subst_array] at hthis; exact hthis, hcb,
    hcb.run_isCallable hs, ?_⟩
  cases args with
  | nil => trivial
  | cons a as =>
    cases as with
    | nil => trivial
    | cons b _ => exact hav b (by simp)

set_option maxRecDepth 100000 in
theorem findBuiltin_callback {m : String} (h : m ∈ callbackMethodNames) :
    findBuiltin ("Array.prototype." ++ m) =
      some { name := "Array.prototype." ++ m, call := fun _ => Builtins.Array.iterate m } := by
  simp only [callbackMethodNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The callback methods satisfy their contracts. -/
theorem builtinCallOK_callback {t : Ty} {m : String} {F : Ty} (h : arrayCallbackMethod t m = some F) :
    BuiltinCallOK ("Array.prototype." ++ m) F := by
  intro k hcs tps recv ps rest res σ hF hσ hcl W s l o thisV args hs hl hfc ho hk hthis htv hargs hav
  rw [run_callFunction_builtin ho hk (findBuiltin_callback (arrayCallbackMethod_name h))]
  unfold arrayCallbackMethod at h
  split at h <;> cases h <;> simp only [Ty.fn.injEq] at hF <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  all_goals first
    | (obtain rfl := typed_fn_nil hσ
       obtain ⟨O, len, w, rfl, hlen, hlt, hlenrun, hO, hcb, hcall, hthisArg⟩ :=
         callback_setup (call := callFunction k) hs hthis (by simpa using hargs) hav
       simp only [Builtins.Array.iterate, Builtins.Object.toObject, run_bind, run_pure, hlenrun, hcall, ↓reduceIte]
       simp (config := { decide := true }) only [String.reduceBEq, Bool.false_or, Bool.or_false, Bool.true_and,
         Bool.false_and, Bool.false_eq_true, Bool.true_or, ↓reduceIte, List.contains_cons, List.contains_nil,
         pure_bind, Ty.subst_nil]
       refine forIn_range_bind (I := fun _ acc s' => acc.1 = none ∧ ∃ W', CallStep W s W' s' ∧
         LibraryOK W' s' ∧ FragmentClosures s') ?_ ?_ ⟨rfl, W, CallStep.refl hs, hl, hfc⟩
       · rintro i ⟨acc₁, acc₂⟩ s' hi ⟨hacc, W', hst, hl', hf'⟩
         obtain ⟨v, hhas, hget, hvt, hvv, hco⟩ := element_call hcs hst hl' hf' hO hlen hi hcb hthisArg
         simp only [run_bind, hhas, hget, ↓reduceIte]
         generalize run (callValue (callFunction k) (arg args 0) (arg args 1)
           [v, Builtins.Array.num i, .object O]) s' = r at hco ⊢
         rcases r with ⟨r, s''⟩
         rcases r with e | mapped
         · exact hco.error_after hs hl hst
         · obtain ⟨W'', hst', hmt, hmv⟩ := hco
           have hW := hst.trans' hs hl hst'
           cases hb : toBoolean mapped <;>
             simp only [hb, Bool.false_eq_true, ↓reduceIte, run_pure, Bool.not_true, Bool.not_false] <;>
             first
             | exact ⟨by simp, W'', hW, hl'.call hst', hst'.closures hf'⟩
             | exact ⟨W'', hW, by simp [ValueHasType, Builtins.Array.num], trivial⟩
             | exact ⟨W'', hW, by simp only [ValueHasType, AnyHasType]; exact .inl (ValueHasType.mono hst'.ext _ (by simpa using hvt)),
                 Value.Valid.mono hst'.preserves.objs_size hvv⟩
       · rintro ⟨acc₁, acc₂⟩ s' ⟨hacc, W', hst, _, _⟩
         subst hacc
         simp only [run_pure]
         exact ⟨W', hst, by simp [ValueHasType, AnyHasType], trivial⟩
       done)
    | skip
  case h_6.refl =>
    obtain rfl := typed_fn_nil hσ
    obtain ⟨O, len, w, rfl, hlen, hlt, hlenrun, hO, hcb, hcall, hthisArg⟩ :=
      callback_setup (call := callFunction k) hs hthis (by simpa using hargs) hav
    simp only [Builtins.Array.iterate, Builtins.Object.toObject, run_bind, run_pure, hlenrun, hcall, ↓reduceIte]
    simp (config := { decide := true }) only [String.reduceBEq, Bool.false_or, Bool.or_false,
      ↓reduceIte, List.contains_cons, List.contains_nil, Ty.subst_nil]
    obtain ⟨_, hrO, hview⟩ := ValueHasType.arrayView (σ := []) hs (by simpa using hO)
    cases hrO
    rw [Ty.subst_nil] at hview
    have hr := hl.toRealmOK
    cases k with
    | zero => rw [run_bind, run_speciesCreate_zero hs hr hview 0]; trivial
    | succ k =>
    rw [run_bind, run_speciesCreate_view hs hr hview (by omega) k]
    dsimp only
    have hap : s.intrinsics.arrayPrototype < s.objs.size := hr.arrayPrototype_lt
    have hlib : ∀ s₂ : State, s₂.intrinsics = s.intrinsics → s.objs.size ∉ libraryObjects s₂ := by
      intro s₂ hi hR
      have : libraryObjects s₂ = libraryObjects s := by simp [libraryObjects, hi]
      rw [this] at hR
      exact Nat.lt_irrefl _ (hr.libraryObjects_lt hR)
    have hg := Grows.push s (Logic.arrayPrefix s.intrinsics.arrayPrototype 0 [])
    have hcl₁ := ClosuresFrom.push s (Logic.arrayPrefix s.intrinsics.arrayPrototype 0 []) (by simp [Logic.arrayPrefix])
    have hst₁ : CallStep W s W { s with objs := s.objs.push (Logic.arrayPrefix s.intrinsics.arrayPrototype 0 []) } :=
      CallStep.grows hs hg (hs.cells.pushObj (arrayPrefix_wf hap (by omega) (by simp))) hcl₁ rfl
    refine forIn_range_bind (I := fun i acc s' => acc.1 = none ∧ ∃ W' vals, CallStep W s W' s' ∧
      s'.obj? s.objs.size = some (Logic.arrayPrefix s.intrinsics.arrayPrototype acc.2 vals) ∧ vals.length = acc.2 ∧ acc.2 ≤ i ∧
      W'.objs s.objs.size = none ∧ ∀ v ∈ vals, ValueHasType W' v t ∧ v.Valid s') ?_ ?_
      ⟨rfl, W, [], hst₁, by simp [State.obj?], rfl, Nat.le_refl _, hs.objs_none, by simp⟩
    · rintro i ⟨acc₁, acc₂⟩ s' hi ⟨hacc, W', vals, hst, hR, hvl, hle, hWR, hvals⟩
      simp only at hacc hR hvl hle ⊢
      subst hacc hvl
      obtain ⟨v, hhas, hget, hvt, hvv, hco⟩ :=
        element_call hcs hst (hl.call hst) (hst.closures hfc) hO hlen hi hcb hthisArg
      simp only [run_bind, hhas, hget, ↓reduceIte]
      generalize run (callValue (callFunction (k + 1)) (arg args 0) (arg args 1)
        [v, Builtins.Array.num i, .object O]) s' = r at hco ⊢
      rcases r with ⟨r, s''⟩
      rcases r with e | mapped
      · exact hco.error_after hs hl hst
      · obtain ⟨W'', hst', hmt, hmv⟩ := hco
        have hW := hst.trans' hs hl hst'
        have hR'' : s''.obj? s.objs.size = some (Logic.arrayPrefix s.intrinsics.arrayPrototype vals.length vals) := by
          rcases hst'.preserves.objs s.objs.size _ hR with ⟨d, hd, _⟩ | h'
          · rw [hWR] at hd; cases hd
          · exact h'
        have hWR'' : W''.objs s.objs.size = none := by
          cases hd : W''.objs s.objs.size with
          | none => rfl
          | some d => exact absurd (hst'.newObjs s.objs.size d hd hWR).1 (Nat.not_le.mpr (obj?_lt hR))
        have hvals'' : ∀ x ∈ vals, ValueHasType W'' x t ∧ x.Valid s'' := fun x hx =>
          ⟨ValueHasType.mono hst'.ext _ (hvals x hx).1, Value.Valid.mono hst'.preserves.objs_size (hvals x hx).2⟩
        cases hb : toBoolean mapped
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, run_pure]
          exact ⟨by simp, W'', vals, hW, hR'', rfl, by omega, hWR'', hvals''⟩
        · have hcr := Logic.run_createDataProperty_next (call := callFunction (k + 1)) (v := v) hR''
            (by omega)
          rw [show max vals.length (vals.length + 1) = vals.length + 1 by omega] at hcr
          simp only [hb, ↓reduceIte, run_bind, Builtins.Array.createIndex, createDataPropertyOrThrow]
          rw [hcr]
          simp only [↓reduceIte, run_pure]
          have hvv'' : v.Valid s'' := Value.Valid.mono hst'.preserves.objs_size hvv
          obtain ⟨hst₃, _⟩ := hW.setFresh (hl.call hW) (Nat.le_refl _) hWR'' hR''
            (o' := Logic.arrayPrefix s.intrinsics.arrayPrototype (vals.length + 1) (vals ++ [v]))
            (.inr (.inl ⟨_, _, true, rfl, rfl, by omega⟩)) (by simp [Logic.arrayPrefix])
            (by simp [Logic.arrayPrefix]) (by simp [Logic.arrayPrefix])
            (arrayPrefix_wf (by omega) (by omega) (by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact (hvals'' x hx).2
              · simp at hx; subst hx; exact hvv''))
            (hlib _ (hW.preserves.intrinsics))
          refine ⟨by simp, W'', vals ++ [v], hst₃, setObj_obj?_eq hR'', by simp, by omega, hWR'', ?_⟩
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact ⟨(hvals'' x hx).1, Value.Valid.mono (by simp) (hvals'' x hx).2⟩
          · simp at hx; subst hx
            exact ⟨ValueHasType.mono hst'.ext _ (by simpa using hvt), Value.Valid.mono (by simp) hvv''⟩
    · rintro ⟨acc₁, acc₂⟩ s' ⟨hacc, W', vals, hst, hR, hvl, hle, hWR, hvals⟩
      simp only at hacc hR hvl
      subst hacc hvl
      simp only [run_pure]
      have hint : s'.intrinsics = s.intrinsics := hst.preserves.intrinsics
      have hok : ObjOK (W'.withObj s.objs.size (.array t)) s' (Logic.arrayPrefix s.intrinsics.arrayPrototype vals.length vals) (.array t) := by
        have := ObjOK.dense_array (W := W'.withObj s.objs.size (.array t)) (s := s') (t := t) (vals := vals) (by omega)
          (fun x hx => ValueHasType.mono (StoreTy.withObj_ext hWR) _ (hvals x hx).1)
        simpa [Logic.denseArray, hint] using this
      refine ⟨W'.withObj s.objs.size (.array t), hst.typeFresh (Nat.le_refl _) hWR hR (by simp) hok,
        ⟨s.objs.size, .array t, rfl, by simp [StoreTy.withObj], sub_refl _⟩, obj?_lt hR⟩
  case h_7.refl =>
    obtain ⟨O, len, w, rfl, hlen, hlt, hlenrun, hO, hcb, hcall, hthisArg⟩ :=
      callback_setup (call := callFunction k) hs hthis (by simpa using hargs) hav
    simp only [Builtins.Array.iterate, Builtins.Object.toObject, run_bind, run_pure, hlenrun, hcall, ↓reduceIte]
    simp (config := { decide := true }) only [String.reduceBEq, Bool.false_or, Bool.or_false,
      ↓reduceIte, List.contains_cons, List.contains_nil]
    rw [Ty.subst_array]
    generalize (Ty.var mapVar).subst σ = U at hcb ⊢
    obtain ⟨_, hrO, hview⟩ := ValueHasType.arrayView (σ := []) hs (by simpa using hO)
    cases hrO
    rw [Ty.subst_nil] at hview
    have hr := hl.toRealmOK
    cases k with
    | zero => rw [run_bind, run_speciesCreate_zero hs hr hview len]; trivial
    | succ k =>
    rw [run_bind, run_speciesCreate_view hs hr hview (by omega) k]
    dsimp only
    have hap : s.intrinsics.arrayPrototype < s.objs.size := hr.arrayPrototype_lt
    have hlib : ∀ s₂ : State, s₂.intrinsics = s.intrinsics → s.objs.size ∉ libraryObjects s₂ := by
      intro s₂ hi hR
      have : libraryObjects s₂ = libraryObjects s := by simp [libraryObjects, hi]
      rw [this] at hR
      exact Nat.lt_irrefl _ (hr.libraryObjects_lt hR)
    have hg := Grows.push s (Logic.arrayPrefix s.intrinsics.arrayPrototype len [])
    have hcl₁ := ClosuresFrom.push s (Logic.arrayPrefix s.intrinsics.arrayPrototype len [])
      (by simp [Logic.arrayPrefix])
    have hst₁ : CallStep W s W { s with objs := s.objs.push (Logic.arrayPrefix s.intrinsics.arrayPrototype len []) } :=
      CallStep.grows hs hg (hs.cells.pushObj (arrayPrefix_wf hap (by omega) (by simp))) hcl₁ rfl
    refine forIn_range_bind (I := fun i acc s' => acc.1 = none ∧ ∃ W' vals, CallStep W s W' s' ∧
      s'.obj? s.objs.size = some (Logic.arrayPrefix s.intrinsics.arrayPrototype len vals) ∧ vals.length = i ∧
      W'.objs s.objs.size = none ∧ ∀ v ∈ vals, ValueHasType W' v U ∧ v.Valid s') ?_ ?_
      ⟨rfl, W, [], hst₁, by simp [State.obj?], rfl, hs.objs_none, by simp⟩
    · rintro i ⟨acc₁, acc₂⟩ s' hi ⟨hacc, W', vals, hst, hR, hvl, hWR, hvals⟩
      simp only at hacc
      subst hacc hvl
      obtain ⟨v, hhas, hget, hvt, hvv, hco⟩ :=
        element_call hcs hst (hl.call hst) (hst.closures hfc) hO hlen hi hcb hthisArg
      simp only [run_bind, hhas, hget, ↓reduceIte]
      generalize run (callValue (callFunction (k + 1)) (arg args 0) (arg args 1)
        [v, Builtins.Array.num vals.length, .object O]) s' = r at hco ⊢
      rcases r with ⟨r, s''⟩
      rcases r with e | mapped
      · exact hco.error_after hs hl hst
      · obtain ⟨W'', hst', hmt, hmv⟩ := hco
        have hW := hst.trans' hs hl hst'
        have hR'' : s''.obj? s.objs.size = some (Logic.arrayPrefix s.intrinsics.arrayPrototype len vals) := by
          rcases hst'.preserves.objs s.objs.size _ hR with ⟨d, hd, _⟩ | h'
          · rw [hWR] at hd; cases hd
          · exact h'
        have hWR'' : W''.objs s.objs.size = none := by
          cases hd : W''.objs s.objs.size with
          | none => rfl
          | some d => exact absurd (hst'.newObjs _ d hd hWR).1 (Nat.not_le.mpr (obj?_lt hR))
        have hvals'' : ∀ x ∈ vals, ValueHasType W'' x U ∧ x.Valid s'' := fun x hx =>
          ⟨ValueHasType.mono hst'.ext _ (hvals x hx).1, Value.Valid.mono hst'.preserves.objs_size (hvals x hx).2⟩
        have hcr := Logic.run_createDataProperty_next (call := callFunction (k + 1)) (v := mapped) hR''
          (by omega)
        rw [show max len (vals.length + 1) = len by omega] at hcr
        simp only [Builtins.Array.createIndex, createDataPropertyOrThrow, run_bind]
        rw [hcr]
        simp only [↓reduceIte, run_pure]
        obtain ⟨hst₃, _⟩ := hW.setFresh (hl.call hW) (Nat.le_refl _) hWR'' hR''
          (o' := Logic.arrayPrefix s.intrinsics.arrayPrototype len (vals ++ [mapped]))
          (.inl (by simp [Logic.arrayPrefix])) (by simp [Logic.arrayPrefix]) (by simp [Logic.arrayPrefix])
          (by simp [Logic.arrayPrefix])
          (arrayPrefix_wf (by omega) (by omega) (by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact (hvals'' x hx).2
            · simp at hx; subst hx; exact hmv))
          (hlib _ (hW.preserves.intrinsics))
        refine ⟨by simp, W'', vals ++ [mapped], hst₃, setObj_obj?_eq hR'', by simp, hWR'', ?_⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨(hvals'' x hx).1, Value.Valid.mono (by simp) (hvals'' x hx).2⟩
        · simp at hx; subst hx
          exact ⟨by simpa using hmt, Value.Valid.mono (by simp) hmv⟩
    · rintro ⟨acc₁, acc₂⟩ s' ⟨hacc, W', vals, hst, hR, hvl, hWR, hvals⟩
      simp only at hacc
      subst hacc
      simp only [run_pure]
      have hint : s'.intrinsics = s.intrinsics := hst.preserves.intrinsics
      have hok : ObjOK (W'.withObj s.objs.size (.array U)) s'
          (Logic.arrayPrefix s.intrinsics.arrayPrototype len vals) (.array U) := by
        have := ObjOK.dense_array (W := W'.withObj s.objs.size (.array U)) (s := s') (t := U) (vals := vals)
          (by omega) (fun x hx => ValueHasType.mono (StoreTy.withObj_ext hWR) _ (hvals x hx).1)
        rw [← hvl]
        simpa [Logic.denseArray, hint] using this
      refine ⟨W'.withObj s.objs.size (.array U), hst.typeFresh (Nat.le_refl _) hWR hR (by simp) hok,
        ⟨s.objs.size, .array U, rfl, by simp [StoreTy.withObj], sub_refl _⟩, obj?_lt hR⟩

end JS.Types
