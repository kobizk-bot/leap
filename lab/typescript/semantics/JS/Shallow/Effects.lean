import JS.Shallow.Swap

/-!
# Expressions with effects and calls

`SimE Δ scs e m`: the deep expression `e`, which may call functions, evaluates to the encoding of
the value of the shallow computation `m`, in a state that the scopes represent with `m`'s final
shallow state. Pure expressions are such expressions (`simE_pure`); a call of a function bound
in the module (`simE_call`) is one when the callee's call, from the represented state, returns
that value and changes only the arrays passed to it (`RepL.afterCall`); a binary operator with a
pure left operand and a conditional with a pure test compose them.

The statement lemmas `effE_assign`, `simE_decl`, `simE_return` and `sim_exprE` use them where
`eff_assign`, `sim_decl`, `sim_return` and `sim_expr` use pure expressions.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section effects

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- An expression with effects simulates a shallow computation of a value and a state. -/
def SimE {α : Type} [Enc α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (m : σ → Option (α × σ)) : Prop :=
  ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') →
    Total (evalExpr · E e) ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s' st',
      fun _ _ => False⟩ st

theorem simE_pure {α : Type} [Enc α] {e : Expr} {f : σ → Option α} (h : SimPure Δ scs e f) :
    SimE Δ scs e (fun s => (f s).map fun a => (a, s)) := by
  intro L E es s st a s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a', ha, rfl, rfl⟩ := hm
  obtain ⟨ev, ok⟩ := h L E es s st a' hr ha
  exact Total.of_converges (evalP_converges e ev) ⟨rfl, ok, hr⟩

/-- `l op r` with `l` without effects. -/
theorem simE_binary {α β γ : Type} [Enc α] [Enc β] [Enc γ] {op : BinaryOp} {l r : Expr}
    {fl : σ → Option α} {mr : σ → Option (β × σ)} (hop : op ≠ .instanceof ∧ op ≠ .in)
    (hl : SimPure Δ scs l fl) (hr : SimE Δ scs r mr) (g : α → β → Option γ)
    (hg : ∀ a b c, Enc.ok a → Enc.ok b → g a b = some c →
      binaryP op (Enc.enc a) (Enc.enc b) = some (Enc.enc c) ∧ Enc.ok c) :
    SimE Δ scs (.binary op l r)
      (fun s => (fl s).bind fun a => (mr s).bind fun bs => (g a bs.1).map fun c => (c, bs.2)) := by
  intro L E es s st c s' hrep hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a, ha, ⟨b, s₁⟩, hb, c', hc, rfl, rfl⟩ := hm
  obtain ⟨el, oa⟩ := hl L E es s st a hrep ha
  refine evalExpr_binary hop (Total.of_converges (evalP_converges l el) ?_)
  refine Total.mono (hr L E es s st b s₁ hrep hb) (fun v st' ⟨hv, ob, hrep'⟩ => ?_) (fun _ _ h => h.elim)
  subst hv
  obtain ⟨h1, h2⟩ := hg a b c' oa ob hc
  exact ⟨_, h1, rfl, h2, hrep'⟩

/-- `l op r` with `r` without effects, evaluated after `l`. -/
theorem simE_binaryL {α β γ : Type} [Enc α] [Enc β] [Enc γ] {op : BinaryOp} {l r : Expr}
    {ml : σ → Option (α × σ)} {fr : σ → Option β} (hop : op ≠ .instanceof ∧ op ≠ .in)
    (hl : SimE Δ scs l ml) (hr : SimPure Δ scs r fr) (g : α → β → Option γ)
    (hg : ∀ a b c, Enc.ok a → Enc.ok b → g a b = some c →
      binaryP op (Enc.enc a) (Enc.enc b) = some (Enc.enc c) ∧ Enc.ok c) :
    SimE Δ scs (.binary op l r)
      (fun s => (ml s).bind fun p => (fr p.2).bind fun b => (g p.1 b).map fun c => (c, p.2)) := by
  intro L E es s st c s' hrep hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨a, s₁⟩, ha, b, hb, c', hc, rfl, rfl⟩ := hm
  refine evalExpr_binary hop (Total.mono (hl L E es s st a s₁ hrep ha) (fun v st₁ ⟨hv, oa, hrep₁⟩ => ?_)
    (fun _ _ h => h))
  subst hv
  obtain ⟨er, ob⟩ := hr L E es s₁ st₁ b hrep₁ hb
  obtain ⟨h1, h2⟩ := hg a b c' oa ob hc
  exact Total.of_converges (evalP_converges r er) ⟨_, h1, rfl, h2, hrep₁⟩

/-- `x op= e` as an expression: its value is the new value of `x`. -/
theorem simE_compound {α : Type} [Slotted α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hmut : sl.mutable = true) {op : BinaryOp} {e : Expr} {f : σ → Option α}
    (he : SimPure Δ scs (.binary op (.ident (VarNames.name sl.var)) e) f)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s) :
    SimE Δ scs (.assign (some op) (.ident (VarNames.name sl.var)) e) (fun s => (f s).map fun a => (a, upd s a)) := by
  intro L E es s st a s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a', ha, rfl, rfl⟩ := hm
  obtain ⟨ev, ok⟩ := he L E es s st a' hr ha
  simp only [evalP] at ev
  split at ev
  · cases ev
  · simp only [Option.bind_eq_some_iff] at ev
    obtain ⟨old, hold, v, hv, hb⟩ := ev
    obtain ⟨st', hrun, hr', -⟩ := hr.assign hsl hinit hmut (hother s a') (hrand s a')
      (by rw [hval]; exact Slotted.scalar a') (by rw [hval]; exact (Slotted.ok_iff a').2 ok)
    rw [hval, Slotted.enc_toS] at hrun
    exact total_compound_ident hold hv hb hrun ⟨rfl, ok, hr'⟩

theorem binaryP_iadd (a b c : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) (hc : iadd a b = some c) :
    binaryP .add (Enc.enc a) (Enc.enc b) = some (Enc.enc c) ∧ Enc.ok c := by
  simp only [iadd, safe] at hc; split at hc <;> cases hc
  rename_i hs
  exact ⟨by simp [binaryP, Enc.enc, Number.add_ofInt a b ha hb hs], hs⟩

/-- `c ? t : e` with `c` without effects. -/
theorem simE_cond {α : Type} [Enc α] {c t e : Expr} {fc : σ → Option Bool} {mt me : σ → Option (α × σ)}
    (hc : SimPure Δ scs c fc) (ht : SimE Δ scs t mt) (he : SimE Δ scs e me) :
    SimE Δ scs (.cond c t e) (fun s => (fc s).bind fun b => if b then mt s else me s) := by
  intro L E es s st a s' hrep hm
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨b, hb, hm⟩ := hm
  have ec := (hc L E es s st b hrep hb).1
  refine evalExpr_cond (Total.of_converges (evalP_converges c ec) ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm
    simp only [Enc.enc, toBoolean]
    exact he L E es s st a s' hrep hm
  · simp only [↓reduceIte] at hm
    simp only [Enc.enc, toBoolean]
    exact ht L E es s st a s' hrep hm

/-! ## Arguments and calls -/

/-- Arguments evaluate, left to right, to values satisfying `Q`, in a later world that keeps
every cell of the state. -/
def ArgsK (E : EnvLoc) (st : State) (args : List ArrayElem) (Q : List Value → State → Prop) : Prop :=
  Total (evalElems · E args) ⟨fun vals st' => World st' ∧ Extends st st' ∧ st'.host = st.host ∧
    ∃ vs, vals = vs.map some ∧ Q vs st', fun _ _ => False⟩ st

theorem argsK_nil {E : EnvLoc} {st : State} {Q : List Value → State → Prop} (hw : World st) (hq : Q [] st) :
    ArgsK E st [] Q :=
  evalElems_nil ⟨hw, Extends.refl st, rfl, [], rfl, hq⟩

/-- An argument without effects. -/
theorem argsK_pure {E : EnvLoc} {st : State} {e : Expr} {v : Value} {rest : List ArrayElem}
    {Q : List Value → State → Prop} (hv : evalP st E e = some v) (h : ArgsK E st rest fun vs => Q (v :: vs)) :
    ArgsK E st (.expr e :: rest) Q := by
  refine evalElems_expr (Total.of_converges (evalP_converges e hv) ?_)
  exact Total.mono h (fun vals st' ⟨hw, hx, hh, vs, hvs, hq⟩ => ⟨hw, hx, hh, v :: vs, by simp [hvs], hq⟩) (fun _ _ h => h)

/-- An argument whose evaluation allocates objects or calls functions that write nothing. -/
theorem argsK_eff {E : EnvLoc} {st : State} {e : Expr} {rest : List ArrayElem} {Q : List Value → State → Prop}
    (h : Total (evalExpr · E e) ⟨fun v st1 => World st1 ∧ Extends st st1 ∧ st1.host = st.host ∧
      ArgsK E st1 rest fun vs => Q (v :: vs), fun _ _ => False⟩ st) :
    ArgsK E st (.expr e :: rest) Q := by
  refine evalElems_expr (Total.mono h (fun v st1 ⟨_, hx1, hh1, hk⟩ => ?_) (fun _ _ h => h))
  exact Total.mono hk (fun vals st' ⟨hw, hx, hh, vs, hvs, hq⟩ => ⟨hw, hx1.trans hx, hh.trans hh1, v :: vs, by simp [hvs], hq⟩)
    (fun _ _ h => h)

theorem ArgsK.mono {E : EnvLoc} {st : State} {args : List ArrayElem} {Q Q' : List Value → State → Prop}
    (h : ArgsK E st args Q) (hq : ∀ vs st', World st' → Extends st st' → st'.host = st.host → Q vs st' → Q' vs st') :
    ArgsK E st args Q' :=
  Total.mono h (fun _ st' ⟨hw, hx, hh, vs, hvs, h⟩ => ⟨hw, hx, hh, vs, hvs, hq vs st' hw hx hh h⟩) (fun _ _ h => h)

theorem ArgsK.evalArgs {E : EnvLoc} {st : State} {args : List ArrayElem} {Q : Post (List Value)}
    (h : ArgsK E st args fun vs st' => Q.ok vs st') : Total (evalArgs · E args) Q st := by
  refine evalArgs_total (Total.mono h (fun vals st' ⟨_, _, _, vs, hvs, hq⟩ => ?_) (fun _ _ h => h.elim))
  subst hvs
  simpa [Function.comp_def] using hq

/-- A closure is callable. -/
theorem ClosureAt.callable {st : State} {l : Loc} {f : Function} {env : EnvLoc} (h : ClosureAt st l f env) :
    Callable st (.object l) := by
  obtain ⟨o, c, ho, hk, -⟩ := h
  exact ⟨l, o, rfl, ho, .inl ⟨c, hk⟩⟩

/-- An object variable as a value: its location. -/
theorem evalP_objVar {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State}
    (hr : RepL Δ L (E :: es) scs s st) {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (ho : (Vars.val s sl.var).isObj = true) :
    evalP st E (.ident (VarNames.name sl.var)) = some (.object (L sl.var)) := by
  simpa [evalP] using hr.read_obj hsl hinit rfl ho

/-- A name the scopes do not bind has the value it has from the closure's environment in the
caller's state. -/
theorem RepL.lookupValue_outer {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State}
    (hr : RepL Δ L (E :: es) scs s st) {x : String} (hx : x ∉ names scs) (ha : x ≠ "arguments") :
    lookupValue st E x = lookupValue Δ.s₀ Δ.menv x := by
  rw [← lookupValue_envs_eq hr.keeps.env hr.menv x]
  unfold lookupValue
  rw [hr.chain.lookupBinding_outer hr.menv_lt_fenv hx ha]

/-- A closure is kept by a state that keeps every object other than `owned`, which holds no
closure. -/
theorem ClosureAt.keepsBut {s s' : State} {owned : List Loc} {l : Loc} {f : Function} {menv : EnvLoc}
    (hc : ClosureAt s l f menv) (hk : KeepsBut s s' owned)
    (hown : ∀ l' ∈ owned, ∀ o, s.obj? l' = some o → ∀ c, o.kind ≠ .closure c) : ClosureAt s' l f menv := by
  obtain ⟨o, c, ho, hkd, hcode, henv, hkind⟩ := hc
  have hl : l ∉ owned := fun h => hown l h o ho c hkd
  exact ⟨o, c, (hk.obj l (lt_of_obj? ho) hl).trans ho, hkd, hcode, henv, hkind⟩

/-- After a call that kept every cell of the caller's state except the arrays of the live,
distinct variables `eff`, which hold their new contents. -/
theorem RepL.afterCall {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State}
    (h : RepL Δ L Es scs s st) (eff : List (ν × List Value))
    (hlive : ∀ p ∈ eff, Live scs p.1 ∧ ∃ vs, Vars.val s p.1 = .arr vs) (hwr : ∀ p ∈ eff, p.1 ∈ Δ.writable)
    {s' : σ} (hval : ∀ p ∈ eff, Vars.val s' p.1 = .arr p.2)
    (hother : ∀ y, y ∉ eff.map Prod.fst → Vars.val s' y = Vars.val s y)
    {st' : State} (hw : World st') (hrx : Extends Δ.realm st')
    (hk : KeepsBut st st' (eff.map fun p => L p.1)) (hd : ∀ p ∈ eff, DenseArray st' (L p.1) p.2)
    (hh : HostRep Δ.s₀ (Vars.rand s') st') :
    RepL Δ L Es scs s' st' := by
  have hobjp : ∀ p ∈ eff, (Vars.val s p.1).isObj = true := fun p hp => by
    obtain ⟨vs, hvs⟩ := (hlive p hp).2; rw [hvs]; rfl
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y
    by_cases hy : y ∈ eff.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy; rw [hval p hp, hobjp p hp]; rfl
    · rw [hother y hy]
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hy : sl.var ∈ eff.map Prod.fst
    · obtain ⟨p, hp, hpv⟩ := List.mem_map.1 hy
      obtain ⟨vs, hvs⟩ := (hlive p hp).2
      simp [bindingOf, ← hpv, hvs, hval p hp, SVal.enc]
    · simp [bindingOf, hother _ hy]
  have hne : ∀ y, Live scs y → (Vars.val s y).isObj = true → y ∉ eff.map Prod.fst →
      L y ∉ eff.map fun p => L p.1 := by
    intro y hy ho hy' hm
    obtain ⟨p, hp, hpl⟩ := List.mem_map.1 hm
    exact h.distinct p.1 y (hlive p hp).1 hy (hobjp p hp) ho (fun e => hy' (e ▸ List.mem_map_of_mem hp)) (.inl (hwr p hp)) hpl
  -- the objects of the caller's state at the locations of `eff` are arrays
  have hdense : ∀ m ∈ eff.map (fun p => L p.1), ∃ vs, DenseArray st m vs := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    obtain ⟨vs, hvs⟩ := (hlive p hp).2
    exact ⟨vs, h.holds (hlive p hp).1 hvs rfl⟩
  have hkept : ∀ m, m < st.objs.size → m ∉ eff.map (fun p => L p.1) → st'.obj? m = st.obj? m :=
    fun m hm hn => hk.obj m hm hn
  have hmap : eff.map (fun p => L p.1) = (eff.map Prod.fst).map L := by simp [List.map_map, Function.comp_def]
  have hrecs : ∀ y, LiveR Δ scs y → ∀ rs, Vars.val s y = .records rs → ∀ x ∈ eff.map Prod.fst,
      ∀ fs, st.obj? (L x) ≠ some (recordObject st.intrinsics.objectPrototype fs) := by
    intro _ _ _ _ x hx fs
    obtain ⟨vs, hvs⟩ := hdense (L x) (by rw [hmap]; exact List.mem_map_of_mem hx)
    exact DenseArray.not_record hvs fs
  have hkeep : ∀ (v : SVal) l, v.Holds st l → l ∉ eff.map (fun p => L p.1) →
      (∀ m ∈ v.inner st l, m ∉ eff.map (fun p => L p.1)) →
      (∀ m ∈ eff.map (fun p => L p.1), m ∉ v.fieldLocs st l) →
      (∀ m ∈ eff.map (fun p => L p.1), m ∉ v.frozen st l) → v.Holds st' l ∧ v.inner st' l = v.inner st l := by
    intro v l hv hl hin hfi hfz
    cases v with
    | arr ws => simp only [SVal.Holds, DenseArray] at hv ⊢; rw [hkept l (lt_of_obj? hv) hl, hk.intrinsics]; exact ⟨hv, rfl⟩
    | record fs => simp only [SVal.Holds] at hv ⊢; rw [hkept l (lt_of_obj? hv) hl, hk.intrinsics]; exact ⟨hv, rfl⟩
    | records rs =>
      obtain ⟨refs, hdr, hn, hf⟩ := hv
      refine ⟨⟨refs, ?_, hn, fun p hp => ?_⟩, rfl⟩
      · simp only [DenseArray] at hdr ⊢; rw [hkept l (lt_of_obj? hdr) hl, hk.intrinsics]; exact hdr
      · have hr := hf p hp
        have hpn : p.1 ∉ eff.map (fun p => L p.1) := by
          intro hm; obtain ⟨vs, hvs⟩ := hdense _ hm; exact DenseArray.not_record hvs p.2 hr
        rw [hkept p.1 (lt_of_obj? hr) hpn, hk.intrinsics]; exact hr
    | fn => obtain ⟨o, c, ho, hc⟩ := hv; exact ⟨⟨o, c, by rw [hkept l (lt_of_obj? ho) hl]; exact ho, hc⟩, rfl⟩
    | nest N =>
      have := N.frame hv (fun m hm => hkept m (N.lt hv m hm) (by
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hl
        · rcases List.mem_append.1 hm with hm | hm
          · exact hin m hm
          · exact fun hme => hfz m hme hm)) hk.intrinsics
      exact ⟨this.1, this.2.1⟩
    | inst fs =>
      refine ⟨hv.frame hkept hk.intrinsics hl (fun _ e => by cases e) (fun m hm hm' => hin m hm' hm) hfi hfz, rfl⟩
    | _ => exact ⟨trivial, rfl⟩
  have hnin : ∀ y, Live scs y → ∀ m ∈ eff.map (fun p => L p.1), m ∉ (Vars.val s y).fieldLocs st (L y) := by
    intro y hy m hm hm'
    rw [hmap] at hm; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (h.inner y (.inl hy) _ hm').2.2.1 p.1 (.inl (hlive p hp).1) (hobjp p hp) rfl
  have hout : ∀ y, Live scs y → (Vars.val s y).isObj = true → y ∉ eff.map Prod.fst →
      ∀ m ∈ (Vars.val s y).inner st (L y), m ∉ eff.map (fun p => L p.1) := by
    intro y hy hoy hy' m hm hme
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hme
    exact ((h.nest y hy).1 _ hm).2.2 p.1 (hlive p hp).1 (hobjp p hp)
      (fun e => hy' (e ▸ List.mem_map_of_mem hp)) (.inr (hwr p hp)) |>.1 rfl
  have hzf : ∀ y, LiveR Δ scs y → ∀ m ∈ eff.map (fun p => L p.1), m ∉ (Vars.val s y).frozen st (L y) := by
    intro y hy m hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    exact h.notin_frozen (.inl (hlive p hp).1) (hobjp p hp) (.inl (hwr p hp)) y hy
  obtain ⟨hre, hin, hpr, hfz⟩ := h.ext_changes (eff.map Prod.fst)
    (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact ⟨(hlive p hp).1, hwr p hp, hobjp p hp⟩)
    (fun x hx fs => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; rw [hval p hp]; intro e; cases e)
    hother hkind (fun l hl hn => hkept l hl (by rw [hmap]; exact hn)) hk.intrinsics hrecs
    (fun x hx m hm => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; rw [hval p hp] at hm; cases hm)
    (fun x hx m hm => by obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; rw [hval p hp] at hm; cases hm)
  refine ⟨h.realmWorld, hw, hrx, ?_, h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend hk.env, h.nodup, ?_, ?_, ?_, h.pins, ?_, ?_, hre, hin, hpr, hfz, hh⟩
  rotate_left 5
  · refine h.nest.transport (fun y hy hoy => ?_) rfl rfl rfl fun _ hp => hp
    rw [hkind] at hoy
    by_cases hy' : y ∈ eff.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy'
      obtain ⟨vs, hvs⟩ := (hlive p hp).2
      rw [hval p hp, hvs]; exact ⟨hy, rfl, rfl, rfl⟩
    · rw [hother y hy']
      exact ⟨hy, hoy, rfl, (hkeep _ _ (h.objs y hy hoy).1 (hne y hy hoy hy') (hout y hy hoy hy') (hnin y hy) (hzf y (.inl hy))).2⟩
  · refine ⟨Nat.le_trans h.keeps.objs_size hk.objs_size, Nat.le_trans h.keeps.envs_size hk.envs_size,
      fun l hl ho => ?_, fun e he => (hk.env e (Nat.lt_of_lt_of_le he h.keeps.envs_size)).trans (h.keeps.env e he),
      hk.intrinsics.trans h.keeps.intrinsics, hk.globalEnv.trans h.keeps.globalEnv,
      fun l hl => (hk.proto l (Nat.lt_of_lt_of_le hl h.keeps.objs_size)).trans (h.keeps.proto l hl)⟩
    have hnot : l ∉ eff.map fun p => L p.1 := by
      intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      obtain ⟨-, -, hown, -⟩ := h.objs p.1 (hlive p hp).1 (hobjp p hp)
      rcases hown (hwr p hp) with h' | h'
      · lomega
      · exact ho h'
    rw [hk.obj l (Nat.lt_of_lt_of_le hl h.keeps.objs_size) hnot]
    exact h.keeps.obj l hl ho
  · intro y hy
    by_cases hy' : y ∈ eff.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy'; rw [hval p hp]; trivial
    · rw [hother y hy']; exact h.oks y hy
  · intro y hy hoy
    by_cases hy' : y ∈ eff.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy'
      rw [hval p hp]
      obtain ⟨-, h3, h4, h5⟩ := h.objs p.1 (hlive p hp).1 (hobjp p hp)
      exact ⟨hd p hp, h3, h4, h5⟩
    · rw [hother y hy'] at hoy ⊢
      obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
      exact ⟨(hkeep _ _ hdy (hne y hy hoy hy') (hout y hy hoy hy') (hnin y hy) (hzf y (.inl hy))).1, h3, h4, h5⟩
  · intro y z hy hz hoy hoz hyz
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hyz
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    have hpn : p.1 ∉ eff.map (fun p => L p.1) := by
      intro hm; obtain ⟨q, hq, he⟩ := List.mem_map.1 hm
      exact h3 q.1 (hlive q hq).1 (hobjp q hq) (hwr q hq) he
    exact ⟨by rw [hkept p.1 (lt_of_obj? h1) hpn]; exact h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩

/-- A call whose postcondition is the callee's `CallPost` with the arrays of the variables `eff`
keeps the representation with the shallow state `s'`, where those variables hold the new
contents. -/
theorem RepL.ofCall {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State}
    (h : RepL Δ L Es scs s st) (eff : List (ν × List Value))
    (hlive : ∀ p ∈ eff, Live scs p.1 ∧ ∃ vs, Vars.val s p.1 = .arr vs) (hwr : ∀ p ∈ eff, p.1 ∈ Δ.writable)
    {s' : σ} (hval : ∀ p ∈ eff, Vars.val s' p.1 = .arr p.2)
    (hother : ∀ y, y ∉ eff.map Prod.fst → Vars.val s' y = Vars.val s y)
    {fv : Value} {vs : List Value} {ret Q : Value → State → Prop} {host : HostState} {sh : List Loc}
    (hq : ∀ v st', ret v st' → RepL Δ L Es scs s' st' → Q v st')
    (ht : Total (callFunction · fv .undefined vs)
      (CallPost st Δ.realm (eff.map fun p => (L p.1, .arr p.2)) sh ret False host) st)
    (hhost : host = hostOf Δ.s₀.host (Vars.rand s')) :
    Total (callFunction · fv .undefined vs) ⟨Q, fun _ _ => False⟩ st := by
  refine Total.mono ht (fun v st' ⟨hret, hw, hx, hk, hd, hh⟩ => hq v st' hret ?_) (fun _ _ h => h.1)
  refine h.afterCall eff hlive hwr hval hother hw hx (hk.mono fun l hl => ?_) ?_
    (hh.trans hhost)
  · simp only [ownedLocs, List.mem_flatMap, List.mem_map] at hl
    obtain ⟨_, ⟨p, hp, rfl⟩, hl⟩ := hl
    simp only [SVal.fieldLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    exact List.mem_map_of_mem hp
  intro p hp
  exact (hd _ (List.mem_map_of_mem hp)).1

/-- A call of a function bound to `g`: the callee's call behaves as the shallow computation `m`. -/
theorem simE_call {α : Type} [Enc α] {g : String} {args : List ArrayElem} {m : σ → Option (α × σ)}
    (h : ∀ L E es s st a s', RepL Δ L (E :: es) scs s st → m s = some (a, s') →
      ∃ fv, lookupValue st E g = some fv ∧ ArgsK E st args fun vs st1 => Callable st1 fv ∧
        Total (callFunction · fv .undefined vs)
          ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st1) :
    SimE Δ scs (.call (.ident g) args) m := by
  intro L E es s st a s' hr hm
  obtain ⟨fv, hl, hargs⟩ := h L E es s st a s' hr hm
  exact evalExpr_call_ident hl hargs.evalArgs

end effects

/-! ## Statements -/

section stmts

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

/-- An expression statement whose expression has effects. -/
theorem sim_exprE {α : Type} [Enc α] {e : Expr} {m : σ → Option (α × σ)} (h : SimE Δ scs e m)
    (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ scs (.expr e) (SM.step fun s => (m s).map Prod.snd) scs A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨⟨a, s₁⟩, hm, rfl⟩ := hs'
  have hstep : (SM.step (ρ := ρ) fun s => (m s).map Prod.snd) s = .ok () s₁ := by simp [SM.step, hm]
  rw [hstep]
  exact evalStmt_labeled (evalLabeled_expr (Total.mono (h L E es s st a s₁ hr hm)
    (fun _ st' ⟨_, _, hr'⟩ => ⟨L, hr'⟩) (fun _ _ h => h.elim)))

/-- `x = e` for a scalar variable `x`, with `e` an expression with effects. -/
theorem effE_assign {α : Type} [Slotted α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hmut : sl.mutable = true) {e : Expr} {m : σ → Option (α × σ)} (he : SimE Δ scs e m)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ scs (.expr (.assign none (.ident (VarNames.name sl.var)) e))
      (SM.step fun s => (m s).map fun p => upd p.2 p.1) scs A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨⟨a, s₁⟩, hm, rfl⟩ := hs'
  have hstep : (SM.step (ρ := ρ) fun s => (m s).map fun p => upd p.2 p.1) s = .ok () (upd s₁ a) := by
    simp [SM.step, hm]
  rw [hstep]
  refine evalStmt_labeled (evalLabeled_expr ?_)
  apply Total.of_succ
  apply Total.of_succ
  change Total (fun k => evalNamed (k + 1) E e (JSString.ofString (VarNames.name sl.var)) >>= fun w =>
    putRef (k + 1) E (.binding (VarNames.name sl.var)) w >>= fun _ => pure w) _ st
  apply Total.bind
  refine Total.mono ((evalNamed_expr hf hc (he L E es s st a s₁ hr hm)).succ) (fun v st₁ ⟨hv, ok, hr₁⟩ => ?_)
    (fun _ _ h => h.elim)
  subst hv
  obtain ⟨st', hrun, hr', -⟩ := hr₁.assign hsl hinit hmut (hother s₁ a) (hrand s₁ a)
    (by rw [hval]; exact Slotted.scalar a) (by rw [hval]; exact (Slotted.ok_iff a).2 ok)
  rw [hval, Slotted.enc_toS] at hrun
  change Total (fun _ => setBinding E (VarNames.name sl.var) (Enc.enc a) >>= fun _ => pure (Enc.enc a)) _ st₁
  exact Total.of_run (o := (.ok _, _)) (by rw [run_bind_ok hrun]; rfl) ⟨L, hr'⟩

/-- `let x = e;` or `const x = e;` for a scalar variable of the innermost scope, with `e` an
expression with effects. -/
theorem simE_decl {α : Type} [DecidableEq ν] [Slotted α] {kind : DeclKind} (hk : kind ≠ .var) {sc : Scope ν} {sl : Slot ν}
    (hsl : sl ∈ sc) (hun : sl.init = false) {e : Expr} {m : σ → Option (α × σ)} (he : SimE Δ (sc :: scs) e m)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs) (.decl kind [(.ident (VarNames.name sl.var), some e)])
      (SM.step fun s => (m s).map fun p => upd p.2 p.1) (sc.initSlot sl.var :: scs) A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨⟨a, s₁⟩, hm, rfl⟩ := hs'
  have hstep : (SM.step (ρ := ρ) fun s => (m s).map fun p => upd p.2 p.1) s = .ok () (upd s₁ a) := by
    simp [SM.step, hm]
  rw [hstep]
  refine evalStmt_labeled (evalLabeled_decl (evalDecls_cons hk ?_))
  refine Total.mono (evalNamed_expr hf hc (he L E es s st a s₁ hr hm)) (fun v st₁ ⟨hv, ok, hr₁⟩ => ?_)
    (fun _ _ h => h.elim)
  subst hv
  obtain ⟨r, hrE, hlk, hr'⟩ := hr₁.declare hsl hun (hother s₁ a) (hrand s₁ a) (by rw [hval]; exact Slotted.scalar a)
    (by rw [hval]; exact (Slotted.ok_iff a).2 ok)
  rw [hval, Slotted.enc_toS] at hr'
  exact bindPattern_ident hrE hlk (evalDecls_nil ⟨L, hr'⟩)

/-- `return e` with `e` an expression with effects. -/
theorem simE_return [Enc ρ] {e : Expr} {m : σ → Option (ρ × σ)} (he : SimE Δ scs e m)
    (hg : ∀ s₀ ps (a : ρ) st, Enc.ok a → Ret.rel s₀ ps a (Enc.enc a) st) :
    Sim Δ scs (.return (some e)) (SM.retWith m) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ hns
  unfold SM.retWith at hns ⊢
  cases hm : m s with
  | none => simp [hm] at hns
  | some p =>
    obtain ⟨a, s₁⟩ := p
    simp only
    exact evalStmt_labeled (evalLabeled_return (Total.mono (he L E es s st a s₁ hr hm)
      (fun v st' ⟨hv, ok, hr'⟩ => ⟨L, scs, rfl, hr', by rw [hv]; exact hg _ _ _ _ ok⟩) (fun _ _ h => h.elim)))

/-- A call statement `g(args);` of a function bound to `g`: the callee's call keeps the
representation with the shallow state `m` gives; its value is discarded. -/
theorem sim_call_stmt {g : String} {args : List ArrayElem} {m : σ → Option σ}
    (h : ∀ L E es s st s', RepL Δ L (E :: es) scs s st → m s = some s' →
      ∃ fv, lookupValue st E g = some fv ∧ ArgsK E st args fun vs st1 => Callable st1 fv ∧
        Total (callFunction · fv .undefined vs) ⟨fun _ st' => RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st1)
    (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ scs (.expr (.call (.ident g) args)) (SM.step m) scs A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  have hstep : (SM.step (ρ := ρ) m) s = .ok () s' := by simp [SM.step, hs']
  rw [hstep]
  obtain ⟨fv, hl, hargs⟩ := h L E es s st s' hr hs'
  exact evalStmt_labeled (evalLabeled_expr (evalExpr_call_ident hl (hargs.mono fun vs st1 _ _ _ ⟨hc, ht⟩ =>
    ⟨hc, Total.mono ht (fun _ st' h => ⟨L, h⟩) (fun _ _ h => h.elim)⟩).evalArgs))

/-- An object other than a function is not a closure. -/
theorem SVal.Holds.not_closure {st : State} {l : Loc} {v : SVal} (h : v.Holds st l) (hv : v.isObj = true)
    (hf : v ≠ .fn) {o : Obj} (ho : st.obj? l = some o) (c : Closure) : o.kind ≠ .closure c := by
  cases v with
  | arr vs => rw [show st.obj? l = _ from h] at ho; cases ho; simp [denseArray, arrayPrefix]
  | record fs => rw [show st.obj? l = _ from h] at ho; cases ho; simp [recordObject]
  | records rs => obtain ⟨_, hd, _⟩ := h; rw [show st.obj? l = _ from hd] at ho; cases ho; simp [denseArray, arrayPrefix]
  | fn => exact absurd rfl hf
  | nest N => obtain ⟨_, hd⟩ := N.dense h l (List.mem_cons_self ..); rw [show st.obj? l = _ from hd] at ho; cases ho; simp [denseArray, arrayPrefix]
  | inst fs => obtain ⟨_, _, _, hd, _⟩ := h; rw [hd] at ho; cases ho; simp [recordObject]
  | _ => simp [SVal.isObj] at hv

/-- `return;` from a function returning `undefined`. -/
theorem sim_return_unit :
    Sim Δ scs (.return none) (SM.ret (σ := σ) (ρ := Unit) fun _ => some ()) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ _
  exact evalStmt_labeled (Total.of_succ (Total.of_forall (o := (.ok (.ret .undefined), st)) (fun _ => rfl)
    ⟨L, scs, rfl, hr, rfl, trivial⟩))

end stmts

end JS.Shallow
