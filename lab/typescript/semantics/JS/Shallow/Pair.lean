import JS.Shallow.Destructure
import JS.Shallow.Nested

/-!
# Pairs

A pair is a fixed-length array of two primitives, typed as a tuple `[A, B]`: the shallow value
`α × β`, held at its location as the dense array of its two encodings. A pair literal `[a, b]`
allocates one (`simObj_pair`); `SimPair e f` says that the expression `e` evaluates without effects
to a pair that `f` gives, for a pair variable (`pair_var`) or an element of an array of pairs
(`pair_elem`). Its elements are read with `p[0]` and `p[1]` (`pure_fst`, `pure_snd`), and
`const [x, y] = p` binds them through the pair's iterator (`sim_declPair`, from `RepL.bindPair`).
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- A pair, as a variable's value. -/
instance Pair.shape {α β : Type} [Prim α] [Prim β] : Shape (α × β) :=
  ⟨fun p => .arr [Enc.enc p.1, Enc.enc p.2], fun _ => rfl, fun _ _ _ => rfl, fun _ _ h => (by cases h), fun _ _ _ => rfl⟩

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

section pair

variable {ρ : Type} [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

/-- The pair literal `[a, b]` allocates a new pair. -/
theorem simObj_pair {α β : Type} [Prim α] [Prim β] {e₁ e₂ : Expr} {f₁ : σ → Option α} {f₂ : σ → Option β}
    (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) :
    SimObj Δ scs (.array [.expr e₁, .expr e₂]) (fun s => (f₁ s).bind fun a => (f₂ s).map fun b => (a, b)) false := by
  intro L E es s st p hr hp
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  obtain ⟨ev₁, -⟩ := h₁ L E es s st a hr ha
  obtain ⟨ev₂, -⟩ := h₂ L E es s st b hr hb
  refine evalExpr_array (evalElems_expr (Total.of_converges (evalP_converges e₁ ev₁)
    (evalElems_expr (Total.of_converges (evalP_converges e₂ ev₂) (evalElems_nil ⟨by simp, ?_⟩)))))
  have hl := literalArray_some st.intrinsics.arrayPrototype [Enc.enc a, Enc.enc b]
  simp only [List.map_cons, List.map_nil] at hl
  rw [hl]
  have hwf : ObjWF { st with objs := st.objs.push (denseArray st.intrinsics.arrayPrototype [Enc.enc a, Enc.enc b]) }
      st.objs.size (denseArray st.intrinsics.arrayPrototype [Enc.enc a, Enc.enc b]) :=
    ObjWF.denseArray hr.world.arrayPrototype_lt (by simp) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> exact Prim.valid _ _
  refine ⟨hr.world.pushObj hwf, Extends.pushObj _, rfl, st.objs.size, rfl, ?_, .inl (Nat.le_refl _)⟩
  show DenseArray _ _ _
  simp [DenseArray, State.obj?]

/-- An expression without effects whose value is a pair that `f` gives: a dense array of its two
encodings, which values may share. -/
def SimPair {α β : Type} [Prim α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → Option (α × β)) :
    Prop :=
  ∀ L E es s st p, RepL Δ L (E :: es) scs s st → f s = some p →
    ∃ l, evalP st E e = some (.object l) ∧ DenseArray st l [Enc.enc p.1, Enc.enc p.2] ∧ FrozenSafe Δ L scs s st l

/-- A pair variable the body does not write is shareable. -/
theorem RepL.frozenSafe_var {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State} (h : RepL Δ L Es scs s st)
    {x : ν} (hx : Live scs x) {vs : List Value} (hxv : Vars.val s x = .arr vs) (hnw : x ∉ Δ.writable) :
    FrozenSafe Δ L scs s st (L x) := by
  have hox : (Vars.val s x).isObj = true := by rw [hxv]; rfl
  by_cases hfv : x ∈ Δ.frozenVars
  · exact h.frozen x (.inl hx) (L x) (.inl ⟨hfv, hox, rfl⟩)
  obtain ⟨hd, hrl, -, horig⟩ := h.objs x hx hox
  refine ⟨⟨hrl, ?_⟩, fun y hy hoy hwy => ?_⟩
  · rcases horig hfv with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
  have hyx : y ≠ x := by
    rintro rfl
    rcases hwy with hw | ⟨fs, hfs⟩
    · exact hnw hw
    · rw [hxv] at hfs; cases hfs
  refine ⟨?_, ?_, fun hm => (h.inner y hy _ hm).2.2.1 x (.inl hx) hox rfl⟩
  · rcases hy with hy | hy
    · rcases hwy with hw | ⟨fs, hfs⟩
      · exact h.distinct y x hy hx hoy hox hyx (.inl hw)
      · intro e
        have hdy := (h.objs y hy hoy).1
        rw [hfs] at hdy
        obtain ⟨P, ls, -, hoy', -⟩ := hdy
        rw [hxv] at hd
        rw [e, show st.obj? (L x) = _ from hd] at hoy'
        simp [denseArray, recordObject, arrayPrefix] at hoy'
    · exact fun e => (h.recv y hy).2.2.2.2.2.2.1 x hx hox e.symm
  · rcases hy with hy | hy
    · intro hm
      rcases hwy with hw | ⟨fs, hfs⟩
      · exact ((h.nest y hy).1 _ hm).2.2 x hx hox hyx.symm (.inl hw) |>.1 rfl
      · rw [hfs] at hm; cases hm
    · obtain ⟨fs, hfs⟩ := (h.recv y hy).2.1
      rw [hfs]; exact List.not_mem_nil

/-- A pair variable. -/
theorem pair_var {α β : Type} [Prim α] [Prim β] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → α × β) (hget : ∀ s, Vars.val s sl.var = Shape.toS (get s)) (hnw : sl.var ∉ Δ.writable) :
    SimPair Δ scs (.ident (VarNames.name sl.var)) (fun s => some (get s)) := by
  intro L E es s st p hr hp
  cases hp
  exact ⟨L sl.var, by simpa [evalP] using hr.read_obj hsl hinit (hget s) rfl,
    hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl, hr.frozenSafe_var ⟨sl, hsl, rfl, hinit⟩ (hget s) hnw⟩

/-- The element `a[i]` of a variable holding an array of pairs. -/
theorem pair_elem {α β : Type} [Prim α] [Prim β] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array (α × β)) (hget : ∀ s, Vars.val s sl.var = .nest (Nest.of (get s))) {ei : Expr}
    {fi : σ → Option Int} (hi : SimPure Δ scs ei fi) :
    SimPair Δ scs (.index (.ident (VarNames.name sl.var)) ei) (fun s => (fi s).bind fun i => idx (get s) i) := by
  intro L E es s st p hr hp
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨i, hiv, hp⟩ := hp
  simp only [idx] at hp
  split at hp <;> cases hp
  rename_i hin
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hh : Nested.ArrAt st (L sl.var) (get s) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  obtain ⟨v, hv, ⟨m, rfl, hdm⟩, -, hfz⟩ := getMemberP_elem hr.world hh hin
  refine ⟨m, ?_, hdm, hr.frozen sl.var (.inl ⟨sl, hsl, rfl, hinit⟩) m (.inr ?_)⟩
  · simp only [evalP, hl, Option.bind_some, (hi L E es s st i hr hiv).1, Enc.enc, hv]
  · rw [hget]; exact hfz m (by simp [Nested.frozen])

/-- `p[0]` of a pair. -/
theorem pure_fst {α β : Type} [Prim α] [Prim β] {e ek : Expr} {f : σ → Option (α × β)} (h : SimPair Δ scs e f)
    (hk : SimPure Δ scs ek (fun (_ : σ) => some (0 : Int))) : SimPure Δ scs (.index e ek) (fun s => (f s).map Prod.fst) := by
  intro L E es s st a hr ha
  simp only [Option.map_eq_some_iff] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨l, hev, hd, -⟩ := h L E es s st p hr hp
  refine ⟨?_, Prim.okay p.1⟩
  have hkey := (hk L E es s st 0 hr rfl).1
  simp only [evalP, hev, hkey, Option.bind_some, Enc.enc]
  rw [show Number.ofInt 0 = Number.ofNat 0 from rfl, hd.getMemberP_index (by simp) (by simp)]
  rfl

/-- `p[1]` of a pair. -/
theorem pure_snd {α β : Type} [Prim α] [Prim β] {e ek : Expr} {f : σ → Option (α × β)} (h : SimPair Δ scs e f)
    (hk : SimPure Δ scs ek (fun (_ : σ) => some (1 : Int))) : SimPure Δ scs (.index e ek) (fun s => (f s).map Prod.snd) := by
  intro L E es s st a hr ha
  simp only [Option.map_eq_some_iff] at ha
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨l, hev, hd, -⟩ := h L E es s st p hr hp
  refine ⟨?_, Prim.okay p.2⟩
  have hkey := (hk L E es s st 1 hr rfl).1
  simp only [evalP, hev, hkey, Option.bind_some, Enc.enc]
  rw [show Number.ofInt 1 = Number.ofNat 1 from rfl, hd.getMemberP_index (by simp) (by simp)]
  rfl

end pair

section bind

variable [DecidableEq ν] {ρ : Type} [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

/-- Initializing `[x, y]`, uninitialized slots `sx` and `sy` of the innermost scope, from a pair at
`p`: through the pair's iterator, `x` gets its first element and `y` its second, and the iterator is
closed. -/
theorem RepL.bindPair {α β : Type} [Prim α] [Prim β] {E : EnvLoc} {es : List EnvLoc} {L : ν → Loc}
    {s : σ} {st : State} {sc : Scope ν} {sx sy : Slot ν} (hr : RepL Δ L (E :: es) (sc :: scs) s st)
    (hsx : sx ∈ sc) (hsy : sy ∈ sc) (hxi : sx.init = false) (hyi : sy.init = false) (hne : sx.var ≠ sy.var)
    {p : Loc} {a : α} {b : β} (hd : DenseArray st p [Enc.enc a, Enc.enc b])
    (toX : α → SVal) (hencX : ∀ a l, (toX a).enc l = Enc.enc a) (hscalX : ∀ a, (toX a).isObj = false)
    (hokX : ∀ a, (toX a).Ok)
    (toY : β → SVal) (hencY : ∀ b l, (toY b).enc l = Enc.enc b) (hscalY : ∀ b, (toY b).isObj = false)
    (hokY : ∀ b, (toY b).Ok)
    {s₁ s₂ : σ} (hvx : Vars.val s₁ sx.var = toX a) (hox : ∀ v, v ≠ sx.var → Vars.val s₁ v = Vars.val s v)
    (hrx : Vars.rand s₁ = Vars.rand s)
    (hvy : Vars.val s₂ sy.var = toY b) (hoy : ∀ v, v ≠ sy.var → Vars.val s₂ v = Vars.val s₁ v)
    (hry : Vars.rand s₂ = Vars.rand s₁) :
    ∃ st', (∀ k, run (bindPattern (k + 2) E .init
        (.array [some (.ident (VarNames.name sx.var)), some (.ident (VarNames.name sy.var))] none) (.object p)) st =
        (.ok ⟨⟩, st')) ∧ Kept st st' ∧
      RepL Δ L (E :: es) (Scope.initSlot (Scope.initSlot sc sx.var) sy.var :: scs) s₂ st' := by
  have hw := hr.world
  have hlen : [Enc.enc a, Enc.enc b].length = 2 := rfl
  obtain ⟨r, σA, -, hgetI, hitA, heA, hhA⟩ := run_getIterator hw (Kept.refl st) hw.cells hd
  obtain ⟨σB, -, hstepB, hitB, heB, hhB⟩ := hitA.step (by simp)
  obtain ⟨rE, hrE⟩ : ∃ rE, st.env? E = some rE := by
    cases hr.chain with
    | fn he => exact ⟨_, he⟩
    | blk he _ _ => exact ⟨_, he⟩
  have hnd := nodup_cons_scope hr.nodup'
  have hlk : ∀ sl ∈ sc, sl.init = false → rE.vars.lookup (VarNames.name sl.var) = some ⟨none, sl.mutable⟩ := by
    intro sl hsl hun
    cases hr.chain with
    | fn he =>
      rw [hrE] at he; cases he
      simp only [Fn.record]
      rw [lookup_pre_ne (hnd.2.2.2 sl hsl), lookup_scope hnd.2.1 hsl]; simp [bindingOf, hun]
    | blk he _ _ =>
      rw [hrE] at he; cases he
      simp only [blockRec]
      rw [lookup_scope hnd.2.1 hsl]; simp [bindingOf, hun]
  have hnames : VarNames.name sy.var ≠ VarNames.name sx.var := fun e =>
    hne (congrArg Slot.var (slot_eq_of_name hnd.2.1 hsx hsy e.symm))
  have hRB : σB.env? E = some rE := by simp only [State.env?, heB, heA]; exact hrE
  have hglob : E ≠ st.globalEnv := by
    obtain ⟨g, -, -, -, hg, -⟩ := hr.realmWorld.realm.math
    have := lt_of_env? hg
    rw [hr.realm.globalEnv]
    have := hr.chain.fenv_le; have := hr.fresh; have := hr.realm_s₀.envs_size; lomega
  generalize hσC : writeBinding σB E rE (VarNames.name sx.var) ⟨some (Enc.enc a), sx.mutable⟩ = σC
  have hitC : Iterating st σC r p [Enc.enc a, Enc.enc b] 1 := by
    rw [← hσC]; exact hitB.write hRB hglob fun w hw' => by cases hw'; exact Prim.valid _ _
  obtain ⟨σD, -, hstepD, hitD, heD, hhD⟩ := hitC.step (by simp)
  let R' : EnvRec := { rE with vars := updateVars rE.vars (VarNames.name sx.var) ⟨some (Enc.enc a), sx.mutable⟩ }
  have hlt : E < σB.envs.size := by rw [heB, heA]; exact lt_of_env? hrE
  have hRD : σD.env? E = some R' := by
    have : σD.env? E = σC.env? E := by simp [State.env?, heD]
    rw [this, ← hσC, writeBinding_env?]
    simp [hlt]; rfl
  have hlky : R'.vars.lookup (VarNames.name sy.var) = some ⟨none, sy.mutable⟩ := by
    simp only [R']; rw [lookup_updateVars_ne hnames]; exact hlk sy hsy hyi
  generalize hσF : writeBinding σD E R' (VarNames.name sy.var) ⟨some (Enc.enc b), sy.mutable⟩ = σF
  have hitF : Iterating st σF r p [Enc.enc a, Enc.enc b] 2 := by
    rw [← hσF]; exact hitD.write hRD hglob fun w hw' => by cases hw'; exact Prim.valid _ _
  have hrun : ∀ k, run (bindPattern (k + 2) E .init
      (.array [some (.ident (VarNames.name sx.var)), some (.ident (VarNames.name sy.var))] none) (.object p)) st =
      (.ok ⟨⟩, σF) := by
    intro k
    have h0 : [Enc.enc a, Enc.enc b][0] = Enc.enc a := rfl
    have h1 : [Enc.enc a, Enc.enc b][1] = Enc.enc b := rfl
    simp only [bindPattern, List.forIn_cons, List.forIn_nil, stepUnlessDone, closeUnlessDone, bind_assoc,
      pure_bind, Bool.false_eq_true, ↓reduceIte, run_bind, hgetI k, hstepB k, h0, closeIfAbrupt,
      run_tryCatch, run_initializeBinding hRB (hlk sx hsx hxi), hσC, hstepD k, h1, run_initializeBinding hRD hlky,
      hσF, hitF.close]
  -- the state after the declaration
  have hkF : Kept st σF := hitF.kept
  have hcF : CellsWF σF := hitF.cells
  have hwF : World σF := hw.of_kept hkF hcF
  have hEnvF : σF.envs = (st.envs.set! E R').set! E
      { R' with vars := updateVars R'.vars (VarNames.name sy.var) ⟨some (Enc.enc b), sy.mutable⟩ } := by
    rw [← hσF]; simp only [writeBinding, heD, ← hσC, heB, heA]; rfl
  have hsize : σF.envs.size = st.envs.size := by rw [hEnvF]; simp
  have hwX := World.revertEnvs hw hwF hkF hsize
  have hxX : Extends st { σF with envs := st.envs } :=
    ⟨hkF.objs_size, Nat.le_refl _, hkF.obj, fun _ _ => rfl, hkF.intrinsics, hkF.globalEnv⟩
  have hrX := hr.extend hwX hxX (by
    show σF.host = st.host
    rw [← hσF]; show σD.host = st.host
    rw [hhD, ← hσC]; show σB.host = st.host
    rw [hhB, hhA])
  obtain ⟨r1, hr1, -, hrY⟩ := hrX.declare hsx hxi (s' := s₁) hox hrx
    (by rw [hvx]; exact hscalX _) (by rw [hvx]; exact hokX _)
  have hr1e : r1 = rE := by
    have : ({ σF with envs := st.envs } : State).env? E = st.env? E := rfl
    rw [this, hrE] at hr1; exact (Option.some.inj hr1).symm
  subst hr1e
  rw [hvx, hencX] at hrY
  have hsy1 : sy ∈ Scope.initSlot sc sx.var := by
    simp only [Scope.initSlot, List.mem_map]
    exact ⟨sy, hsy, by simp [show sy.var ≠ sx.var from fun e => hne e.symm]⟩
  obtain ⟨r2, hr2, -, hrZ⟩ := hrY.declare hsy1 hyi (s' := s₂) hoy hry
    (by rw [hvy]; exact hscalY _) (by rw [hvy]; exact hokY _)
  have hr2e : r2 = R' := by
    rw [writeBinding_env?] at hr2
    simp only [↓reduceIte, show E < st.envs.size from lt_of_env? hrE] at hr2
    exact (Option.some.inj hr2).symm
  subst hr2e
  rw [hvy, hencY] at hrZ
  have hZ : writeBinding (writeBinding { σF with envs := st.envs } E r1 (VarNames.name sx.var)
      ⟨some (Enc.enc a), sx.mutable⟩) E R' (VarNames.name sy.var) ⟨some (Enc.enc b), sy.mutable⟩ =
      { σF with envs := ((st.envs.set! E R').set! E
        ({ R' with vars := updateVars R'.vars (VarNames.name sy.var) ⟨some (Enc.enc b), sy.mutable⟩ })) } := by
    simp only [writeBinding]
    rfl
  rw [hZ, State.with_envs_eq hEnvF] at hrZ
  exact ⟨σF, hrun, hkF, hrZ⟩

/-- `let [x, y] = e;` or `const [x, y] = e;` for a pair `e` and variables `x` and `y` of the
innermost scope. -/
theorem sim_declPair {α β : Type} [Prim α] [Prim β] {kind : DeclKind} (hk : kind ≠ .var) {sc : Scope ν}
    {sx sy : Slot ν} (hsx : sx ∈ sc) (hsy : sy ∈ sc) (hxi : sx.init = false) (hyi : sy.init = false)
    (hne : sx.var ≠ sy.var) {e : Expr} {f : σ → Option (α × β)} (he : SimPair Δ (sc :: scs) e f)
    (toX : α → SVal) (hencX : ∀ a l, (toX a).enc l = Enc.enc a) (hscalX : ∀ a, (toX a).isObj = false)
    (hokX : ∀ a, (toX a).Ok) (setX : σ → α → σ) (hvalX : ∀ s a, Vars.val (setX s a) sx.var = toX a)
    (hotherX : ∀ s a v, v ≠ sx.var → Vars.val (setX s a) v = Vars.val s v)
    (hrandX : ∀ s a, Vars.rand (setX s a) = Vars.rand s)
    (toY : β → SVal) (hencY : ∀ b l, (toY b).enc l = Enc.enc b) (hscalY : ∀ b, (toY b).isObj = false)
    (hokY : ∀ b, (toY b).Ok) (setY : σ → β → σ) (hvalY : ∀ s b, Vars.val (setY s b) sy.var = toY b)
    (hotherY : ∀ s b v, v ≠ sy.var → Vars.val (setY s b) v = Vars.val s v)
    (hrandY : ∀ s b, Vars.rand (setY s b) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs)
      (.decl kind [(.array [some (.ident (VarNames.name sx.var)), some (.ident (VarNames.name sy.var))] none, some e)])
      (SM.step fun s => (f s).map fun p => setY (setX s p.1) p.2)
      (Scope.initSlot (Scope.initSlot sc sx.var) sy.var :: scs) A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨p, hp, rfl⟩ := hs'
  have hm : (SM.step (ρ := ρ) fun s => (f s).map fun p => setY (setX s p.1) p.2) s = .ok () (setY (setX s p.1) p.2) := by
    simp [SM.step, hp]
  rw [hm]
  obtain ⟨l, hev, hd, -⟩ := he L E es s st p hr hp
  obtain ⟨st', hrun, -, hr'⟩ := hr.bindPair hsx hsy hxi hyi hne hd toX hencX hscalX hokX toY hencY hscalY hokY
    (hvalX s _) (hotherX s _) (hrandX s _) (hvalY _ _) (hotherY _ _) (hrandY _ _)
  refine evalStmt_labeled (evalLabeled_decl (evalDecls_cons hk
    (evalNamed_expr hf hc (Total.of_converges (evalP_converges e hev) ?_))))
  refine ⟨(.ok ⟨⟩, st'), ⟨2, fun k hk' => ?_⟩, evalDecls_nil ⟨L, hr'⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  exact hrun k

end bind

end JS.Shallow
