import JS.Shallow.Stmt

/-!
# `for` loops

The deep rule for `for` loops whose `let` declarations get a new environment record for every
iteration (CreatePerIterationEnvironment), the copy of the loop scope's record, and the
simulation lemmas of `for` loops with and without a `let` declaration.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section deep

variable {Q : StmtPost}

/-- A `for` loop by an invariant over the iteration's environment and state, indexed by a measure
that each iteration decreases. After a body that continues the loop, the next iteration's
environment is the copy of the current one, in which the update runs. -/
theorem forBody_iter_rule {labels names : List String} {test update : Expr} {body : Stmt}
    (I : Nat → EnvLoc → State → Prop)
    (hstep : ∀ n env st, I n env st → Total (evalExpr · env test) ⟨fun v s1 => if toBoolean v
        then Total (evalStmt · env body) (Q.loopBody labels (fun s2 => ∃ env' s2',
          run (perIterationEnv env names) s2 = (.ok env', s2') ∧
          Total (evalExpr · env' update) ⟨fun _ s3 => ∃ m < n, I m env' s3, Q.throw⟩ s2')).post s1
        else Q.normal s1, Q.throw⟩ st) :
    ∀ n env st, I n env st → Total (forBody · env labels names (some test) (some update) body) Q.post st := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro env st hI
    apply Total.of_succ
    change Total (fun k => evalExpr k env test >>= fun v =>
      if !toBoolean v then pure .normal else do
        let c ← evalStmt k env body
        if !loopContinues c labels then return exitBreakable c
        let env ← perIterationEnv env names
        let _ ← evalExpr k env update
        forBody k env labels names (some test) (some update) body) Q.post st
    apply Total.bind
    refine Total.mono (hstep n env st hI) (fun v s1 hv => ?_) (fun _ _ h => h)
    show Total (fun k => if !toBoolean v then pure .normal else do
      let c ← evalStmt k env body
      if !loopContinues c labels then return exitBreakable c
      let env ← perIterationEnv env names
      let _ ← evalExpr k env update
      forBody k env labels names (some test) (some update) body) Q.post s1
    by_cases hb : toBoolean v
    · simp only [hb, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hv ⊢
      apply Total.bind
      refine Total.mono hv (fun c s2 hc => ?_) (fun _ _ h => h)
      show Total (fun k => if !loopContinues c labels then pure (exitBreakable c) else do
        let env ← perIterationEnv env names
        let _ ← evalExpr k env update
        forBody k env labels names (some test) (some update) body) Q.post s2
      have next (h : ∃ env' s2', run (perIterationEnv env names) s2 = (.ok env', s2') ∧
          Total (evalExpr · env' update) ⟨fun _ s3 => ∃ m < n, I m env' s3, Q.throw⟩ s2') :
          Total (fun k => perIterationEnv env names >>= fun env => evalExpr k env update >>= fun _ =>
            forBody k env labels names (some test) (some update) body) Q.post s2 := by
        obtain ⟨env', s2', hrun, hu⟩ := h
        refine Total.bind_step (fun _ => hrun) ?_
        apply Total.bind
        exact Total.mono hu (fun _ s3 ⟨m, hm, hi⟩ => ih m hm env' s3 hi) (fun _ _ h => h)
      cases c with
      | normal => simpa [loopContinues] using next hc
      | ret v => exact Total.pure hc
      | brk l => cases l <;> exact Total.pure hc
      | cont l =>
        simp only [StmtPost.loopBody, StmtPost.post] at hc
        split at hc
        · rename_i hcont
          simpa [hcont] using next hc
        · rename_i hcont
          simp only [hcont, Bool.not_false, ↓reduceIte]
          exact Total.pure (by cases l <;> exact hc)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hv ⊢
      exact Total.pure hv

end deep

section copy


theorem run_forIn_copy (st : State) (E : EnvLoc) (R : EnvRec) (hE : st.env? E = some R) :
    ∀ (xs : List (String × Binding)) (P : EnvRec),
      (∀ p ∈ xs, R.vars.lookup p.1 = some p.2 ∧ ∃ v, p.2 = ⟨some v, true⟩) → (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, P.vars.lookup p.1 = none) →
      run (forIn (xs.map Prod.fst) PUnit.unit fun x _ => do
          let v ← getBinding E x
          declare st.envs.size x true (some v)
          pure (ForInStep.yield PUnit.unit)) { st with envs := st.envs.push P } =
        (.ok ⟨⟩, { st with envs := st.envs.push { P with vars := P.vars ++ xs } }) := by
  have hlt := lt_of_env? hE
  intro xs
  induction xs with
  | nil => intro P _ _ _; simp
  | cons p ps ih =>
    obtain ⟨x, b⟩ := p
    intro P hR hnd hfresh
    obtain ⟨hl, v, rfl⟩ := hR (x, b) (by simp)
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hE' : ({ st with envs := st.envs.push P } : State).env? E = some R := by
      simp [Nat.ne_of_lt hlt, hE]
    rw [List.map_cons, List.forIn_cons, run_bind, run_bind,
      run_getBinding (lookupBinding_here hE' hl) rfl]
    simp only
    rw [run_bind, run_declare env?_top (hfresh (x, ⟨some v, true⟩) (by simp))]
    simp only [run_pure, push_set]
    have := ih { P with vars := P.vars ++ [(x, ⟨some v, true⟩)] } (fun q hq => hR q (by simp [hq])) hnd.2
      (fun q hq => by
        rw [lookup_append_none (hfresh q (by simp [hq]))]
        have : (q.1 == x) = false := by
          simpa using (fun h => hnd.1 (h ▸ List.mem_map_of_mem hq) : q.1 ≠ x)
        simp [List.lookup_cons, this])
    simp only [List.append_assoc, List.singleton_append] at this
    exact this

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

/-- CreatePerIterationEnvironment for a loop scope of initialized `let` variables: a copy of its
record, which then holds the loop scope. -/
theorem RepL.copy {E e' : EnvLoc} {es : List EnvLoc} {sc : Scope ν} {scs : List (Scope ν)}
    (h : RepL Δ L (E :: e' :: es) (sc :: scs) s st)
    (hall : ∀ sl ∈ sc, sl.init = true ∧ sl.mutable = true) (hne : sc ≠ []) :
    run (perIterationEnv E (sc.map fun sl => VarNames.name sl.var)) st =
        (.ok st.envs.size, { st with envs := st.envs.push (blockRec (sc.map (bindingOf L s)) e') }) ∧
      RepL Δ L (st.envs.size :: e' :: es) (sc :: scs) s
        { st with envs := st.envs.push (blockRec (sc.map (bindingOf L s)) e') } := by
  obtain ⟨he, hlt, hc⟩ : st.env? E = some (blockRec (sc.map (bindingOf L s)) e') ∧ e' < E ∧
      Chain Δ L s st (e' :: es) scs := by
    cases h.chain with
    | blk he hlt hc => exact ⟨he, hlt, hc⟩
  have hn := nodup_cons_scope h.nodup'
  have hE := lt_of_env? he
  have hnames : (sc.map fun sl => VarNames.name sl.var) = (sc.map (bindingOf L s)).map Prod.fst := by
    simp [List.map_map, bindingOf, Function.comp_def]
  have hrun : run (perIterationEnv E (sc.map fun sl => VarNames.name sl.var)) st =
      (.ok st.envs.size, { st with envs := st.envs.push (blockRec (sc.map (bindingOf L s)) e') }) := by
    have hne' : (sc.map fun sl => VarNames.name sl.var).isEmpty = false := by
      cases sc with
      | nil => exact absurd rfl hne
      | cons => rfl
    simp only [perIterationEnv, hne', Bool.false_eq_true, ↓reduceIte, run_bind, run_getEnv he]
    simp only [blockRec, run_allocEnv]
    rw [hnames, run_forIn_copy st E _ he _ { outer := some e' } (fun p hp => ?_) (by rw [← hnames]; exact hn.2.1)
      (fun _ _ => rfl)]
    · rfl
    · obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 hp
      refine ⟨lookup_scope hn.2.1 hsl, ?_⟩
      obtain ⟨hi, hm⟩ := hall sl hsl
      exact ⟨(Vars.val s sl.var).enc (L sl.var), by simp [bindingOf, hi, hm]⟩
  refine ⟨hrun, ?_⟩
  have hwf : EnvWF st st.envs.size (blockRec (sc.map (bindingOf L s)) e') := by
    refine ⟨fun o ho => by cases ho; lomega, fun xb hxb v hv => ?_, fun b hb => by cases hb⟩
    obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 hxb
    simp only [bindingOf, (hall sl hsl).1, ↓reduceIte, Option.some.injEq] at hv
    subst hv
    cases ho : (Vars.val s sl.var).isObj
    · cases hval : Vars.val s sl.var <;> simp_all [SVal.isObj, SVal.enc, Value.Valid]
    · rw [SVal.enc_obj ho]
      exact (h.objs sl.var ⟨sl, by simp [hsl], rfl, (hall sl hsl).1⟩ ho).1.lt ho
  have hx := Extends.pushEnv (s := st) (blockRec (sc.map (bindingOf L s)) e')
  obtain ⟨hre, hin, hpr, hfz⟩ := h.ext_objs (st' := { st with envs := st.envs.push (blockRec (sc.map (bindingOf L s)) e') }) rfl rfl
  refine ⟨h.realmWorld, h.world.pushEnv hwf, h.realm.trans hx, h.keeps.trans (KeepsBut.of_extends hx),
    h.realm_s₀, h.fresh, h.menv, .blk (by simp) (by lomega) (hc.extend hx.env), h.nodup,
    h.oks, fun y hy ho => ?_, h.distinct, h.pins, fun p hp => ?_, h.nest.of_objs (h.inner_of_objs (by rfl) (by rfl)),
    hre, hin, hpr, hfz, h.host.congr rfl⟩
  · obtain ⟨hd, h3, h4, h5⟩ := h.objs y hy ho
    exact ⟨hd.of_objs rfl rfl, h3, h4, h5⟩
  · obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by simpa [State.obj?] using h1, h3⟩

end copy

/-! ## Simulation -/

section sim

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {Δ : Fn ν}

omit [Ret ρ] in
/-- One iteration of a shallow `for` loop: from the outcome of the body, the next state of the
loop or the loop's own outcome. -/
theorem forLoop_step {labels : List String} {μ : σ → Nat} {c : SM σ ρ Bool} {u b : SM σ ρ Unit} {s s₁ : σ}
    (hc : c s = .ok true s₁) :
    SM.forLoop labels μ c u b s = SM.afterBody labels (fun s₂ =>
      match u s₂ with
      | .ok () s₃ => if μ s₃ < μ s then SM.forLoop labels μ c u b s₃ else .stuck
      | .brk l s₃ => .brk l s₃
      | .cont l s₃ => .cont l s₃
      | .ret r s₃ => .ret r s₃
      | .stuck => .stuck) (b s₁) := by
  rw [SM.forLoop_eq, hc]; rfl

omit [Ret ρ] in
/-- The continuation of a `for` loop after a body that completes normally: the update, then the
next iteration. -/
theorem forLoop_next {μ : σ → Nat} {c : SM σ ρ Bool} {u b : SM σ ρ Unit} {s s₂ : σ} {R : Res σ ρ Unit}
    (hR : (match u s₂ with
      | .ok () s₃ => if μ s₃ < μ s then SM.forLoop [] μ c u b s₃ else .stuck
      | .brk l s₃ => .brk l s₃
      | .cont l s₃ => .cont l s₃
      | .ret r s₃ => .ret r s₃
      | .stuck => .stuck) = R) (hns : R ≠ .stuck) (hu : u s₂ ≠ .stuck → ∃ s', u s₂ = .ok () s') :
    u s₂ ≠ .stuck ∧ ∀ s₃, u s₂ = .ok () s₃ → μ s₃ < μ s ∧ SM.forLoop [] μ c u b s₃ = R := by
  cases hu' : u s₂ with
  | ok _ s₃ =>
    rw [hu'] at hR
    simp only at hR
    split at hR
    · exact ⟨by simp, fun s₃' h => by cases h; exact ⟨by assumption, hR⟩⟩
    · exact absurd hR.symm hns
  | stuck => rw [hu'] at hR; exact absurd hR.symm hns
  | brk l s₃ => obtain ⟨_, h⟩ := hu (by simp [hu']); rw [hu'] at h; cases h
  | cont l s₃ => obtain ⟨_, h⟩ := hu (by simp [hu']); rw [hu'] at h; cases h
  | ret r s₃ => obtain ⟨_, h⟩ := hu (by simp [hu']); rw [hu'] at h; cases h

omit [Ret ρ] in
theorem SimEff.ok_or_stuck {scs : List (Scope ν)} {e : Expr} {m : SM σ ρ Unit} (h : SimEff Δ scs e m)
    {s : σ} (hne : m s ≠ .stuck) {E : EnvLoc} {es : List EnvLoc} {st : State}
    (hr : Rep Δ (E :: es) scs s st) : ∃ s', m s = .ok () s' := by
  obtain ⟨⟨r, st'⟩, -, hq⟩ := h E es s st hr hne
  rcases r with e | v
  · cases e <;> cases hq
  · obtain ⟨s', h, -⟩ := hq; exact ⟨s', h⟩

end sim

section forLoops

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [DecidableEq ν] [Ret ρ] {Δ : Fn ν}

omit [DecidableEq ν] in
/-- The body of a `for` loop: its completions, in the scopes `scsB` at the records `EsB`, either
continue the loop through `next` or end it as the shallow loop does, in the loop's scopes `scs`
at `Es`, which `exit` derives from the body's. -/
theorem forBody_post {Es EsB : List EnvLoc} {scs scsB : List (Scope ν)} {μ : σ → Nat}
    {c : SM σ ρ Bool} {u b : SM σ ρ Unit} {s s₁ : σ} {R : Res σ ρ Unit} {Q : StmtPost}
    (hQ : Q = outPost Δ Es scs (· = scs) R) (hns : R ≠ .stuck)
    (hR : SM.forLoop [] μ c u b s = R) (hc : c s = .ok true s₁)
    (exit : ∀ (s' : σ) st', Rep Δ EsB scsB s' st' → Rep Δ Es scs s' st')
    (exitL : ∀ L (s' : σ) st', RepL Δ L EsB scsB s' st' → RepL Δ L Es scs s' st')
    {next : State → Prop}
    (hnext : ∀ s₂ st', Rep Δ EsB scsB s₂ st' → u s₂ ≠ .stuck →
      (∀ s₃, u s₂ = .ok () s₃ → μ s₃ < μ s ∧ SM.forLoop [] μ c u b s₃ = R) → next st')
    (hu : ∀ s₂ st', Rep Δ EsB scsB s₂ st' → u s₂ ≠ .stuck → ∃ s', u s₂ = .ok () s')
    {cpl : Completion} {st' : State}
    (h : (outPost Δ EsB scsB (· = scsB) (b s₁)).post.ok cpl st') :
    (Q.loopBody [] next).post.ok cpl st' := by
  subst hQ
  rw [forLoop_step hc] at hR
  cases hm : b s₁ with
  | stuck => rw [hm] at hR; exact absurd hR.symm hns
  | ok _ s₂ =>
    rw [hm] at h hR
    simp only [SM.afterBody] at hR
    cases cpl <;> simp only [outPost, StmtPost.post] at h ⊢
    have ⟨h1, h2⟩ := forLoop_next hR hns (hu s₂ st' h)
    exact hnext s₂ st' h h1 h2
  | brk l s₂ =>
    rw [hm] at h hR
    cases l with
    | none =>
      cases cpl <;> simp only [outPost, StmtPost.post] at h ⊢
      obtain ⟨hl, x, hx, hrep⟩ := h
      rw [hx] at hrep
      subst hl
      simp only [SM.afterBody] at hR
      simp only [StmtPost.loopBody, ← hR]; exact exit _ _ hrep
    | some l =>
      cases cpl <;> simp only [outPost, StmtPost.post] at h ⊢
      obtain ⟨hl, x, hx, hrep⟩ := h
      rw [hx] at hrep
      subst hl
      simp only [SM.afterBody] at hR
      simp only [StmtPost.loopBody, ← hR]; exact ⟨trivial, scs, rfl, exit _ _ hrep⟩
  | cont l s₂ =>
    rw [hm] at h hR
    cases l with
    | none =>
      cases cpl <;> simp only [outPost, StmtPost.post] at h ⊢
      obtain ⟨hl, x, hx, hrep⟩ := h
      rw [hx] at hrep
      subst hl
      simp only [SM.afterBody, SM.continues, ↓reduceIte] at hR
      simp only [StmtPost.loopBody, loopContinues, ↓reduceIte]
      have ⟨h1, h2⟩ := forLoop_next hR hns (hu s₂ st' hrep)
      exact hnext s₂ st' hrep h1 h2
    | some l =>
      cases cpl <;> simp only [outPost, StmtPost.post] at h ⊢
      obtain ⟨hl, x, hx, hrep⟩ := h
      rw [hx] at hrep
      subst hl
      simp only [SM.afterBody, SM.continues, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at hR
      simp only [StmtPost.loopBody, loopContinues, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
        ← hR]
      exact ⟨trivial, scs, rfl, exit _ _ hrep⟩
  | ret r s₂ =>
    rw [hm] at h hR
    cases cpl <;> simp only [outPost, StmtPost.post] at h ⊢
    simp only [SM.afterBody] at hR
    simp only [StmtPost.loopBody, ← hR]
    obtain ⟨L, x, hx, hrep, hv⟩ := h
    rw [hx] at hrep
    exact ⟨L, scs, rfl, exitL L _ _ hrep, hv⟩

omit [DecidableEq ν] in
/-- `for (; c; u) b` with the measure `μ`. -/
theorem sim_forC {scs : List (Scope ν)} {c u : Expr} {body : Stmt} {fc : σ → Option Bool}
    (hc : SimC Δ scs c fc) {mu : SM σ ρ Unit} (hu : SimEff Δ scs u mu) {mb : SM σ ρ Unit}
    (hb : Sim Δ scs body mb scs (· = scs)) (μ : σ → Nat) :
    Sim Δ scs (.for none (some c) (some u) body) (SM.forLoop [] μ (SM.lift fc) mu mb) scs (· = scs) := by
  intro E es s₀ σ₀ hr₀ hns₀
  let R := SM.forLoop [] μ (SM.lift fc) mu mb s₀
  let Q := outPost Δ (E :: es) scs (· = scs) R
  let I : Nat → EnvLoc → State → Prop := fun n env st => env = E ∧ ∃ s, μ s = n ∧
    Rep Δ (E :: es) scs s st ∧ SM.forLoop [] μ (SM.lift fc) mu mb s = R
  refine evalStmt_labeled (evalLabeled_for (forBody_iter_rule (Q := Q) (names := []) I ?_ (μ s₀) E σ₀
    ⟨rfl, s₀, rfl, hr₀, rfl⟩))
  intro n env st ⟨henv, s, hn, ⟨L, hr⟩, hR⟩
  subst henv
  have hR' := hR
  rw [SM.forLoop_eq] at hR'
  cases hf : fc s with
  | none => simp [SM.lift, hf] at hR'; exact absurd hR'.symm hns₀
  | some bv =>
    refine Total.mono (hc L env es s st bv hr hf) (fun v st ⟨hv, hr⟩ => ?_) (fun _ _ h => h.elim)
    dsimp only
    rw [hv]
    simp only [SM.lift, hf] at hR'
    cases bv
    · simp only at hR' ⊢
      show (outPost Δ (env :: es) scs (· = scs) R).normal st
      rw [← hR']; exact ⟨L, hr⟩
    · have hc' : SM.lift (ρ := ρ) fc s = .ok true s := by simp [SM.lift, hf]
      have hnb : mb s ≠ .stuck := by
        intro e; rw [forLoop_step hc', e] at hR; exact hns₀ (by simp [SM.afterBody] at hR; exact hR.symm)
      refine Total.mono (hb env es s st ⟨L, hr⟩ hnb) (fun cpl st' hcpl => ?_) (fun v st' hv => ?_)
      · refine forBody_post rfl hns₀ hR hc' (fun _ _ h => h) (fun _ _ _ h => h) ?_
          (fun s₂ st' hrep hne => hu.ok_or_stuck hne hrep) hcpl
        · intro s₂ st₂ hrep hne hok
          refine ⟨env, st₂, by simp [perIterationEnv], ?_⟩
          refine Total.mono (hu env es s₂ st₂ hrep hne) (fun _ st₃ ⟨s₃, hs₃, hrep₃⟩ => ?_) (fun _ _ h => h.elim)
          obtain ⟨hlt, hR₃⟩ := hok s₃ hs₃
          exact ⟨μ s₃, hn ▸ hlt, rfl, s₃, rfl, hrep₃, hR₃⟩
      · cases hm : mb s <;> rw [hm] at hv <;> simp only [outPost, StmtPost.post, StmtPost.loopBody] at hv ⊢
        · rw [forLoop_step hc', hm] at hR
          simp only [SM.afterBody] at hR
          simp only [Q, ← hR, outPost]; exact hv
        · exact absurd hm hnb

omit [DecidableEq ν] in
/-- `for (; c; u) b` with the measure `μ`. -/
theorem sim_for {scs : List (Scope ν)} {c u : Expr} {body : Stmt} {fc : σ → Option Bool}
    (hc : SimPure Δ scs c fc) {mu : SM σ ρ Unit} (hu : SimEff Δ scs u mu) {mb : SM σ ρ Unit}
    (hb : Sim Δ scs body mb scs (· = scs)) (μ : σ → Nat) :
    Sim Δ scs (.for none (some c) (some u) body) (SM.forLoop [] μ (SM.lift fc) mu mb) scs (· = scs) :=
  sim_forC (cond_pure hc) hu hb μ

/-- `for (let j = e; c; u) b` with the measure `μ`: the loop scope is a record of its own, copied
for every iteration. -/
theorem sim_for_letC {scs : List (Scope ν)} {j : Slot ν} (hjm : j.mutable = true) (hji : j.init = false)
    (hnd : ("arguments" :: "this" :: names ([j] :: scs)).Nodup) {α : Type} [Slotted α] {e : Expr}
    {fe : σ → Option α} (he : SimPure Δ ([j] :: scs) e fe) (upd : σ → α → σ)
    (hval : ∀ s a, Vars.val (upd s a) j.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ j.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hcl : ∀ n c, e ≠ .class n c)
    {c u : Expr} {body : Stmt} {fc : σ → Option Bool}
    (hc : SimC Δ ([{ j with init := true }] :: scs) c fc) {mu : SM σ ρ Unit}
    (hu : SimEff Δ ([{ j with init := true }] :: scs) u mu) {mb : SM σ ρ Unit}
    (hb : Sim Δ ([{ j with init := true }] :: scs) body mb ([{ j with init := true }] :: scs)
      (· = [{ j with init := true }] :: scs)) (μ : σ → Nat) :
    Sim Δ scs (.for (some (.decl .let [(.ident (VarNames.name j.var), some e)])) (some c) (some u) body)
      (SM.seq (SM.step fun s => (fe s).map (upd s)) (SM.forLoop [] μ (SM.lift fc) mu mb)) scs (· = scs) := by
  intro E es s₀ σ₀ ⟨L, hr⟩ hns
  let jI : Slot ν := { j with init := true }
  have hinit : ∃ a, fe s₀ = some a := by
    cases h : fe s₀ with
    | none => simp [SM.seq, SM.bind, SM.step, h] at hns
    | some a => exact ⟨a, rfl⟩
  obtain ⟨a, ha⟩ := hinit
  have hseq : (SM.seq (SM.step fun s => (fe s).map (upd s)) (SM.forLoop [] μ (SM.lift fc) mu mb)) s₀ =
      SM.forLoop [] μ (SM.lift fc) mu mb (upd s₀ a) := by simp [SM.seq, SM.bind, SM.step, ha]
  rw [hseq] at hns ⊢
  let R := SM.forLoop [] μ (SM.lift fc) mu mb (upd s₀ a)
  let Q := outPost Δ (E :: es) scs (· = scs) R
  -- entering the loop scope
  have hun : ∀ sl ∈ [j], sl.init = false := by simp [hji]
  have hr₂ := hr.push [j] hun hnd
  have hrec : ({ (({ outer := some E } : EnvRec)) with
      vars := ([] : List (String × Binding)) ++ [VarNames.name j.var].map fun x => (x, (⟨none, true⟩ : Binding)) } : EnvRec) =
      blockRec ([j].map (bindingOf L s₀)) E := by
    simp [blockRec, bindingOf, hji, hjm]
  -- the declaration
  obtain ⟨ev, ok⟩ := he L σ₀.envs.size (E :: es) s₀ _ a hr₂ ha
  obtain ⟨r, hrE, hlk, hr₃⟩ := hr₂.declare (sl := j) (by simp) hji (hother s₀ a) (hrand s₀ a) (by rw [hval]; exact Slotted.scalar a)
    (by rw [hval]; exact (Slotted.ok_iff a).2 ok)
  have hjs : Scope.initSlot [j] j.var = [jI] := by simp [Scope.initSlot, jI]
  rw [hjs, hval, Slotted.enc_toS] at hr₃
  -- the iterations
  let I : Nat → EnvLoc → State → Prop := fun n env st => ∃ s, μ s = n ∧
    Rep Δ (env :: E :: es) ([jI] :: scs) s st ∧ SM.forLoop [] μ (SM.lift fc) mu mb s = R
  have hall : ∀ sl ∈ [jI], sl.init = true ∧ sl.mutable = true := by simp [jI, hjm]
  have hiter : ∀ n env st, I n env st → Total (forBody · env [] [VarNames.name j.var] (some c) (some u) body) Q.post st := by
    refine forBody_iter_rule (Q := Q) I ?_
    intro n env st ⟨s, hn, ⟨L', hr'⟩, hR⟩
    have hR' := hR
    rw [SM.forLoop_eq] at hR'
    cases hf' : fc s with
    | none => simp [SM.lift, hf'] at hR'; exact absurd hR'.symm hns
    | some bv =>
      refine Total.mono (hc L' env (E :: es) s st bv hr' hf') (fun v st ⟨hv, hr'⟩ => ?_) (fun _ _ h => h.elim)
      dsimp only
      rw [hv]
      simp only [SM.lift, hf'] at hR'
      cases bv
      · simp only at hR' ⊢
        show (outPost Δ (E :: es) scs (· = scs) R).normal st
        rw [← hR']; exact ⟨L', hr'.tail⟩
      · have hc' : SM.lift (ρ := ρ) fc s = .ok true s := by simp [SM.lift, hf']
        have hnb : mb s ≠ .stuck := by
          intro e; rw [forLoop_step hc', e] at hR; exact hns (by simp [SM.afterBody] at hR; exact hR.symm)
        refine Total.mono (hb env (E :: es) s st ⟨L', hr'⟩ hnb) (fun cpl st' hcpl => ?_) (fun v st' hv => ?_)
        · refine forBody_post rfl hns hR hc' (fun _ _ ⟨L'', h⟩ => ⟨L'', h.tail⟩) (fun _ _ _ h => h.tail) ?_
            (fun s₂ st' hrep hne => hu.ok_or_stuck hne hrep) hcpl
          intro s₂ st₂ ⟨L₂, hrep⟩ hne hok
          obtain ⟨hrun, hrep'⟩ := hrep.copy hall (by simp)
          refine ⟨_, _, hrun, ?_⟩
          refine Total.mono (hu _ (E :: es) s₂ _ ⟨L₂, hrep'⟩ hne) (fun _ st₃ ⟨s₃, hs₃, hrep₃⟩ => ?_)
            (fun _ _ h => h.elim)
          obtain ⟨hlt, hR₃⟩ := hok s₃ hs₃
          exact ⟨μ s₃, hn ▸ hlt, s₃, rfl, hrep₃, hR₃⟩
        · cases hm : mb s <;> rw [hm] at hv <;> simp only [outPost, StmtPost.post, StmtPost.loopBody] at hv ⊢
          · rw [forLoop_step hc', hm] at hR
            simp only [SM.afterBody] at hR
            simp only [Q, ← hR, outPost]
            obtain ⟨ht, L'', x, hx, hL⟩ := hv
            subst hx
            exact ⟨ht, L'', scs, rfl, hL.tail⟩
          · exact absurd hm hnb
  -- assembling the statement
  apply evalStmt_labeled
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalLabeled, Pattern.boundNames, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, decide_true, ↓reduceIte, bind_assoc]
  refine Total.bind_step (fun _ => run_allocEnv _) ?_
  refine Total.bind_step (fun _ => run_forIn_declare σ₀ true [VarNames.name j.var] { outer := some E } (by simp)
    (fun _ _ => rfl)) ?_
  rw [hrec]
  apply Total.bind
  refine evalDecls_cons (by decide) ?_
  refine Total.of_converges (evalNamed_P ev hf hcl) (bindPattern_ident hrE hlk (evalDecls_nil ?_))
  apply Total.of_succ
  change Total (fun k => perIterationEnv σ₀.envs.size [VarNames.name j.var] >>= fun env =>
    forBody k env [] [VarNames.name j.var] (some c) (some u) body) Q.post _
  obtain ⟨hrun, hr₄⟩ := hr₃.copy hall (by simp)
  have hnames : [jI].map (fun sl => VarNames.name sl.var) = [VarNames.name j.var] := rfl
  rw [hnames] at hrun
  refine Total.bind_step (fun _ => hrun) ?_
  exact hiter _ _ _ ⟨upd s₀ a, rfl, ⟨L, hr₄⟩, rfl⟩

/-- `for (let j = e; c; u) b` with the measure `μ`: the loop scope is a record of its own, copied
for every iteration. -/
theorem sim_for_let {scs : List (Scope ν)} {j : Slot ν} (hjm : j.mutable = true) (hji : j.init = false)
    (hnd : ("arguments" :: "this" :: names ([j] :: scs)).Nodup) {α : Type} [Slotted α] {e : Expr}
    {fe : σ → Option α} (he : SimPure Δ ([j] :: scs) e fe) (upd : σ → α → σ)
    (hval : ∀ s a, Vars.val (upd s a) j.var = Slotted.toS a)
    (hother : ∀ s a y, y ≠ j.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hcl : ∀ n c, e ≠ .class n c)
    {c u : Expr} {body : Stmt} {fc : σ → Option Bool}
    (hc : SimPure Δ ([{ j with init := true }] :: scs) c fc) {mu : SM σ ρ Unit}
    (hu : SimEff Δ ([{ j with init := true }] :: scs) u mu) {mb : SM σ ρ Unit}
    (hb : Sim Δ ([{ j with init := true }] :: scs) body mb ([{ j with init := true }] :: scs)
      (· = [{ j with init := true }] :: scs)) (μ : σ → Nat) :
    Sim Δ scs (.for (some (.decl .let [(.ident (VarNames.name j.var), some e)])) (some c) (some u) body)
      (SM.seq (SM.step fun s => (fe s).map (upd s)) (SM.forLoop [] μ (SM.lift fc) mu mb)) scs (· = scs) :=
  sim_for_letC hjm hji hnd he upd hval hother hrand hf hcl (cond_pure hc) hu hb μ

end forLoops

end JS.Shallow
