import JS.Shallow.Alloc

/-!
# Array destructuring

`const [h, ...t] = a;` for an array variable `a`: through the iterator protocol, `h` is the first
element and `t` a new array of the others.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

theorem State.with_envs_eq {s : State} {A : Array EnvRec} (h : s.envs = A) : { s with envs := A } = s := by
  subst h; rfl

/-- A world whose objects are those of a later world `σ` and whose records are those of `st`. -/
theorem World.revertEnvs {st σ : State} (hw : World st) (hwσ : World σ) (hk : Kept st σ)
    (hs : σ.envs.size = st.envs.size) : World { σ with envs := st.envs } := by
  have hx : Extends st { σ with envs := st.envs } :=
    ⟨hk.objs_size, Nat.le_refl _, hk.obj, fun _ _ => rfl, hk.intrinsics, hk.globalEnv⟩
  refine hw.of_extends hx ⟨fun l o hl => ?_, fun e r he => ?_⟩
  · exact ObjWF.mono (s := σ) (Nat.le_refl _) (by simp [hs]) (hwσ.cells.objs l o hl)
  · exact EnvWF.mono (s := st) hk.objs_size (hw.cells.envs e r he)

theorem lookup_updateVars_ne {vars : List (String × Binding)} {x y : String} {b : Binding} (h : y ≠ x) :
    (updateVars vars x b).lookup y = vars.lookup y := by
  induction vars with
  | nil => rfl
  | cons p vars ih =>
    obtain ⟨z, b'⟩ := p
    simp only [updateVars, List.map_cons] at ih ⊢
    by_cases hz : z = x
    · subst hz
      have : (y == z) = false := beq_false_of_ne h
      simp [List.lookup, this, ih]
    · simp only [hz, ↓reduceIte, List.lookup]
      split <;> simp_all

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [DecidableEq ν] [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

/-- The head and the rest of a nonempty array. -/
@[inline] def headTail {α : Type} (a : Array α) : Option (α × Array α) :=
  if h : 0 < a.size then some (a[0], a.extract 1 a.size) else none

/-- `let [h, ...t] = a;` or `const [h, ...t] = a;` for a nonempty array variable `a`: `h` and `t` are
variables of the innermost scope. -/
theorem sim_declHeadTail {α : Type} [Prim α] {kind : DeclKind} (hk : kind ≠ .var) {sc : Scope ν}
    {sh stl : Slot ν} (hsh : sh ∈ sc) (hstl : stl ∈ sc) (hunh : sh.init = false) (hunt : stl.init = false)
    (hne : sh.var ≠ stl.var) {sa : Slot ν} (hsa : sa ∈ (sc :: scs).flatten) (hai : sa.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sa.var = .arr ((get s).toList.map Enc.enc))
    (toS : α → SVal) (henc : ∀ a l, (toS a).enc l = Enc.enc a) (hscal : ∀ a, (toS a).isObj = false)
    (hok : ∀ a, (toS a).Ok)
    (updH : σ → α → σ) (hvalH : ∀ s a, Vars.val (updH s a) sh.var = toS a)
    (hotherH : ∀ s a y, y ≠ sh.var → Vars.val (updH s a) y = Vars.val s y)
    (hrandH : ∀ s a, Vars.rand (updH s a) = Vars.rand s)
    (updT : σ → Array α → σ) (hvalT : ∀ s a, Vars.val (updT s a) stl.var = .arr (a.toList.map Enc.enc))
    (hotherT : ∀ s a y, y ≠ stl.var → Vars.val (updT s a) y = Vars.val s y)
    (hrandT : ∀ s a, Vars.rand (updT s a) = Vars.rand s)
    (hpin : stl.var ∉ Δ.pins.map Prod.fst) (hfvt : stl.var ∉ Δ.frozenVars) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs)
      (.decl kind [(.array [some (.ident (VarNames.name sh.var))] (some (.ident (VarNames.name stl.var))),
        some (.ident (VarNames.name sa.var)))])
      (SM.step fun s => (headTail (get s)).map fun p => updT (updH s p.1) p.2)
      ((sc.initSlot sh.var).initSlot stl.var :: scs) A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨⟨v0, tl⟩, hht, rfl⟩ := hs'
  simp only [headTail] at hht
  split at hht <;> cases hht
  rename_i hpos
  have hm : (SM.step (ρ := ρ) fun s => (headTail (get s)).map fun p => updT (updH s p.1) p.2) s =
      .ok () (updT (updH s (get s)[0]) ((get s).extract 1 (get s).size)) := by
    simp [SM.step, headTail, hpos]
  rw [hm]
  -- the array and its iteration
  obtain ⟨vals, hvals⟩ : ∃ vals, vals = (get s).toList.map (Enc.enc : α → Value) := ⟨_, rfl⟩
  have hl := hr.read_obj hsa hai (hget s) rfl
  have hd : DenseArray st (L sa.var) vals := hvals ▸ hr.holds ⟨sa, hsa, rfl, hai⟩ (hget s) rfl
  have hw := hr.world
  have hlen := hd.length_le hw
  have hne0 : 0 < vals.length := by simpa [hvals] using hpos
  have hv0 : vals[0] = Enc.enc (get s)[0] := by subst hvals; simp
  obtain ⟨r, σA, -, hgetI, hitA, heA, hhA⟩ := run_getIterator hw (Kept.refl st) hw.cells hd
  obtain ⟨σB, -, hstepB, hitB, heB, hhB⟩ := hitA.step hne0
  -- the record of the innermost scope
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
  have hlkh := hlk sh hsh hunh
  have hnames : VarNames.name stl.var ≠ VarNames.name sh.var := fun e =>
    hne (congrArg Slot.var (slot_eq_of_name hnd.2.1 hsh hstl e.symm))
  have hRB : σB.env? E = some rE := by simp only [State.env?, heB, heA]; exact hrE
  have hglob : E ≠ st.globalEnv := by
    obtain ⟨g, -, -, -, hg, -⟩ := hr.realmWorld.realm.math
    have := lt_of_env? hg
    rw [hr.realm.globalEnv]
    have := hr.chain.fenv_le; have := hr.fresh; have := hr.realm_s₀.envs_size; lomega
  have hvalid0 : (Enc.enc (get s)[0] : Value).Valid σB := Prim.valid _ _
  generalize hσC : writeBinding σB E rE (VarNames.name sh.var) ⟨some (Enc.enc (get s)[0]), sh.mutable⟩ = σC
  have hitC : Iterating st σC r (L sa.var) vals 1 := by
    rw [← hσC]; exact hitB.write hRB hglob fun w hw' => by cases hw'; exact hvalid0
  obtain ⟨σD, hlistD, hcD, hkD, heD, hhD⟩ := hitC.toList
  let R' : EnvRec := { rE with vars := updateVars rE.vars (VarNames.name sh.var) ⟨some (Enc.enc (get s)[0]), sh.mutable⟩ }
  have hlt : E < σB.envs.size := by rw [heB, heA]; exact lt_of_env? hrE
  have hRD : σD.env? E = some R' := by
    have : σD.env? E = σC.env? E := by simp [State.env?, heD]
    rw [this, ← hσC, writeBinding_env?]
    simp [hlt]; rfl
  have hlkt : R'.vars.lookup (VarNames.name stl.var) = some ⟨none, stl.mutable⟩ := by
    simp only [R']; rw [lookup_updateVars_ne hnames]; exact hlk stl hstl hunt
  generalize hσE : ({ σD with objs := σD.objs.push (denseArray σD.intrinsics.arrayPrototype (vals.drop 1)) } : State) = σE
  generalize hσF : writeBinding σE E R' (VarNames.name stl.var) ⟨some (.object σD.objs.size), stl.mutable⟩ = σF
  have hrun : ∀ k, vals.length ≤ k →
      run (bindPattern (k + 2) E .init (.array [some (.ident (VarNames.name sh.var))]
        (some (.ident (VarNames.name stl.var)))) (.object (L sa.var))) st = (.ok ⟨⟩, σF) := by
    intro k hk'
    simp only [bindPattern, List.forIn_cons, List.forIn_nil, stepUnlessDone, closeUnlessDone, bind_assoc,
      pure_bind, Bool.false_eq_true, ↓reduceIte, run_bind, hgetI k, hstepB k, run_pure, closeIfAbrupt,
      run_tryCatch, run_initializeBinding hRB hlkh, hv0, hσC]
    have hRE : σE.env? E = some R' := by rw [← hσE]; exact hRD
    rw [hlistD (k + 1) k (by lomega)]
    have hlen' : (vals.drop 1).length ≤ 2^32 - 1 := by simp; omega
    simp only [run_allocArray hlen', hσE, run_initializeBinding hRE hlkt, hσF]
  -- the state after the declaration
  have hwD : World σD := hw.of_kept hkD hcD
  have hkB : Kept st σB := hitB.kept
  have htl : vals.drop 1 = ((get s).extract 1 (get s).size).toList.map Enc.enc := by
    subst hvals
    rw [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop,
      List.take_of_length_le (by simp)]
  have hcE : CellsWF σE := by
    rw [← hσE]
    refine hcD.pushObj (ObjWF.denseArray hwD.arrayPrototype_lt (by simp; lomega) fun w hw' => ?_)
    rw [htl] at hw'
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw'
    exact Prim.valid x _
  have hRE : σE.env? E = some R' := by rw [← hσE]; exact hRD
  have hkF : Kept st σF := by
    rw [← hσF, ← hσE]; exact (hkD.pushObj _).write hglob _ _ _
  have hcF : CellsWF σF := by
    rw [← hσF]; exact hcE.write hRE fun w hw' => by cases hw'; rw [← hσE]; simp [Value.Valid]
  have hwF : World σF := hw.of_kept hkF hcF
  have hEnvF : σF.envs = (st.envs.set! E R').set! E
      { R' with vars := updateVars R'.vars (VarNames.name stl.var) ⟨some (.object σD.objs.size), stl.mutable⟩ } := by
    rw [← hσF, ← hσE]; simp only [writeBinding, heD, ← hσC, heB, heA]; rfl
  have hsize : σF.envs.size = st.envs.size := by rw [hEnvF]; simp
  have hwX := World.revertEnvs hw hwF hkF hsize
  have hxX : Extends st { σF with envs := st.envs } :=
    ⟨hkF.objs_size, Nat.le_refl _, hkF.obj, fun _ _ => rfl, hkF.intrinsics, hkF.globalEnv⟩
  have hrX := hr.extend hwX hxX (by
    show σF.host = st.host
    rw [← hσF, ← hσE]; show σD.host = st.host
    rw [hhD, ← hσC]; show σB.host = st.host
    rw [hhB, hhA])
  -- the head
  obtain ⟨r1, hr1, -, hrY⟩ := hrX.declare hsh hunh (s' := updH s (get s)[0]) (hotherH s _) (hrandH s _)
    (by rw [hvalH]; exact hscal _) (by rw [hvalH]; exact hok _)
  have hr1e : r1 = rE := by
    have : ({ σF with envs := st.envs } : State).env? E = st.env? E := rfl
    rw [this, hrE] at hr1; exact (Option.some.inj hr1).symm
  subst hr1e
  rw [hvalH, henc] at hrY
  -- the tail
  have hsc1 : stl ∈ sc.initSlot sh.var := by
    simp only [Scope.initSlot, List.mem_map]
    exact ⟨stl, hstl, by simp [show stl.var ≠ sh.var from fun e => hne e.symm]⟩
  have hdT : DenseArray σF σD.objs.size (((get s).extract 1 (get s).size).toList.map Enc.enc) := by
    rw [← htl, ← hσF, ← hσE]; simp [DenseArray, State.obj?]
  have hstD : st.objs.size ≤ σD.objs.size := hkD.objs_size
  have hlD : σD.objs.size < σF.objs.size := by rw [← hσF, ← hσE]; simp
  obtain ⟨r2, hr2, -, hrZ⟩ := hrY.declareAt (L' := updL L stl.var σD.objs.size) (sl := stl) hsc1 hunt
    (s' := updT (updH s (get s)[0]) ((get s).extract 1 (get s).size)) (hotherT _ _) (hrandT _ _)
    (fun y hy => by simp [updL, hy])
    (by rw [hvalT]; simp [updL, SVal.enc, Value.Valid, hlD])
    (by rw [hvalT]; trivial) (fun fs h => by rw [hvalT] at h; cases h)
    (fun _ => by
      rw [hvalT]
      simp only [updL, ↓reduceIte]
      refine ⟨by simpa [SVal.Holds, DenseArray, State.obj?, writeBinding] using hdT, by have := hr.realm.objs_size; omega,
        fun _ => .inl (by have := hr.keeps.objs_size; omega), fun _ => .inl (by have := hr.keeps.objs_size; omega), ?_, ?_,
        fun r hrr e => ?_, fun y hy hm => ?_⟩
      · intro y hy hoy _ e
        have hy' : Live (sc :: scs) y := by
          rcases Live.of_initSlot hy with rfl | hy'
          · rw [hvalH] at hoy; rw [hscal] at hoy; cases hoy
          · exact hy'
        have hoy' : (Vars.val s y).isObj = true := by
          by_cases hys : y = sh.var
          · subst hys; rw [hvalH] at hoy; rw [hscal] at hoy; cases hoy
          · rwa [hotherH s _ y hys] at hoy
        have := (hr.objs y hy' hoy').1.lt hoy'
        lomega
      · intro _ p hp e
        have := lt_of_obj? (hr.temps p hp).1
        lomega
      · have := (hr.recv r hrr).2.2.2.1.lt (isObj_of_inst (hr.recv r hrr).2.1)
        lomega
      · by_cases hys : y = sh.var
        · subst hys; rw [hvalH] at hm
          rw [SVal.fieldLocs_nil (by exact hscal _)] at hm; cases hm
        · have hyR : LiveR Δ (sc :: scs) y := by
            rcases hy with hy | hy
            · exact .inl ((Live.of_initSlot hy).resolve_left hys)
            · exact .inr hy
          rw [hotherH s _ y hys, hr.fieldLocs_eq (fun l hl => by simp only [writeBinding]; exact hkF.obj l hl) hyR] at hm
          have := hr.fieldLocs_lt hyR hm
          lomega)
    (fun _ => nestNew_flat (fun y hy hoy m hm => by
      have hy' : Live (sc :: scs) y := by
        rcases Live.of_initSlot hy with rfl | hy'
        · rw [hvalH] at hoy; rw [hscal] at hoy; cases hoy
        · exact hy'
      have hys : y ≠ sh.var := by
        rintro rfl; rw [hvalH] at hoy; rw [hscal] at hoy; cases hoy
      rw [hotherH s _ y hys] at hoy hm
      rw [SVal.inner_frame (hr.objs y hy' hoy).1 (fun k hk => by
        simpa [State.obj?, writeBinding] using hkF.obj k ((hr.objs y hy' hoy).1.lt hoy |> fun _ =>
          (show k < st.objs.size from by
            rcases List.mem_cons.1 hk with rfl | hk
            · exact (hr.objs y hy' hoy).1.lt hoy
            · rcases List.mem_append.1 hk with hk | hk
              · exact SVal.inner_lt (hr.objs y hy' hoy).1 k hk
              · exact SVal.frozen_lt (hr.objs y hy' hoy).1 k hk)))
        (by simp [writeBinding, hkF.intrinsics])] at hm
      have := SVal.inner_lt (hr.objs y hy' hoy).1 m hm
      simp only [updL, ↓reduceIte]; lomega) (by rw [hvalT]; rfl))
    (fun _ => frozenNew_flat hfvt (by rw [hvalT]; rfl) (by rw [hvalT]; rfl) (by rw [hvalT]; intro fs h; cases h) fun _ y hy m hm => by
      have hys : y ≠ sh.var := by
        rintro rfl
        rcases hm with ⟨-, ho, -⟩ | hm
        · rw [hvalH] at ho; rw [hscal] at ho; cases ho
        · rw [hvalH, SVal.frozen_of_not_obj (hscal _)] at hm; cases hm
      have hyR : LiveR Δ (sc :: scs) y := by
        rcases hy with hy | hy
        · exact .inl ((Live.of_initSlot hy).resolve_left hys)
        · exact .inr hy
      have hm' : FrozenAt Δ L s st y m := by
        unfold FrozenAt at hm ⊢
        rw [hotherH s _ y hys] at hm
        rwa [(hr.deps_eq (fun l hl => by simp only [writeBinding]; exact hkF.obj l hl)
          (by simp [writeBinding, hkF.intrinsics]) hyR).2.1] at hm
      have := hr.frozenAt_lt hyR hm'
      simp only [updL, ↓reduceIte]; lomega)
    (.inl hpin)
  have hr2e : r2 = R' := by
    rw [writeBinding_env?] at hr2
    simp only [↓reduceIte, show E < st.envs.size from lt_of_env? hrE] at hr2
    exact (Option.some.inj hr2).symm
  subst hr2e
  have hZ : writeBinding (writeBinding { σF with envs := st.envs } E r1 (VarNames.name sh.var)
      ⟨some (Enc.enc (get s)[0]), sh.mutable⟩) E R' (VarNames.name stl.var)
      ⟨some ((Vars.val (updT (updH s (get s)[0]) ((get s).extract 1 (get s).size)) stl.var).enc
        (updL L stl.var σD.objs.size stl.var)), stl.mutable⟩ =
      { σF with envs := ((st.envs.set! E R').set! E ({ R' with vars := updateVars R'.vars (VarNames.name stl.var) ⟨some (.object σD.objs.size), stl.mutable⟩ })) } := by
    rw [hvalT]
    simp only [writeBinding, updL, ↓reduceIte, SVal.enc]
    rfl
  rw [hZ, State.with_envs_eq hEnvF] at hrZ
  refine evalStmt_labeled (evalLabeled_decl (evalDecls_cons hk
    (evalNamed_expr (fun _ h => by cases h) (fun _ _ h => by cases h) (Total.evalPure (by simpa [evalPure] using hl) ?_))))
  refine ⟨(.ok ⟨⟩, σF), ⟨vals.length + 2, fun k hk' => ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by lomega⟩
    exact hrun k (by lomega)
  · exact evalDecls_nil ⟨_, hrZ⟩

end JS.Shallow
