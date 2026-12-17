import JS.Shallow.Destructure

/-!
# `for-of` loops

`for (x of a) b` over an array variable `a` that the body keeps unchanged: the iteration runs
the iterator protocol over the array object, whose iterator is a temporary of the body, and its
`next` method another; the body runs in a context that pins `a` to its object.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The context of the body of a `for-of` loop over the array variable `x` at `l`, with the
temporaries `ts`. -/
def Fn.forOfCtx (Δ : Fn ν) (x : ν) (l : Loc) (ts : List (Loc × Obj)) : Fn ν :=
  { Δ with pins := (x, l) :: Δ.pins, temps := ts ++ Δ.temps }

theorem Chain.changeFn {Δ Δ' : Fn ν} {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st Es scs) (hf : Δ'.fenv = Δ.fenv) (hrec : ∀ vars, Δ'.record vars = Δ.record vars) :
    Chain Δ' L s st Es scs := by
  induction h with
  | fn he => rw [← hf]; exact .fn (by rw [hf, hrec]; exact he)
  | blk he hlt _ ih => exact .blk he hlt ih

theorem SVal.Holds.ne_of_kind {st : State} {l m : Loc} {v : SVal} (h : v.Holds st l) (hv : v.isObj = true)
    {o : Obj} (hm : st.obj? m = some o) (hk : ∀ n, o.kind ≠ .array n true) (hk' : o.kind ≠ .ordinary)
    (hc : ∀ c, o.kind ≠ .closure c) : l ≠ m := by
  rintro rfl
  cases v with
  | arr vs => rw [show st.obj? l = _ from h] at hm; cases hm; exact hk _ rfl
  | record fs => rw [show st.obj? l = _ from h] at hm; cases hm; exact hk' rfl
  | records rs => obtain ⟨_, hd, _⟩ := h; rw [show st.obj? l = _ from hd] at hm; cases hm; exact hk _ rfl
  | fn => obtain ⟨o', c, ho', hc'⟩ := h; rw [ho'] at hm; cases hm; exact hc c hc'
  | nest N =>
    obtain ⟨_, hd⟩ := N.dense h l (List.mem_cons_self ..)
    rw [show st.obj? l = _ from hd] at hm; cases hm; exact hk _ rfl
  | inst fs => obtain ⟨_, _, _, hd, _⟩ := h; rw [hd] at hm; cases hm; exact hk' rfl
  | _ => simp [SVal.isObj] at hv

/-- The object fields of an instance are arrays and records, at other locations than objects of
other kinds. -/
theorem RepL.fieldLocs_ne_of_kind {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc}
    {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) {m m' : Loc}
    (hm : m ∈ (Vars.val s x).fieldLocs st (L x)) {o : Obj} (hm' : st.obj? m' = some o)
    (hk : ∀ n, o.kind ≠ .array n true) (hk' : o.kind ≠ .ordinary) : m ≠ m' := by
  rintro rfl
  cases hv : Vars.val s x with
  | inst fs =>
    have hd := h.holdsR hx (by rw [hv]; rfl)
    rw [hv] at hd hm
    obtain ⟨P, ls, -, ho, hf, -⟩ := hd
    rw [SVal.fieldLocs_inst ho] at hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    obtain ⟨hp, hob⟩ := List.mem_filter.1 hp
    have hfh := (hf p hp hob).1
    cases hpv : p.1.2 with
    | arr vs => rw [hpv] at hfh; rw [show st.obj? p.2 = _ from hfh] at hm'; cases hm'; exact hk _ rfl
    | record fs => rw [hpv] at hfh; rw [show st.obj? p.2 = _ from hfh] at hm'; cases hm'; exact hk' rfl
    | nest N =>
      rw [hpv] at hfh
      obtain ⟨_, hd⟩ := N.dense hfh.1 p.2 (List.mem_cons_self ..)
      rw [show st.obj? p.2 = _ from hd] at hm'; cases hm'; exact hk _ rfl
    | _ => rw [hpv] at hfh; exact hfh.elim
  | _ => rw [hv] at hm; simp [SVal.fieldLocs] at hm



namespace RepL

variable {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

theorem toForOf {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    {ts : List (Loc × Obj)}
    (ht : ∀ p ∈ ts, st.obj? p.1 = some p.2 ∧ ∀ y, Live scs y → (Vars.val s y).isObj = true → L y ≠ p.1)
    (hkind : ∀ p ∈ ts, (∀ n, p.2.kind ≠ .array n true) ∧ p.2.kind ≠ .ordinary ∧ ∀ c, p.2.kind ≠ .closure c) :
    RepL (Δ.forOfCtx x (L x) ts) L Es scs s st := by
  refine ⟨h.realmWorld, h.world, h.realm, h.keeps, h.realm_s₀, h.fresh, h.menv, h.chain.changeFn rfl fun _ => rfl,
    h.nodup, h.oks, fun y hy ho => ?_, h.distinct, fun p hp => ?_, fun p hp => ?_, fun y hy => ?_, fun r hr => ?_,
    fun y hy m hm => ?_, h.protos,
    h.frozen.transport (fun y hy => ⟨fun m hm => ⟨hy, hm⟩, fun ho hw => ⟨hy, rfl, ho, fun _ h => h, fun _ h => h, hw⟩⟩)
      fun m ⟨hr, hp⟩ => ⟨hr, hp.imp_right (Or.imp_left (List.mem_cons_of_mem _))⟩, h.host⟩
  rotate_left 3
  · obtain ⟨n1, n2⟩ := h.nest y hy
    refine ⟨fun m hm => ?_, n2⟩
    obtain ⟨a, b, d⟩ := n1 m hm
    refine ⟨a, fun hw => ⟨(b hw).1, fun p hp => ?_⟩, d⟩
    rcases List.mem_append.1 hp with hp | hp
    · rintro rfl
      have hoy : (Vars.val s y).isObj = true := by
        cases hb : (Vars.val s y).isObj
        · rw [SVal.inner_scalar hb] at hm; cases hm
        · rfl
      exact SVal.not_mem_inner (h.objs y hy hoy).1 (ht p hp).1 (hkind p hp).1 hm
    · exact (b hw).2 p hp
  rotate_left 2
  · obtain ⟨h1, h2, h3, h4⟩ := h.objs y hy ho
    exact ⟨h1, h2, h3, fun hfv => (h4 hfv).imp_right fun h => List.mem_cons_of_mem _ h⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · exact h.pins p hp
  · rcases List.mem_append.1 hp with hp | hp
    · exact ⟨(ht p hp).1, fun y hy ho _ => (ht p hp).2 y hy ho⟩
    · exact h.temps p hp
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun p hp => ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h4.ne_of_kind (isObj_of_inst h2) (ht p hp).1 (hkind p hp).1 (hkind p hp).2.1 (hkind p hp).2.2
    · exact h8 p hp
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hy m hm
    refine ⟨h1, h2, h3, h4, fun p hp => ?_, h6⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h.fieldLocs_ne_of_kind hy hm (ht p hp).1 (hkind p hp).1 (hkind p hp).2.1
    · exact h5 p hp

theorem ofForOf {Es : List EnvLoc} {scs : List (Scope ν)} {x : ν} {l : Loc} {ts : List (Loc × Obj)}
    (h : RepL (Δ.forOfCtx x l ts) L Es scs s st) (hl : Δ.s₀.objs.size ≤ l ∨ l ∈ Δ.pins.map Prod.snd) :
    RepL Δ L Es scs s st ∧ L x = l ∧ ∀ p ∈ ts, st.obj? p.1 = some p.2 ∧
      ∀ y, Live scs y → (Vars.val s y).isObj = true → y ∈ Δ.writable → L y ≠ p.1 := by
  refine ⟨⟨h.realmWorld, h.world, h.realm, h.keeps, h.realm_s₀, h.fresh, h.menv, h.chain.changeFn rfl fun _ => rfl,
    h.nodup, h.oks,
    fun y hy ho => ?_, h.distinct, fun p hp => h.pins p (List.mem_cons_of_mem _ hp),
    fun p hp => h.temps p (List.mem_append_right _ hp),
    h.nest.transport (fun x hx ho => ⟨hx, ho, rfl, rfl⟩) rfl rfl rfl fun p hp => List.mem_append_right _ hp,
    fun r hr => ?_, fun y hy m hm => ?_, h.protos,
    h.frozen.transport (fun y hy => ⟨fun m hm => ⟨hy, hm⟩, fun ho hw => ⟨hy, rfl, ho, fun _ h => h, fun _ h => h, hw⟩⟩)
      fun m ⟨hr, hp⟩ => ⟨hr, by
        rcases hp with hp | hp | hp
        · exact .inl hp
        · simp only [Fn.forOfCtx, List.map_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · rcases hl with hl | hl
            · exact .inl hl
            · exact .inr (.inl hl)
          · exact .inr (.inl hp)
        · exact .inr (.inr hp)⟩, h.host⟩,
    h.pins _ (List.mem_cons_self ..), fun p hp => h.temps p (List.mem_append_left _ hp)⟩
  rotate_left
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    exact ⟨h1, h2, h3, h4, h5, h6, h7, fun p hp => h8 p (List.mem_append_right _ hp)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hy m hm
    exact ⟨h1, h2, h3, h4, fun p hp => h5 p (List.mem_append_right _ hp), h6⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.objs y hy ho
  refine ⟨h1, h2, h3, fun hfv => ?_⟩
  rcases h4 hfv with h4 | h4
  · exact .inl h4
  · simp only [Fn.forOfCtx, List.map_cons, List.mem_cons] at h4
    rcases h4 with h4 | h4
    · rw [h4]; exact hl
    · exact .inr h4

/-- A later world whose objects are those of `st` except at `it`, which holds no object of the
variables, temporaries or caller, and at new locations. -/
theorem setOther {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {st' : State}
    (hw : World st') (he : st'.envs = st.envs) (hsize : st.objs.size ≤ st'.objs.size)
    (hint : st'.intrinsics = st.intrinsics) (hglob : st'.globalEnv = st.globalEnv) {it : Loc}
    (hobj : ∀ l, l < st.objs.size → l ≠ it → st'.obj? l = st.obj? l)
    (hvar : ∀ x, Live scs x → (Vars.val s x).isObj = true → L x ≠ it)
    (htmp : ∀ p ∈ Δ.temps, p.1 ≠ it) (hs₀ : Δ.s₀.objs.size ≤ it)
    (hrec : ∀ fs, st.obj? it ≠ some (recordObject st.intrinsics.objectPrototype fs))
    (hrv : ∀ r, Δ.recv = some r → L r ≠ it) (hin : ∀ x, LiveR Δ scs x → it ∉ (Vars.val s x).fieldLocs st (L x))
    (harr : ∀ o, st.obj? it = some o → ∀ n, o.kind ≠ .array n true)
    (hhost : st'.host = st.host) :
    RepL Δ L Es scs s st' := by
  have henv : ∀ e, st'.env? e = st.env? e := fun e => by simp [State.env?, he]
  have hrealm := h.realm_s₀.objs_size
  have hobj' : ∀ k, k < st.objs.size → k ∉ [it] → st'.obj? k = st.obj? k := fun k hk hn => hobj k hk (by simpa using hn)
  have hit : ∀ x, Live scs x → (Vars.val s x).isObj = true → it ∉ (Vars.val s x).inner st (L x) := by
    intro x hx ho hm
    obtain ⟨vs, hd⟩ := SVal.inner_dense (h.objs x hx ho).1 it hm
    exact harr _ hd _ rfl
  have hitR : ∀ x, LiveR Δ scs x → (Vars.val s x).isObj = true → it ∉ (Vars.val s x).inner st (L x) := by
    rintro x (hx | hx) ho
    · exact hit x hx ho
    · obtain ⟨fs, hfs⟩ := (h.recv x hx).2.1; rw [hfs]; exact List.not_mem_nil
  have hkeep : ∀ x, LiveR Δ scs x → (Vars.val s x).isObj = true → (Vars.val s x).Holds st (L x) → L x ≠ it →
      (Vars.val s x).Holds st' (L x) :=
    fun x hx ho hv hl => hv.frame hobj' hint (by simpa using hl)
      (fun _ _ m hm fs => by simp at hm; subst hm; exact hrec fs) (fun m hm => by simp at hm; subst hm; exact hitR x hx ho)
      (fun m hm => by simp at hm; subst hm; exact hin x hx)
      (fun m hm hz => by
        simp at hm; subst hm
        obtain ⟨vs, hd⟩ := SVal.frozen_dense hv _ hz
        exact harr _ hd _ rfl)
  have hneR : ∀ x, LiveR Δ scs x → (Vars.val s x).isObj = true → L x ≠ it := by
    rintro x (hx | hx) ho
    · exact hvar x hx ho
    · exact hrv x hx
  have hin' : ∀ x, LiveR Δ scs x → (Vars.val s x).fieldLocs st' (L x) = (Vars.val s x).fieldLocs st (L x) := by
    intro x hx
    cases hv : Vars.val s x with
    | inst fs =>
      have hd := h.holdsR hx (by rw [hv]; rfl)
      rw [hv] at hd
      exact SVal.fieldLocs_kept (hobj _ (hd.lt rfl) (hneR x hx (by rw [hv]; rfl)))
    | _ => rfl
  have hinE : ∀ x, Live scs x → (Vars.val s x).inner st' (L x) = (Vars.val s x).inner st (L x) := by
    intro x hx
    by_cases ho : (Vars.val s x).isObj = true
    · refine SVal.inner_frame (h.objs x hx ho).1 (fun m hm => hobj m ?_ ?_) hint
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact (h.objs x hx ho).1.lt ho
        · rcases List.mem_append.1 hm with hm | hm
          · exact SVal.inner_lt (h.objs x hx ho).1 m hm
          · exact SVal.frozen_lt (h.objs x hx ho).1 m hm
      · rintro rfl
        rcases List.mem_cons.1 hm with hm | hm
        · exact hvar x hx ho hm.symm
        · rcases List.mem_append.1 hm with hm | hm
          · exact hit x hx ho hm
          · obtain ⟨vs, hd⟩ := SVal.frozen_dense (h.objs x hx ho).1 _ hm
            exact harr _ hd _ rfl
    · simp only [SVal.inner_scalar (by simpa using ho)]
  refine ⟨h.realmWorld, hw, ⟨Nat.le_trans h.realm.objs_size hsize, by rw [he]; exact h.realm.envs_size,
      fun l hl => ?_, fun e he' => (henv e).trans (h.realm.env e he'), hint.trans h.realm.intrinsics,
      hglob.trans h.realm.globalEnv⟩, ?_, h.realm_s₀, h.fresh, h.menv,
    h.chain.extend fun e _ => henv e, h.nodup, h.oks, fun x hx ho => ?_, h.distinct, h.pins, fun p hp => ?_,
    h.nest.of_objs hinE, fun r hr => ?_, fun x hx m hm => ?_, fun p hp hx fs hfs => ?_, ?_,
    h.host.congr hhost⟩
  rotate_right
  · refine h.frozenOk_of_deps fun x hx ho => SVal.deps_frame (h.holdsR hx ho)
      (fun k hk => hobj k (SVal.deps_lt (h.holdsR hx ho) ho k hk) fun e => ?_) hint
    subst e
    rcases List.mem_cons.1 hk with hk | hk
    · exact hneR x hx ho hk.symm
    · rcases List.mem_append.1 hk with hk | hk
      · rcases List.mem_append.1 hk with hk | hk
        · exact hitR x hx ho hk
        · obtain ⟨vs, hd⟩ := SVal.frozen_dense (h.holdsR hx ho) _ hk
          exact harr _ hd _ rfl
      · exact hin x hx hk
  · rw [hobj l (Nat.lt_of_lt_of_le hl h.realm.objs_size) (by lomega)]; exact h.realm.obj l hl
  · refine ⟨Nat.le_trans h.keeps.objs_size hsize, by rw [he]; exact h.keeps.envs_size, fun l hl ho => ?_,
      fun e he' => (henv e).trans (h.keeps.env e he'), hint.trans h.keeps.intrinsics, hglob.trans h.keeps.globalEnv,
      fun l hl => ?_⟩
    · rw [hobj l (Nat.lt_of_lt_of_le hl h.keeps.objs_size) (by lomega)]; exact h.keeps.obj l hl ho
    · simp only [protoOf, hobj l (Nat.lt_of_lt_of_le hl h.keeps.objs_size) (by lomega)]; exact h.keeps.proto l hl
  · obtain ⟨h1, h2, h3, h4⟩ := h.objs x hx ho
    exact ⟨hkeep x (.inl hx) ho h1 (hvar x hx ho), h2, h3, h4⟩
  · obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by rw [hobj p.1 (lt_of_obj? h1) (htmp p hp)]; exact h1, h3⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.recv r hr
    exact ⟨h1, h2, h3, hkeep r (.inr hr) (isObj_of_inst h2) h4 (hrv r hr), h5⟩
  · rw [hin' x hx] at hm
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner x hx m hm
    refine ⟨h1, h2, h3, fun y hy hne => by rw [hin' y hy]; exact h4 y hy hne, h5, fun y hy => ?_⟩
    rcases hy with hy | hy
    · rw [hinE y hy]; exact h6 y (.inl hy)
    · obtain ⟨fs, hfs⟩ := (h.recv y hy).2.1; rw [hfs]; exact List.not_mem_nil
  · have := h.protos p hp hx fs hfs
    have hlt : L p.1 < st.objs.size := by
      simp only [protoOf, Option.bind_eq_some_iff] at this
      obtain ⟨o, ho, -⟩ := this; exact lt_of_obj? ho
    simp only [protoOf, hobj _ hlt (hneR p.1 hx (by rw [hfs]; rfl))]
    exact this

end RepL

/-- The postcondition of the body of a `for-of` loop at element `i`: normal completion and
`continue` go on to element `i + 1`; other completions end the loop, after which the iterator
is closed. -/
def forOfPost (I : Nat → State → Prop) (it : State → Prop) (Q : StmtPost) (i : Nat) : StmtPost :=
  ⟨I (i + 1), fun v s => it s ∧ Q.ret v s,
    fun lb s => it s ∧ (match lb with | none => Q.normal s | some _ => Q.brk lb s),
    fun lb s => match lb with | none => I (i + 1) s | some _ => it s ∧ Q.cont lb s, fun _ _ => False⟩

/-- A dense-array iteration with an invariant indexed by the next element, with the states after
each step of the iterator. -/
theorem forOf_rule {realm : State} {env : EnvLoc} {r : IteratorRecord} {l : Loc}
    {vals : List Value} {target : Pattern} {body : Stmt} {Q : StmtPost}
    (I : Nat → State → Prop)
    (hit : ∀ i s, I i s → Iterating realm s r l vals i)
    (hbody : ∀ i s, I i s → ∀ (hlt : i < vals.length),
      Total (bindPattern · env .assign target (vals[i]'hlt))
        ⟨fun _ s2 => Total (evalStmt · env body)
          (forOfPost I (fun s3 => Iterating realm s3 r l vals (i + 1)) Q i).post s2, fun _ _ => False⟩
        (stepped s r.iterator (arrayIterator realm.intrinsics.arrayIteratorPrototype l (i + 1))
          (iterResult s.intrinsics.objectPrototype vals[i] false)))
    (hdone : ∀ s, I vals.length s →
      Q.normal (stepped s r.iterator (completedIterator realm.intrinsics.arrayIteratorPrototype)
        (iterResult s.intrinsics.objectPrototype .undefined true))) :
    ∀ i s, I i s → Total (evalForOf · env [] none target r body) Q.post s := by
  suffices ∀ d i s, vals.length - i = d → I i s →
      Total (evalForOf · env [] none target r body) Q.post s from
    fun i s h => this _ i s rfl h
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro i s hd hI
    have hi := hit i s hI
    apply Total.of_succ
    apply Total.of_succ
    conv => enter [1, k]; rw [evalForOf]
    by_cases hlt : i < vals.length
    · obtain ⟨s', hs, -, hs'⟩ := hi.stepped_state hlt
      subst hs'
      refine Total.bind_step hs ?_
      have hb := hbody i s hI hlt
      have ht : Total (fun k => do
          let ienv ← closeIfAbrupt (callFunction k) r do
            bindPattern k env .assign target vals[i]
            pure env
          closeIfAbrupt (callFunction k) r (evalStmt k ienv body))
          (forOfPost I (fun s3 => Iterating realm s3 r l vals (i + 1)) Q i).post
            (stepped s r.iterator (arrayIterator realm.intrinsics.arrayIteratorPrototype l (i + 1))
              (iterResult s.intrinsics.objectPrototype vals[i] false)) := by
        apply Total.bind
        apply Total.closeIfAbrupt _ (by intros; exact id)
        apply Total.bind
        exact Total.mono hb (fun _ s2 h => Total.pure (h.closeIfAbrupt (by intros; exact id)))
          (fun _ _ h => h.elim)
      conv => enter [1, k]; dsimp only; rw [← bind_assoc]
      apply Total.bind
      refine Total.mono ht.succ (fun c s2 hc => ?_) (fun _ _ h => h.elim)
      cases c with
      | normal => exact (ih (vals.length - (i + 1)) (by omega) (i + 1) s2 rfl hc).succ
      | ret v =>
        obtain ⟨hit', hq⟩ := hc
        apply Total.of_forall (o := (.ok (.ret v), s2))
        · intro k; simp [loopContinues, run_map, hit'.close (k + 1), exitBreakable]
        · exact hq
      | brk label =>
        obtain ⟨hit', hq⟩ := hc
        apply Total.of_forall (o := (.ok (exitBreakable (.brk label)), s2))
        · intro k; simp [loopContinues, run_map, hit'.close (k + 1)]
        · cases label <;> exact hq
      | cont label =>
        cases label with
        | none => exact (ih (vals.length - (i + 1)) (by omega) (i + 1) s2 rfl hc).succ
        | some lb =>
          obtain ⟨hit', hq⟩ := hc
          apply Total.of_forall (o := (.ok (.cont (some lb)), s2))
          · intro k; simp [loopContinues, run_map, hit'.close (k + 1), exitBreakable]
          · exact hq
    · have hie : i = vals.length := by have := hi.le; omega
      subst i
      obtain ⟨s', _, hs, -, -, -, hs'⟩ := hi.finish
      exact Total.bind_step hs (Total.pure (hs' ▸ hdone s hI))

variable {ρ : Type} [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

/-- `for (x of a) b` for a variable `x` and an array variable `a`, which the body keeps unchanged. -/
theorem sim_forOf {α : Type} [Prim α] [DecidableEq α] {sa : Slot ν} (hsa : sa ∈ scs.flatten) (hai : sa.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sa.var = .arr ((get s).toList.map Enc.enc))
    (hfva : sa.var ∉ Δ.frozenVars)
    {sx : Slot ν} (hsx : sx ∈ scs.flatten) (hxi : sx.init = true) (hxm : sx.mutable = true)
    (toS : α → SVal) (henc : ∀ a l, (toS a).enc l = Enc.enc a) (hscal : ∀ a, (toS a).isObj = false)
    (hok : ∀ a, (toS a).Ok)
    (set : σ → α → σ) (hval : ∀ s a, Vars.val (set s a) sx.var = toS a)
    (hother : ∀ s a y, y ≠ sx.var → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s)
    {body : Stmt} {mb : SM σ ρ Unit}
    (hb : ∀ l ts, Sim (Δ.forOfCtx sa.var l ts) scs body mb scs (· = scs)) (hnt : ∀ r : ρ, ¬ Ret.thrown r) :
    Sim Δ scs (.forOf none (.ident (VarNames.name sx.var)) (.ident (VarNames.name sa.var)) body)
      (SM.forOf [] get set mb 0) scs (· = scs) := by
  intro E es s₀ st₀ ⟨L₀, hr₀⟩ hns₀
  have hxs : (Vars.val s₀ sa.var).isObj = true := by rw [hget]; rfl
  have horig₀ := (hr₀.objs sa.var ⟨sa, hsa, rfl, hai⟩ hxs).2.2.2 hfva
  have hd₀ : DenseArray st₀ (L₀ sa.var) ((get s₀).toList.map Enc.enc) :=
    hr₀.holds ⟨sa, hsa, rfl, hai⟩ (hget s₀) rfl
  have hl₀ := hr₀.read_obj hsa hai (hget s₀) rfl
  obtain ⟨r, hrit, hgetI, hitA⟩ := run_getIterator_state hr₀.realmWorld hr₀.realm.kept hr₀.world.cells hd₀
  obtain ⟨nf, fo, hnf, hfo, hfk⟩ := hitA.next
  have hint₀ : st₀.intrinsics = Δ.realm.intrinsics := hr₀.realm.intrinsics
  have hst₀ : Δ.s₀.objs.size ≤ st₀.objs.size := hr₀.keeps.objs_size
  have htmp₀ : ∀ p ∈ Δ.temps, p.1 < st₀.objs.size := fun p hp => lt_of_obj? (hr₀.temps p hp).1
  obtain ⟨vals, hvals⟩ : ∃ vals, vals = (get s₀).toList.map (Enc.enc : α → Value) := ⟨_, rfl⟩
  rw [← hvals] at hd₀ hitA
  have hsize₀ : vals.length = (get s₀).size := by rw [hvals]; simp
  have hit_kind : ∀ i, ∀ m, (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) i).kind ≠ .array m true :=
    fun _ _ h => by simp [arrayIterator] at h
  have hit_kind' : ∀ i, (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) i).kind ≠ .ordinary :=
    fun _ h => by simp [arrayIterator] at h
  have hit_kind'' : ∀ i c, (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) i).kind ≠ .closure c :=
    fun _ _ h => by simp [arrayIterator] at h
  have hnf_kind : ∀ m, fo.kind ≠ .array m true := fun _ h => by rw [hfk] at h; cases h
  have hnf_kind' : fo.kind ≠ .ordinary := fun h => by rw [hfk] at h; cases h
  have hnf_kind'' : ∀ c, fo.kind ≠ .closure c := fun _ h => by rw [hfk] at h; cases h
  let R := SM.forOf [] get set mb 0 s₀
  let I : Nat → State → Prop := fun i st => ∃ s L, RepL Δ L (E :: es) scs s st ∧ L sa.var = L₀ sa.var ∧
    get s = get s₀ ∧ st.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) i) ∧
    st.obj? nf = some fo ∧ i ≤ vals.length ∧ SM.forOf [] get set mb i s = R
  have iterAt : ∀ (i : Nat) (st : State) (s : σ) (L : ν → Loc), RepL Δ L (E :: es) scs s st → L sa.var = L₀ sa.var → get s = get s₀ →
      st.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) i) →
      st.obj? nf = some fo → i ≤ vals.length → Iterating Δ.realm st r (L₀ sa.var) vals i := by
    intro i st s L hr hL hgs hiter hnfo hle
    refine ⟨hr.realmWorld, hr.realm.kept, hr.world.cells, ?_, hiter, ?_, ⟨nf, fo, hnf, hnfo, hfk⟩, hle⟩
    · rw [hrit]; exact hr₀.realm.objs_size
    · have := hr.holds ⟨sa, hsa, rfl, hai⟩ (hget s) rfl
      rw [hL, hgs, ← hvals] at this; exact this
  have hit : ∀ i st, I i st → Iterating Δ.realm st r (L₀ sa.var) vals i := by
    rintro i st ⟨s, L, hr, hL, hgs, hiter, hnfo, hle, -⟩
    exact iterAt i st s L hr hL hgs hiter hnfo hle
  have hstep : ∀ (st st' : State) (s : σ) (L : ν → Loc), RepL Δ L (E :: es) scs s st → World st' → st'.envs = st.envs →
      st.objs.size ≤ st'.objs.size → st'.intrinsics = st.intrinsics → st'.globalEnv = st.globalEnv →
      (∀ l, l < st.objs.size → l ≠ r.iterator → st'.obj? l = st.obj? l) →
      (∃ i, st.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) i)) →
      st'.host = st.host → RepL Δ L (E :: es) scs s st' := by
    intro st st' s L hr hw he hs hi hg hobj ⟨i, hiter⟩ hh
    refine hr.setOther hw he hs hi hg hobj (fun x hx ho => (hr.holds hx rfl ho).ne_of_kind ho hiter (hit_kind i) (hit_kind' i) (hit_kind'' i))
      (fun p hp e => by have := htmp₀ p hp; rw [hrit] at e; lomega) (by rw [hrit]; exact hst₀) (fun fs e => ?_)
      (fun r hr' => (hr.recv r hr').2.2.2.1.ne_of_kind (isObj_of_inst (hr.recv r hr').2.1) hiter (hit_kind i) (hit_kind' i) (hit_kind'' i))
      (fun x hx hm => hr.fieldLocs_ne_of_kind hx hm hiter (hit_kind i) (hit_kind' i) rfl)
      (fun o e => by rw [hiter] at e; cases e; exact hit_kind i) hh
    rw [hiter] at e; cases e
  refine evalStmt_labeled (evalLabeled_forOf_assign (Total.of_converges
    (evalP_converges (.ident _) (v := .object (L₀ sa.var)) (by simpa [evalP] using hl₀)) ?_))
  refine Total.of_succ (Total.of_forall (o := (.ok r, _)) hgetI ?_)
  refine forOf_rule (Q := outPost Δ (E :: es) scs (· = scs) R) I hit ?_ ?_ 0 _
    ⟨s₀, L₀, hr₀.extend hitA.world (Extends.pushObj _) rfl, rfl, rfl, by simp [hrit, hint₀, State.obj?], hfo, Nat.zero_le _, rfl⟩
  · rintro i st ⟨s, L, hr, hL, hgs, hiter, hnfo, hle, hR⟩ hlt
    have hiS : i < (get s).size := by rw [hgs, ← hsize₀]; exact hlt
    have hvi : vals[i] = Enc.enc (get s)[i] := by subst hvals; simp [hgs]
    obtain ⟨st', -, hit', hst'⟩ := (iterAt i st s L hr hL hgs hiter hnfo hle).stepped_state hlt
    rw [← hst']
    have hitl := lt_of_obj? hiter
    have hnfl := lt_of_obj? hnfo
    have hnfi : nf ≠ r.iterator := by intro e; rw [e, hiter] at hnfo; cases hnfo; simp [arrayIterator] at hfk
    have hobj' : ∀ l, l < st.objs.size → l ≠ r.iterator → st'.obj? l = st.obj? l := by
      intro l hl hl'; rw [hst', Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hl, hl']
    have hr' := hstep st st' s L hr hit'.world (by rw [hst']; rfl) (by rw [hst']; simp)
      (by rw [hst']; rfl) (by rw [hst']; rfl) hobj' ⟨i, hiter⟩ (by rw [hst']; rfl)
    have hiter' : st'.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) (i + 1)) := by
      rw [hst', Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hitl]
    have hnfo' : st'.obj? nf = some fo := by rw [hobj' nf hnfl hnfi]; exact hnfo
    obtain ⟨st₂, hrun, hr₂, hobjs₂⟩ := hr'.assign hsx hxi hxm (s' := set s (get s)[i]) (hother s _) (hrand s _)
      (by rw [hval]; exact hscal _) (by rw [hval]; exact hok _)
    rw [hval, henc] at hrun
    have hobj₂ : ∀ l, st₂.obj? l = st'.obj? l := fun l => by simp [State.obj?, hobjs₂]
    apply Total.of_succ
    refine Total.of_forall (o := (.ok ⟨⟩, st₂)) (fun _ => by rw [hvi]; exact hrun) ?_
    have hns : mb (set s (get s)[i]) ≠ .stuck := by
      intro e
      have : SM.forOf [] get set mb i s = .stuck := by rw [SM.forOf_eq]; simp [hiS, e, SM.afterBody, SM.keepsArr]
      rw [hR] at this; exact hns₀ this
    have hrB := hr₂.toForOf (x := sa.var) (ts := [(r.iterator, arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) (i + 1)), (nf, fo)]) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by rw [hobj₂]; exact hiter', fun y hy ho =>
          (hr₂.holds hy rfl ho).ne_of_kind ho (by rw [hobj₂]; exact hiter') (hit_kind _) (hit_kind' _) (hit_kind'' _)⟩
      · exact ⟨by rw [hobj₂]; exact hnfo', fun y hy ho =>
          (hr₂.holds hy rfl ho).ne_of_kind ho (by rw [hobj₂]; exact hnfo') hnf_kind hnf_kind' hnf_kind''⟩)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨hit_kind _, hit_kind' _, hit_kind'' _⟩
        · exact ⟨hnf_kind, hnf_kind', hnf_kind''⟩)
    rw [hL] at hrB
    refine Total.mono (hb (L₀ sa.var) _ E es _ st₂ ⟨L, hrB⟩ hns) (fun c st₃ hc => ?_) (fun _ _ h => ?_)
    rotate_left
    · cases hm : mb (set s (get s)[i]) <;> rw [hm] at h <;> simp only [outPost, StmtPost.post] at h
      · exact absurd h.1 (hnt _)
      · exact absurd hm hns
    have hR' := hR
    rw [SM.forOf_eq] at hR'
    simp only [hiS, ↓reduceDIte] at hR'
    have back : ∀ (s₂ : σ) (st₃ : State), Rep (Δ.forOfCtx sa.var (L₀ sa.var) [(r.iterator,
        arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) (i + 1)), (nf, fo)]) (E :: es) scs s₂ st₃ →
        ∃ L', RepL Δ L' (E :: es) scs s₂ st₃ ∧ L' sa.var = L₀ sa.var ∧
          st₃.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype (L₀ sa.var) (i + 1)) ∧
          st₃.obj? nf = some fo := by
      rintro s₂ st₃ ⟨L', h⟩
      obtain ⟨h1, h2, h3⟩ := h.ofForOf horig₀
      exact ⟨L', h1, h2, (h3 _ (List.mem_cons_self ..)).1, (h3 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1⟩
    cases hm : mb (set s (get s)[i]) with
    | stuck => exact absurd hm hns
    | ok u s₂ =>
      rw [hm] at hc hR'
      simp only [SM.keepsArr] at hR'
      by_cases hkeep' : get s₂ = get s
      case neg => simp [hkeep'] at hR'; exact absurd hR'.symm hns₀
      simp only [hkeep', decide_true, ↓reduceIte] at hR'
      cases c <;> simp only [outPost, StmtPost.post] at hc
      obtain ⟨L', h1, h2, h3, h4⟩ := back s₂ st₃ hc
      simp only [SM.afterBody, hkeep', ↓reduceIte] at hR'
      exact ⟨s₂, L', h1, h2, hkeep'.trans hgs, h3, h4, by omega, hR'⟩
    | cont lb s₂ =>
      rw [hm] at hc hR'
      simp only [SM.keepsArr] at hR'
      by_cases hkeep' : get s₂ = get s
      case neg => simp [hkeep'] at hR'; exact absurd hR'.symm hns₀
      simp only [hkeep', decide_true, ↓reduceIte] at hR'
      cases lb with
      | none =>
        cases c <;> simp only [outPost, StmtPost.post] at hc
        obtain ⟨hlb, x, hx, hrep⟩ := hc
        rw [hx] at hrep
        obtain ⟨L', h1, h2, h3, h4⟩ := back s₂ st₃ hrep
        cases hlb
        simp only [SM.afterBody, SM.continues, hkeep', ↓reduceIte] at hR'
        exact ⟨s₂, L', h1, h2, hkeep'.trans hgs, h3, h4, by omega, hR'⟩
      | some lb =>
        cases c <;> simp only [outPost, StmtPost.post] at hc
        obtain ⟨hlb, x, hx, hrep⟩ := hc
        rw [hx] at hrep
        obtain ⟨L', h1, h2, h3, h4⟩ := back s₂ st₃ hrep
        cases hlb
        simp only [SM.afterBody, SM.continues, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at hR'
        refine ⟨iterAt (i + 1) st₃ s₂ L' h1 h2 (hkeep'.trans hgs) h3 h4 (by omega), ?_⟩
        show (outPost Δ (E :: es) scs (· = scs) R).cont (some lb) st₃
        rw [← hR']; exact ⟨rfl, scs, rfl, L', h1⟩
    | brk lb s₂ =>
      rw [hm] at hc hR'
      simp only [SM.keepsArr] at hR'
      by_cases hkeep' : get s₂ = get s
      case neg => simp [hkeep'] at hR'; exact absurd hR'.symm hns₀
      simp only [hkeep', decide_true, ↓reduceIte] at hR'
      cases lb with
      | none =>
        cases c <;> simp only [outPost, StmtPost.post] at hc
        obtain ⟨hlb, x, hx, hrep⟩ := hc
        rw [hx] at hrep
        obtain ⟨L', h1, h2, h3, h4⟩ := back s₂ st₃ hrep
        cases hlb
        refine ⟨iterAt (i + 1) st₃ s₂ L' h1 h2 (hkeep'.trans hgs) h3 h4 (by omega), ?_⟩
        simp only [SM.afterBody] at hR'
        show (outPost Δ (E :: es) scs (· = scs) R).normal st₃
        rw [← hR']; exact ⟨L', h1⟩
      | some lb =>
        cases c <;> simp only [outPost, StmtPost.post] at hc
        obtain ⟨hlb, x, hx, hrep⟩ := hc
        rw [hx] at hrep
        obtain ⟨L', h1, h2, h3, h4⟩ := back s₂ st₃ hrep
        cases hlb
        refine ⟨iterAt (i + 1) st₃ s₂ L' h1 h2 (hkeep'.trans hgs) h3 h4 (by omega), ?_⟩
        simp only [SM.afterBody] at hR'
        show (outPost Δ (E :: es) scs (· = scs) R).brk (some lb) st₃
        rw [← hR']; exact ⟨rfl, scs, rfl, L', h1⟩
    | ret v s₂ =>
      rw [hm] at hc hR'
      simp only [SM.keepsArr] at hR'
      by_cases hkeep' : get s₂ = get s
      case neg => simp [hkeep'] at hR'; exact absurd hR'.symm hns₀
      simp only [hkeep', decide_true, ↓reduceIte] at hR'
      cases c <;> simp only [outPost, StmtPost.post] at hc
      obtain ⟨L', x, hx, hrep, hrel⟩ := hc
      rw [hx] at hrep
      obtain ⟨L'', h1, h2, h3, h4⟩ := back s₂ st₃ ⟨L', hrep⟩
      refine ⟨iterAt (i + 1) st₃ s₂ L'' h1 h2 (hkeep'.trans hgs) h3 h4 (by omega), ?_⟩
      simp only [SM.afterBody] at hR'
      show (outPost Δ (E :: es) scs (· = scs) R).ret _ st₃
      rw [← hR']
      refine ⟨L', scs, rfl, (hrep.ofForOf horig₀).1, Ret.mono _ _ _ _ _ _ (fun l hl => ?_) hrel⟩
      simp only [Fn.forOfCtx, List.map_cons, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact horig₀
      · exact .inr hl
  · rintro st ⟨s, L, hr, hL, hgs, hiter, hnfo, -, hR⟩
    have hitl := lt_of_obj? hiter
    obtain ⟨st', -, -, hcF, hkF, -, hst'⟩ := (iterAt _ st s L hr hL hgs hiter hnfo (Nat.le_refl _)).finish
    rw [← hst']
    have hr' := hstep st st' s L hr (hr.realmWorld.of_kept hkF hcF) (by rw [hst']; rfl) (by rw [hst']; simp)
      (by rw [hst']; rfl) (by rw [hst']; rfl)
      (fun l hl hl' => by rw [hst', Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hl, hl']) ⟨_, hiter⟩
      (by rw [hst']; rfl)
    have hnS : ¬ vals.length < (get s).size := by rw [hgs, ← hsize₀]; omega
    rw [SM.forOf_eq] at hR
    simp only [hnS, ↓reduceDIte] at hR
    show (outPost Δ (E :: es) scs (· = scs) R).normal st'
    rw [← hR]; exact ⟨L, hr'⟩

end JS.Shallow
