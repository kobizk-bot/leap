import JS.Shallow.ForOf
import JS.Shallow.Pair

/-!
# `for-of` loops over rows of pairs

`for (const [x, y] of a[k]) b` for a variable `a` holding an array of arrays of pairs: the head
evaluates the row in a record where `x` and `y` are in their temporal dead zone and gets the row's
iterator; each iteration declares `x` and `y` in a new record and initializes them by destructuring
the next pair through its own iterator, which is closed after its two elements. The body runs in a
context whose temporaries are the row's iterator, its `next` method and the row itself, so that the
row stays as it is while the body runs.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

variable {σ ν : Type} [VarNames ν] [Vars σ ν] [DecidableEq ν]


/-! ## The iteration -/

/-- A record that declares `x` and `y` without values, in order, after `allocEnv`. -/
theorem run_declare_two (st : State) (R : EnvRec) (x y : String) (m : Bool) (hxy : x ≠ y)
    (hx : R.vars.lookup x = none) (hy : R.vars.lookup y = none) :
    run (forIn [x, y] PUnit.unit fun z _ => do
        declare st.envs.size z m none
        pure (ForInStep.yield PUnit.unit)) { st with envs := st.envs.push R } =
      (.ok ⟨⟩, { st with envs := st.envs.push { R with vars := R.vars ++ [(x, ⟨none, m⟩), (y, ⟨none, m⟩)] } }) := by
  have e0 : ({ st with envs := st.envs.push R } : State).env? st.envs.size = some R := by simp [State.env?]
  have hy' : (R.vars ++ [(x, (⟨none, m⟩ : Binding))]).lookup y = none := by
    simp [List.lookup_append, hy, List.lookup, show (y == x) = false from beq_false_of_ne (Ne.symm hxy)]
  have e1 : ({ st with envs := (st.envs.push R).set! st.envs.size { R with vars := R.vars ++ [(x, ⟨none, m⟩)] } } : State).env?
      st.envs.size = some { R with vars := R.vars ++ [(x, ⟨none, m⟩)] } := by simp [State.env?]
  simp only [List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind, run_bind, run_declare e0 hx, run_declare e1 hy',
    run_pure]
  simp [List.append_assoc, Array.set!_eq_setIfInBounds, push_setIfInBounds]

/-- The row `a[k]` of an array of arrays at an integer key in the array, as a natural index. -/
@[inline] def rowKey {α : Type} (a : Array α) (k : Int) : Option Nat :=
  if 0 ≤ k ∧ k.toNat < a.size then some k.toNat else none

/-- A for-of loop declaring its target with `const`, with an invariant indexed by the next
element: each iteration declares the target's names in a new record and binds them. -/
theorem forOfConst_rule {realm : State} {env : EnvLoc} {r : IteratorRecord} {l : Loc}
    {vals : List Value} {target : Pattern} {body : Stmt} {Q : StmtPost}
    (I : Nat → State → Prop)
    (hit : ∀ i s, I i s → Iterating realm s r l vals i)
    (hbody : ∀ i s, I i s → ∀ (hlt : i < vals.length),
      Total (fun k => do
          let ienv ← allocEnv { outer := some env }
          for x in target.boundNames do declare ienv x false none
          bindPattern k ienv .init target (vals[i]'hlt)
          pure ienv)
        ⟨fun ienv s2 => Total (evalStmt · ienv body)
          (forOfPost I (fun s3 => Iterating realm s3 r l vals (i + 1)) Q i).post s2, fun _ _ => False⟩
        (stepped s r.iterator (arrayIterator realm.intrinsics.arrayIteratorPrototype l (i + 1))
          (iterResult s.intrinsics.objectPrototype vals[i] false)))
    (hdone : ∀ s, I vals.length s →
      Q.normal (stepped s r.iterator (completedIterator realm.intrinsics.arrayIteratorPrototype)
        (iterResult s.intrinsics.objectPrototype .undefined true))) :
    ∀ i s, I i s → Total (evalForOf · env [] (some .const) target r body) Q.post s := by
  suffices ∀ d i s, vals.length - i = d → I i s →
      Total (evalForOf · env [] (some .const) target r body) Q.post s from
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
            let ienv ← allocEnv { outer := some env }
            for x in target.boundNames do declare ienv x false none
            bindPattern k ienv .init target vals[i]
            pure ienv
          closeIfAbrupt (callFunction k) r (evalStmt k ienv body))
          (forOfPost I (fun s3 => Iterating realm s3 r l vals (i + 1)) Q i).post
            (stepped s r.iterator (arrayIterator realm.intrinsics.arrayIteratorPrototype l (i + 1))
              (iterResult s.intrinsics.objectPrototype vals[i] false)) := by
        apply Total.bind
        apply Total.closeIfAbrupt _ (by intros; exact id)
        exact Total.mono hb (fun _ s2 h => h.closeIfAbrupt (by intros; exact id)) (fun _ _ h => h.elim)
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

/-- A for-of head declaring its target with `const` evaluates the iterable in a new record
where the target's names are in their temporal dead zone, and gets its iterator. -/
theorem evalLabeled_forOf_const {s s1 : State} {env : EnvLoc} {Q : StmtPost}
    {target : Pattern} {iterable : Expr} {body : Stmt}
    (hdecl : run (forIn target.boundNames PUnit.unit fun x _ => do
        declare s.envs.size x true none
        pure (ForInStep.yield PUnit.unit)) { s with envs := s.envs.push { outer := some env } } = (.ok ⟨⟩, s1))
    (h : Total (evalExpr · s.envs.size iterable) ⟨fun v s2 =>
      Total (fun k => getIterator (callFunction k) v) ⟨fun r s3 =>
        Total (evalForOf · env [] (some .const) target r body) Q.post s3, Q.throw⟩ s2, Q.throw⟩ s1) :
    Total (evalLabeled · env [] (.forOf (some .const) target iterable body)) Q.post s := by
  apply Total.of_succ
  simp only [evalLabeled]
  refine Total.bind_step (fun _ => run_allocEnv _) ?_
  refine Total.bind_step (fun _ => hdecl) ?_
  simp only [pure_bind]
  apply Total.bind
  exact Total.mono h (fun _ _ h => Total.bind h) (fun _ _ h => h)

section loop

variable {ρ : Type} [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

omit [DecidableEq ν] in
/-- An object of a variable, an array inside it or a pair of it is no object field of an instance. -/
theorem RepL.fieldLocs_notin_deps {Es : List EnvLoc} {L : ν → Loc} {s : σ} {st : State} (h : RepL Δ L Es scs s st)
    {y z : ν} (hy : LiveR Δ scs y) (hz : LiveR Δ scs z) (hoz : (Vars.val s z).isObj = true) {l : Loc}
    (hl : l ∈ L z :: ((Vars.val s z).inner st (L z) ++ (Vars.val s z).frozen st (L z))) :
    l ∉ (Vars.val s y).fieldLocs st (L y) := by
  intro hm
  rcases List.mem_cons.1 hl with rfl | hl
  · exact (h.inner y hy _ hm).2.2.1 z hz hoz rfl
  · rcases List.mem_append.1 hl with hl | hl
    · exact (h.inner y hy _ hm).2.2.2.2.2 z hz hl
    · obtain ⟨fs, hfs⟩ : ∃ fs, Vars.val s y = .inst fs := by
        cases hv : Vars.val s y <;> simp_all [SVal.fieldLocs]
      exact ((h.frozen z hz l (.inr hl)).2 y hy (by rw [hfs]; rfl) (.inr ⟨fs, hfs⟩)).2.2 hm

omit [DecidableEq ν] in
/-- The context of the body of a `for-of` loop over a row, with the temporaries `ts`: the row's
iterator, its `next` method and the objects of the array the row is in, which the body does not
write. -/
theorem RepL.toForOfRow {Es : List EnvLoc} {L : ν → Loc} {s : σ} {st : State} (h : RepL Δ L Es scs s st)
    {x : ν} {ts : List (Loc × Obj)}
    (ht : ∀ p ∈ ts, st.obj? p.1 = some p.2 ∧
      ∀ y, Live scs y → (Vars.val s y).isObj = true → y ∈ Δ.writable → L y ≠ p.1)
    (hn : ∀ p ∈ ts, ∀ y, Live scs y → (Vars.val s y).isObj = true → y ∈ Δ.writable →
      p.1 ∉ (Vars.val s y).inner st (L y)) (hk : ∀ p ∈ ts, p.2.kind ≠ .ordinary)
    (hti : ∀ p ∈ ts, ∀ y, LiveR Δ scs y → p.1 ∉ (Vars.val s y).fieldLocs st (L y)) :
    RepL (Δ.forOfCtx x (L x) ts) L Es scs s st := by
  refine ⟨h.realmWorld, h.world, h.realm, h.keeps, h.realm_s₀, h.fresh, h.menv, h.chain.changeFn rfl fun _ => rfl,
    h.nodup, h.oks, fun y hy ho => ?_, h.distinct, fun p hp => ?_, fun p hp => ?_, fun y hy => ?_,
    fun r hr => ?_, fun y hy m hm => ?_, h.protos,
    h.frozen.transport (fun y hy => ⟨fun m hm => ⟨hy, hm⟩, fun ho hw => ⟨hy, rfl, ho, fun _ h => h, fun _ h => h, hw⟩⟩)
      fun m ⟨hr, hp⟩ => ⟨hr, hp.imp_right (Or.imp_left (List.mem_cons_of_mem _))⟩, h.host⟩
  rotate_left 3
  · obtain ⟨n1, n2⟩ := h.nest y hy
    refine ⟨fun m hm => ?_, n2⟩
    obtain ⟨a, b, d⟩ := n1 m hm
    refine ⟨a, fun hw => ⟨(b hw).1, fun p hp => ?_⟩, d⟩
    rcases List.mem_append.1 hp with hp | hp
    · intro e
      have hoy : (Vars.val s y).isObj = true := by
        cases hb : (Vars.val s y).isObj
        · rw [SVal.inner_scalar hb] at hm; cases hm
        · rfl
      exact hn p hp y hy hoy hw (e ▸ hm)
    · exact (b hw).2 p hp
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    refine ⟨h1, h2, h3, h4, h5, h6, h7, fun p hp e => ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨fs, hfs⟩ := h2
      have hd := h4
      rw [hfs] at hd
      obtain ⟨P, ls, -, ho, -⟩ := hd
      rw [e, (ht p hp).1] at ho
      exact hk p hp (by rw [Option.some.inj ho]; rfl)
    · exact h8 p hp e
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hy m hm
    refine ⟨h1, h2, h3, h4, fun p hp e => ?_, h6⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact hti p hp y hy (e ▸ hm)
    · exact h5 p hp e
  · obtain ⟨h1, h2, h3, h4⟩ := h.objs y hy ho
    exact ⟨h1, h2, h3, fun hfv => (h4 hfv).imp_right fun h => List.mem_cons_of_mem _ h⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · exact h.pins p hp
  · rcases List.mem_append.1 hp with hp | hp
    · exact ht p hp
    · exact h.temps p hp

omit [DecidableEq ν] in
/-- The object of a variable that the body does not write, and the arrays inside it, are neither
objects of the variables it writes nor inside them. -/
theorem RepL.unwritten {Es : List EnvLoc} {L : ν → Loc} {s : σ} {st : State} (h : RepL Δ L Es scs s st)
    {z : ν} (hz : Live scs z) (hzo : (Vars.val s z).isObj = true) (hnw : z ∉ Δ.writable) {l : Loc}
    (hl : l ∈ L z :: ((Vars.val s z).inner st (L z) ++ (Vars.val s z).frozen st (L z))) :
    ∀ y, Live scs y → (Vars.val s y).isObj = true → y ∈ Δ.writable → L y ≠ l ∧ l ∉ (Vars.val s y).inner st (L y) := by
  intro y hy hyo hyw
  have hne : y ≠ z := by rintro rfl; exact hnw hyw
  rcases List.mem_cons.1 hl with rfl | hl
  · refine ⟨h.distinct y z hy hz hyo hzo hne (.inl hyw), fun hm => ?_⟩
    exact ((h.nest y hy).1 _ hm).2.2 z hz hzo (Ne.symm hne) (.inl hyw) |>.1 rfl
  · rcases List.mem_append.1 hl with hl | hl
    · exact ((h.nest z hz).1 l hl).2.2 y hy hyo hne (.inr hyw)
    · obtain ⟨h1, h2, -⟩ := (h.frozen z (.inl hz) l (.inr hl)).2 y (.inl hy) hyo (.inl hyw)
      exact ⟨h1, h2⟩

/-- The objects at the locations `ls` of a state. -/
def objsAt (st : State) (ls : List Loc) : List (Loc × Obj) := ls.filterMap fun l => (st.obj? l).map (l, ·)

theorem mem_objsAt {st : State} {ls : List Loc} {p : Loc × Obj} (h : p ∈ objsAt st ls) :
    p.1 ∈ ls ∧ st.obj? p.1 = some p.2 := by
  simp only [objsAt, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, o, ho, rfl⟩ := h
  exact ⟨hl, ho⟩

/-- The arrays and pairs of the row `k` of an array of arrays at `l`, whose objects and those of the
row are as in an earlier state `st₁`, are inside the array at `l`, for contents whose row `k` is
the same. -/
theorem Nested.row_mem_innerAt {γ : Type} [Nested γ] {st₁ st : State} {l m : Loc} {vs : List Value}
    {row : Array γ} {b : Array (Array γ)} {k : Nat}
    (hd : DenseArray st₁ l vs) (hk : k < vs.length) (hvm : vs[k] = .object m) (hrow : Nested.ArrAt st₁ m row)
    (hkb : k < b.size) (hb : b[k] = row)
    (hobj : ∀ n ∈ l :: m :: (Nested.innerAt st₁ m row ++ Nested.frozenAt st₁ m row), st.obj? n = st₁.obj? n)
    (hi : st.intrinsics = st₁.intrinsics) :
    ∀ n ∈ m :: (Nested.innerAt st₁ m row ++ Nested.frozenAt st₁ m row),
      n ∈ Nested.innerAt st l b ++ Nested.frozenAt st l b := by
  intro n hn
  have hel : elemsAt st l = vs := by rw [elemsAt_congr (hobj l (List.mem_cons_self ..)), DenseArray.elemsAt hd]
  obtain ⟨-, hin, hfz⟩ := Nested.arrAt_frame hrow (fun n hn => hobj n (List.mem_cons_of_mem _ hn)) hi
  have hz : (vs[k], b[k]) ∈ (elemsAt st l).zip b.toList := by
    rw [hel]; exact mem_zip_iff_getElem.2 ⟨k, hk, by simpa using hkb, by simp⟩
  rcases List.mem_cons.1 hn with rfl | hn
  · refine List.mem_append_left _ ?_
    simp only [Nested.innerAt, List.mem_flatMap]
    refine ⟨(vs[k], b[k]), hz, ?_⟩
    rw [hvm, hb]; exact List.mem_cons_self ..
  · rcases List.mem_append.1 hn with hn | hn
    · refine List.mem_append_left _ ?_
      simp only [Nested.innerAt, List.mem_flatMap]
      refine ⟨(vs[k], b[k]), hz, ?_⟩
      rw [hvm, hb]
      show n ∈ m :: Nested.innerAt st m row
      rw [hin]; exact List.mem_cons_of_mem _ hn
    · refine List.mem_append_right _ ?_
      simp only [Nested.frozenAt, List.mem_flatMap]
      refine ⟨(vs[k], b[k]), hz, ?_⟩
      rw [hvm, hb]
      show n ∈ Nested.frozenAt st m row
      rw [hfz]; exact hn

/-- `for (const [x, y] of a[k]) b` for a variable `a` holding an array of arrays of pairs, which the
function does not write, and a body that keeps the row: the key is evaluated with `x` and `y` in
their temporal dead zone; each iteration binds them, in a new scope, to the next pair. -/
theorem sim_forOfPairs {α β : Type} [Prim α] [Prim β] [DecidableEq α] [DecidableEq β]
    {sa : Slot ν} (hsa : sa ∈ scs.flatten) (hai : sa.init = true)
    (get : σ → Array (Array (α × β))) (hget : ∀ s, Vars.val s sa.var = .nest (Nest.of (get s)))
    (hnw : sa.var ∉ Δ.writable) (hfva : sa.var ∉ Δ.frozenVars) {x y : ν}
    (hnd : ("arguments" :: "this" :: names ([⟨x, true, false⟩, ⟨y, true, false⟩] :: scs)).Nodup)
    {ek : Expr} {fk : σ → Option Int} (hk : SimPure Δ ([⟨x, true, false⟩, ⟨y, true, false⟩] :: scs) ek fk)
    (toX : α → SVal) (hencX : ∀ a l, (toX a).enc l = Enc.enc a) (hscalX : ∀ a, (toX a).isObj = false)
    (hokX : ∀ a, (toX a).Ok) (setX : σ → α → σ) (hvalX : ∀ s a, Vars.val (setX s a) x = toX a)
    (hotherX : ∀ s a v, v ≠ x → Vars.val (setX s a) v = Vars.val s v)
    (hrandX : ∀ s a, Vars.rand (setX s a) = Vars.rand s)
    (toY : β → SVal) (hencY : ∀ b l, (toY b).enc l = Enc.enc b) (hscalY : ∀ b, (toY b).isObj = false)
    (hokY : ∀ b, (toY b).Ok) (setY : σ → β → σ) (hvalY : ∀ s b, Vars.val (setY s b) y = toY b)
    (hotherY : ∀ s b v, v ≠ y → Vars.val (setY s b) v = Vars.val s v)
    (hrandY : ∀ s b, Vars.rand (setY s b) = Vars.rand s)
    {body : Stmt} {mb : SM σ ρ Unit}
    (hb : ∀ l ts, Sim (Δ.forOfCtx sa.var l ts) ([⟨x, false, true⟩, ⟨y, false, true⟩] :: scs) body mb
      ([⟨x, false, true⟩, ⟨y, false, true⟩] :: scs) (· = [⟨x, false, true⟩, ⟨y, false, true⟩] :: scs))
    (hnt : ∀ r : ρ, ¬ Ret.thrown r) :
    Sim Δ scs (.forOf (some .const) (.array [some (.ident (VarNames.name x)), some (.ident (VarNames.name y))] none)
        (.index (.ident (VarNames.name sa.var)) ek) body)
      (SM.bind (SM.lift fun s => (fk s).bind (rowKey (get s))) fun k =>
        SM.forOf [] (fun s => (get s)[k]!) (fun s p => setY (setX s p.1) p.2) mb 0) scs (· = scs) := by
  intro E es s₀ st₀ ⟨L₀, hr₀⟩ hns₀
  -- the row
  obtain ⟨i, hfi, hin⟩ : ∃ i : Int, fk s₀ = some i ∧ 0 ≤ i ∧ i.toNat < (get s₀).size := by
    cases hf : fk s₀ with
    | none => exact absurd (by simp [SM.bind, SM.lift, hf]) hns₀
    | some i =>
      by_cases hin : 0 ≤ i ∧ i.toNat < (get s₀).size
      · exact ⟨i, rfl, hin⟩
      · exact absurd (by simp [SM.bind, SM.lift, hf, rowKey, hin]) hns₀
  obtain ⟨k, hk0⟩ : ∃ k, i.toNat = k := ⟨_, rfl⟩
  have hkk : k < (get s₀).size := hk0 ▸ hin.2
  let getR : σ → Array (α × β) := fun s => (get s)[k]!
  let set : σ → α × β → σ := fun s p => setY (setX s p.1) p.2
  have hm : (SM.bind (SM.lift fun s => (fk s).bind (rowKey (get s))) fun k =>
      SM.forOf [] (fun s => (get s)[k]!) (fun s p => setY (setX s p.1) p.2) mb 0) s₀ =
      SM.forOf [] getR set mb 0 s₀ := by
    simp [SM.bind, SM.lift, hfi, rowKey, hin, hk0, hkk, getR, set]
  rw [hm] at hns₀ ⊢
  -- the record of the dead zone
  have hsaT : sa ∈ ([⟨x, true, false⟩, ⟨y, true, false⟩] :: scs).flatten := by
    simp only [List.flatten_cons, List.mem_append]; exact .inr hsa
  have hrT := hr₀.push [⟨x, true, false⟩, ⟨y, true, false⟩] (by simp) hnd
  generalize hst₁ : ({ st₀ with envs := st₀.envs.push (blockRec
    (([⟨x, true, false⟩, ⟨y, true, false⟩] : Scope ν).map (bindingOf L₀ s₀)) E) } : State) = st₁ at hrT
  have hnxy : VarNames.name x ≠ VarNames.name y := by
    have := (nodup_cons_scope (nodup_drop_this hnd)).2.1; simpa using this
  have hxy : x ≠ y := fun e => hnxy (congrArg _ e)
  have hbn : (Pattern.array [some (.ident (VarNames.name x)), some (.ident (VarNames.name y))] none).boundNames =
      [VarNames.name x, VarNames.name y] := by
    simp [Pattern.boundNames, Pattern.elemsBoundNames, Pattern.restBoundNames]
  have hdeclT : run (forIn [VarNames.name x, VarNames.name y] PUnit.unit fun z _ => do
      declare st₀.envs.size z true none
      pure (ForInStep.yield PUnit.unit)) { st₀ with envs := st₀.envs.push { outer := some E } } = (.ok ⟨⟩, st₁) := by
    rw [run_declare_two st₀ _ _ _ true hnxy rfl rfl, ← hst₁]
    simp [blockRec, bindingOf]
  refine evalStmt_labeled (evalLabeled_forOf_const (by rw [hbn]; exact hdeclT) ?_)
  -- the row's value
  have hl := hrT.read_obj hsaT hai (hget s₀) rfl
  have hkv := (hk L₀ st₀.envs.size (E :: es) s₀ st₁ i hrT hfi).1
  have hh : Nested.ArrAt st₁ (L₀ sa.var) (get s₀) := hrT.holds ⟨sa, hsaT, rfl, hai⟩ (hget s₀) rfl
  obtain ⟨valsG, hdG, hlenG, hvk, ⟨m, hvm, hrow⟩, hlocsG⟩ := hh.elem hkk
  have hev : evalP st₁ st₀.envs.size (.index (.ident (VarNames.name sa.var)) ek) = some (.object m) := by
    have hkey : Number.ofInt i = Number.ofNat k := by rw [Number.ofNat_eq_ofInt, ← hk0, Int.toNat_of_nonneg hin.1]
    simp only [evalP, hl, Option.bind_some, hkv, Enc.enc, hkey, hdG.getMemberP_index (hdG.length_le hrT.world) hvk, hvm]
  refine Total.of_converges (evalP_converges _ hev) ?_
  show Total (fun k => getIterator (callFunction k) (.object m)) _ st₁
  obtain ⟨vals, hdm, hlenv, hall⟩ := hrow
  obtain ⟨r, hrit, hgetI, hitA⟩ := run_getIterator_state hrT.realmWorld hrT.realm.kept hrT.world.cells hdm
  obtain ⟨nf, fo, hnf, hfo, hfk⟩ := hitA.next
  refine Total.of_succ (Total.of_forall (o := (.ok r, _)) hgetI ?_)
  -- the iteration
  generalize hst₂ : ({ st₁ with objs := st₁.objs.push (arrayIterator st₁.intrinsics.arrayIteratorPrototype m 0) } : State) = st₂ at hitA
  have hint₁ : st₁.intrinsics = Δ.realm.intrinsics := hrT.realm.intrinsics
  have hst₀ : Δ.s₀.objs.size ≤ st₁.objs.size := hrT.keeps.objs_size
  have htmp₀ : ∀ p ∈ Δ.temps, p.1 < st₁.objs.size := fun p hp => lt_of_obj? (hrT.temps p hp).1
  have hxs : (Vars.val s₀ sa.var).isObj = true := by rw [hget]; rfl
  have horig₀ := (hr₀.objs sa.var ⟨sa, hsa, rfl, hai⟩ hxs).2.2.2 hfva
  let row₀ := (get s₀)[k]
  have hrow₀ : getR s₀ = row₀ := getElem!_pos (get s₀) k hkk
  have hsize₀ : vals.length = row₀.size := hlenv
  let G : List Loc := L₀ sa.var :: m :: (Nested.innerAt st₁ m row₀ ++ Nested.frozenAt st₁ m row₀)
  have hGd : ∀ l ∈ G, ∃ vs, DenseArray st₁ l vs := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨_, hdG⟩
    · exact Nested.arrAt_dense ⟨vals, hdm, hlenv, hall⟩ l hl
  have hGlt : ∀ l ∈ G, l < st₁.objs.size := fun l hl => by
    obtain ⟨vs, hd⟩ := hGd l hl; exact lt_of_obj? hd
  have hxsa : sa.var ≠ x := by
    intro e
    have := (nodup_cons_scope (nodup_drop_this hnd)).2.2.1 ⟨x, true, false⟩ (by simp)
    exact this (List.mem_map.2 ⟨sa, hsa, by rw [e]⟩)
  have hysa : sa.var ≠ y := by
    intro e
    have := (nodup_cons_scope (nodup_drop_this hnd)).2.2.1 ⟨y, true, false⟩ (by simp)
    exact this (List.mem_map.2 ⟨sa, hsa, by rw [e]⟩)
  have hit_kind : ∀ j, ∀ n, (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m j).kind ≠ .array n true :=
    fun _ _ h => by simp [arrayIterator] at h
  have hit_kind' : ∀ j, (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m j).kind ≠ .ordinary :=
    fun _ h => by simp [arrayIterator] at h
  have hit_kind'' : ∀ j c, (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m j).kind ≠ .closure c :=
    fun _ _ h => by simp [arrayIterator] at h
  have hnf_kind : ∀ n, fo.kind ≠ .array n true := fun _ h => by rw [hfk] at h; cases h
  have hnf_kind' : fo.kind ≠ .ordinary := fun h => by rw [hfk] at h; cases h
  have hnf_kind'' : ∀ c, fo.kind ≠ .closure c := fun _ h => by rw [hfk] at h; cases h
  let R := SM.forOf [] getR set mb 0 s₀
  let I : Nat → State → Prop := fun j st => ∃ s L, RepL Δ L (E :: es) scs s st ∧ L sa.var = L₀ sa.var ∧
    getR s = getR s₀ ∧ st.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m j) ∧
    st.obj? nf = some fo ∧ (∀ l ∈ G, st.obj? l = st₁.obj? l) ∧ j ≤ vals.length ∧ SM.forOf [] getR set mb j s = R
  have iterAt : ∀ (j : Nat) (st : State) (s : σ) (L : ν → Loc), RepL Δ L (E :: es) scs s st →
      st.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m j) →
      st.obj? nf = some fo → (∀ l ∈ G, st.obj? l = st₁.obj? l) → j ≤ vals.length →
      Iterating Δ.realm st r m vals j := by
    intro j st s L hr hiter hnfo hG hle
    refine ⟨hr.realmWorld, hr.realm.kept, hr.world.cells, ?_, hiter, ?_, ⟨nf, fo, hnf, hnfo, hfk⟩, hle⟩
    · rw [hrit]; exact hrT.realm.objs_size
    · unfold DenseArray; rw [hG m (by simp [G]), hr.realm.intrinsics, ← hint₁]; exact hdm
  have hit : ∀ j st, I j st → Iterating Δ.realm st r m vals j := by
    rintro j st ⟨s, L, hr, -, -, hiter, hnfo, hG, hle, -⟩
    exact iterAt j st s L hr hiter hnfo hG hle
  have hstep : ∀ (st st' : State) (s : σ) (L : ν → Loc), RepL Δ L (E :: es) scs s st → World st' → st'.envs = st.envs →
      st.objs.size ≤ st'.objs.size → st'.intrinsics = st.intrinsics → st'.globalEnv = st.globalEnv →
      (∀ l, l < st.objs.size → l ≠ r.iterator → st'.obj? l = st.obj? l) →
      (∃ j, st.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m j)) →
      st'.host = st.host → RepL Δ L (E :: es) scs s st' := by
    intro st st' s L hr hw he hs hi hg hobj ⟨j, hiter⟩ hh
    refine hr.setOther hw he hs hi hg hobj (fun x hx ho => (hr.holds hx rfl ho).ne_of_kind ho hiter (hit_kind j) (hit_kind' j) (hit_kind'' j))
      (fun p hp e => by have := htmp₀ p hp; rw [hrit] at e; lomega) (by rw [hrit]; exact hst₀) (fun fs e => ?_)
      (fun r hr' => (hr.recv r hr').2.2.2.1.ne_of_kind (isObj_of_inst (hr.recv r hr').2.1) hiter (hit_kind j)
        (hit_kind' j) (hit_kind'' j))
      (fun x hx hm => hr.fieldLocs_ne_of_kind hx hm hiter (hit_kind j) (hit_kind' j) rfl)
      (fun o e => by rw [hiter] at e; cases e; exact hit_kind j) hh
    rw [hiter] at e; cases e
  have hG₂ : ∀ l ∈ G, st₂.obj? l = st₁.obj? l := fun l hl => by
    rw [← hst₂]; simp [State.obj?, Array.getElem?_push, Nat.ne_of_lt (hGlt l hl)]
  refine forOfConst_rule (Q := outPost Δ (E :: es) scs (· = scs) R) I hit ?_ ?_ 0 _
    ⟨s₀, L₀, hr₀.extend (hst₂ ▸ hitA.world) (by rw [← hst₂, ← hst₁]; exact (Extends.pushEnv _).trans (Extends.pushObj _))
      (by rw [← hst₂, ← hst₁]),
      rfl, rfl, by rw [← hst₂]; simp [hrit, hint₁, State.obj?], by rw [← hst₂]; exact hfo, hG₂, Nat.zero_le _, rfl⟩
  · rintro j st ⟨s, L, hr, hL, hgs, hiter, hnfo, hG, hle, hR⟩ hlt
    have hrowS : getR s = row₀ := hgs.trans hrow₀
    have hjS : j < (getR s).size := by rw [hrowS, ← hsize₀]; exact hlt
    have hkS : k < (get s).size := by
      refine Decidable.byContradiction fun hn => ?_
      have : getR s = default := getElem!_neg (get s) k hn
      rw [this] at hjS; exact Nat.not_lt_zero _ hjS
    have hgk : (get s)[k] = row₀ := by rw [← getElem!_pos (get s) k hkS]; exact hrowS
    -- the pair
    have hj0 : j < row₀.size := by rw [← hsize₀]; exact hlt
    obtain ⟨p, hvp, hdp⟩ : ∃ p, vals[j] = .object p ∧ DenseArray st₁ p [Enc.enc row₀[j].1, Enc.enc row₀[j].2] :=
      hall (vals[j], row₀[j]) (mem_zip_iff_getElem.2 ⟨j, hlt, by simpa using hj0, by simp [row₀]⟩)
    have hpG : p ∈ G := by
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
      simp only [Nested.frozenAt, DenseArray.elemsAt hdm, List.mem_flatMap]
      refine ⟨(vals[j], row₀[j]), mem_zip_iff_getElem.2 ⟨j, hlt, by simpa using hj0, by simp [row₀]⟩, ?_⟩
      rw [hvp]; exact List.mem_singleton_self _
    -- the step of the row's iterator
    obtain ⟨st', -, hit', hst'⟩ := (iterAt j st s L hr hiter hnfo hG hle).stepped_state hlt
    rw [← hst']
    have hitl := lt_of_obj? hiter
    have hnfl := lt_of_obj? hnfo
    have h1lt : st₁.objs.size < st.objs.size := by rw [← hrit]; exact hitl
    have hnfi : nf ≠ r.iterator := by intro e; rw [e, hiter] at hnfo; cases hnfo; simp [arrayIterator] at hfk
    have hobj' : ∀ l, l < st.objs.size → l ≠ r.iterator → st'.obj? l = st.obj? l := by
      intro l hl hl'; rw [hst', Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hl, hl']
    have hr' := hstep st st' s L hr hit'.world (by rw [hst']; rfl) (by rw [hst']; simp)
      (by rw [hst']; rfl) (by rw [hst']; rfl) hobj' ⟨j, hiter⟩ (by rw [hst']; rfl)
    have hiter' : st'.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m (j + 1)) := by
      rw [hst', Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hitl]
    have hnfo' : st'.obj? nf = some fo := by rw [hobj' nf hnfl hnfi]; exact hnfo
    have hG' : ∀ l ∈ G, st'.obj? l = st₁.obj? l := fun l hl => by
      rw [hobj' l (Nat.lt_trans (hGlt l hl) h1lt) (by rw [hrit]; exact Nat.ne_of_lt (hGlt l hl))]; exact hG l hl
    have hint' : st'.intrinsics = st₁.intrinsics := hr'.realm.intrinsics.trans hint₁.symm
    -- the record of the iteration and the pair's destructuring
    have hndI : ("arguments" :: "this" :: names ([⟨x, false, false⟩, ⟨y, false, false⟩] :: scs)).Nodup := hnd
    have hrI := hr'.push [⟨x, false, false⟩, ⟨y, false, false⟩] (by simp) hndI
    have hdeclI : run (forIn [VarNames.name x, VarNames.name y] PUnit.unit fun z _ => do
        declare st'.envs.size z false none
        pure (ForInStep.yield PUnit.unit)) { st' with envs := st'.envs.push { outer := some E } } =
        (.ok ⟨⟩, { st' with envs := st'.envs.push (blockRec
          (([⟨x, false, false⟩, ⟨y, false, false⟩] : Scope ν).map (bindingOf L s)) E) }) := by
      rw [run_declare_two st' _ _ _ false hnxy rfl rfl]
      simp [blockRec, bindingOf]
    have hdI : DenseArray { st' with envs := st'.envs.push (blockRec
        (([⟨x, false, false⟩, ⟨y, false, false⟩] : Scope ν).map (bindingOf L s)) E) } p
        [Enc.enc row₀[j].1, Enc.enc row₀[j].2] := by
      unfold DenseArray; show st'.obj? p = _; rw [hG' p hpG, hint']; exact hdp
    obtain ⟨st'', hrun, hkept'', hr''⟩ := hrI.bindPair (sx := ⟨x, false, false⟩) (sy := ⟨y, false, false⟩) (by simp)
      (by simp) rfl rfl hxy hdI toX hencX hscalX hokX toY hencY hscalY hokY (hvalX s _) (hotherX s _) (hrandX s _) (hvalY _ _) (hotherY _ _) (hrandY _ _)
    have hscP : Scope.initSlot (Scope.initSlot [⟨x, false, false⟩, ⟨y, false, false⟩] x) y =
        ([⟨x, false, true⟩, ⟨y, false, true⟩] : Scope ν) := by
      simp [Scope.initSlot, hxy, Ne.symm hxy]
    rw [hscP] at hr''
    have hobj'' : ∀ l, l < st'.objs.size → st''.obj? l = st'.obj? l := hkept''.obj
    have hs'1 : st₁.objs.size < st'.objs.size := by rw [hst']; simp only [Iterating.stepped_objs_size]; exact Nat.lt_trans h1lt (Nat.lt_succ_self _)
    refine Total.bind_step (fun _ => run_allocEnv _) ?_
    refine Total.bind_step (fun _ => by rw [hbn]; exact hdeclI) ?_
    refine Total.bind_converges (b := ⟨⟩) (s' := st'') ⟨2, fun n hn => ?_⟩ (Total.pure ?_)
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
      rw [hvp]; exact hrun n
    -- the body
    let ts : List (Loc × Obj) := (r.iterator, arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m (j + 1)) ::
      (nf, fo) :: objsAt st₁ G
    have hvs : Vars.val (set s row₀[j]) sa.var = Vars.val s sa.var := by
      simp only [set]; rw [hotherY _ _ _ hysa, hotherX _ _ _ hxsa]
    have hLive : Live ([⟨x, false, true⟩, ⟨y, false, true⟩] :: scs) sa.var := Live.tail ⟨sa, hsa, rfl, hai⟩
    have hsaO : (Vars.val (set s row₀[j]) sa.var).isObj = true := by rw [hvs, hget]; rfl
    have hGin : ∀ l ∈ G, l ∈ L sa.var :: ((Vars.val (set s row₀[j]) sa.var).inner st'' (L sa.var) ++
        (Vars.val (set s row₀[j]) sa.var).frozen st'' (L sa.var)) := by
      intro l hl
      rw [hL, hvs, hget]
      rcases List.mem_cons.1 hl with rfl | hl
      · exact List.mem_cons_self ..
      · refine List.mem_cons_of_mem _ ?_
        show l ∈ Nested.innerAt st'' (L₀ sa.var) (get s) ++ Nested.frozenAt st'' (L₀ sa.var) (get s)
        refine Nested.row_mem_innerAt hdG hvk hvm ⟨vals, hdm, hlenv, hall⟩ hkS hgk (fun n hn => ?_) ?_ l hl
        · rw [hobj'' n (Nat.lt_trans (hGlt n hn) hs'1)]; exact hG' n hn
        · rw [hkept''.intrinsics]; exact hint'
    have hts : ∀ q ∈ ts, st''.obj? q.1 = some q.2 ∧ ∀ y', Live ([⟨x, false, true⟩, ⟨y, false, true⟩] :: scs) y' →
        (Vars.val (set s row₀[j]) y').isObj = true → y' ∈ Δ.writable →
          L y' ≠ q.1 ∧ q.1 ∉ (Vars.val (set s row₀[j]) y').inner st'' (L y') := by
      intro q hq
      simp only [ts, List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · have ho : st''.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m (j + 1)) := by
          rw [hobj'' _ (lt_of_obj? hiter')]; exact hiter'
        exact ⟨ho, fun y' hy ho' _ => ⟨(hr''.holds hy rfl ho').ne_of_kind ho' ho (hit_kind _) (hit_kind' _) (hit_kind'' _),
          SVal.not_mem_inner (hr''.holds hy rfl ho') ho (hit_kind _)⟩⟩
      · have ho : st''.obj? nf = some fo := by rw [hobj'' _ (lt_of_obj? hnfo')]; exact hnfo'
        exact ⟨ho, fun y' hy ho' _ => ⟨(hr''.holds hy rfl ho').ne_of_kind ho' ho hnf_kind hnf_kind' hnf_kind'',
          SVal.not_mem_inner (hr''.holds hy rfl ho') ho hnf_kind⟩⟩
      · obtain ⟨hqG, hqo⟩ := mem_objsAt hq
        refine ⟨?_, hr''.unwritten hLive hsaO hnw (hGin _ hqG)⟩
        rw [hobj'' _ (Nat.lt_trans (hGlt _ hqG) hs'1), hG' _ hqG]; exact hqo
    have hrB := hr''.toForOfRow (x := sa.var) (ts := ts) (fun q hq => ⟨(hts q hq).1, fun y' a b c => ((hts q hq).2 y' a b c).1⟩)
      (fun q hq y' a b c => ((hts q hq).2 y' a b c).2) (fun q hq => by
        simp only [ts, List.mem_cons] at hq
        rcases hq with rfl | rfl | hq
        · exact hit_kind' _
        · exact hnf_kind'
        · obtain ⟨hqG, hqo⟩ := mem_objsAt hq
          obtain ⟨vs, hd⟩ := hGd _ hqG
          rw [show st₁.obj? q.1 = _ from hd] at hqo
          rw [← Option.some.inj hqo]; simp [denseArray, arrayPrefix]) (fun q hq y' hy' hm => by
        simp only [ts, List.mem_cons] at hq
        rcases hq with rfl | rfl | hq
        · exact hr''.fieldLocs_ne_of_kind hy' hm (hts _ (List.mem_cons_self ..)).1 (hit_kind _) (hit_kind' _) rfl
        · exact hr''.fieldLocs_ne_of_kind hy' hm (hts _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1 hnf_kind
            hnf_kind' rfl
        · obtain ⟨hqG, -⟩ := mem_objsAt hq
          exact hr''.fieldLocs_notin_deps hy' (.inl hLive) hsaO (hGin _ hqG) hm)
    rw [hL] at hrB
    have hns : mb (set s row₀[j]) ≠ .stuck := by
      intro e
      have : SM.forOf [] getR set mb j s = .stuck := by
        rw [SM.forOf_eq]; simp [hrowS, hj0, e, SM.afterBody, SM.keepsArr]
      rw [hR] at this; exact hns₀ this
    have hrowj : (getR s)[j] = row₀[j] := by simp only [hrowS]
    have hR' := hR
    rw [SM.forOf_eq] at hR'
    simp only [hjS, ↓reduceDIte, hrowj] at hR'
    have back : ∀ (s₂ : σ) (st₃ : State), Rep (Δ.forOfCtx sa.var (L₀ sa.var) ts) (st'.envs.size :: E :: es)
        ([⟨x, false, true⟩, ⟨y, false, true⟩] :: scs) s₂ st₃ →
        ∃ L', RepL Δ L' (E :: es) scs s₂ st₃ ∧ L' sa.var = L₀ sa.var ∧
          st₃.obj? r.iterator = some (arrayIterator Δ.realm.intrinsics.arrayIteratorPrototype m (j + 1)) ∧
          st₃.obj? nf = some fo ∧ ∀ l ∈ G, st₃.obj? l = st₁.obj? l := by
      rintro s₂ st₃ ⟨L', h⟩
      obtain ⟨h1, h2, h3⟩ := h.tail.ofForOf horig₀
      refine ⟨L', h1, h2, (h3 _ (List.mem_cons_self ..)).1, (h3 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1,
        fun l hl => ?_⟩
      obtain ⟨vs, hd⟩ := hGd l hl
      have hq : (l, denseArray st₁.intrinsics.arrayPrototype vs) ∈ objsAt st₁ G := by
        simp only [objsAt, List.mem_filterMap]; exact ⟨l, hl, by rw [hd]; rfl⟩
      rw [(h3 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))).1]; exact hd.symm
    refine Total.mono (hb (L₀ sa.var) ts _ (E :: es) _ st'' ⟨L, hrB⟩ hns) (fun c st₃ hc => ?_) (fun _ _ h => ?_)
    rotate_left
    · cases hm : mb (set s row₀[j]) <;> rw [hm] at h <;> simp only [outPost, StmtPost.post] at h
      · exact absurd h.1 (hnt _)
      · exact absurd hm hns
    cases hm : mb (set s row₀[j]) with
    | stuck => exact absurd hm hns
    | ok u s₂ =>
      rw [hm] at hc hR'
      simp only [SM.keepsArr] at hR'
      by_cases hkeep' : getR s₂ = getR s
      case neg => simp [hkeep'] at hR'; exact absurd hR'.symm hns₀
      simp only [hkeep', decide_true, ↓reduceIte] at hR'
      cases c <;> simp only [outPost, StmtPost.post] at hc
      obtain ⟨L', h1, h2, h3, h4, h5⟩ := back s₂ st₃ hc
      simp only [SM.afterBody, hkeep', ↓reduceIte] at hR'
      exact ⟨s₂, L', h1, h2, hkeep'.trans hgs, h3, h4, h5, by omega, hR'⟩
    | cont lb s₂ =>
      rw [hm] at hc hR'
      simp only [SM.keepsArr] at hR'
      by_cases hkeep' : getR s₂ = getR s
      case neg => simp [hkeep'] at hR'; exact absurd hR'.symm hns₀
      simp only [hkeep', decide_true, ↓reduceIte] at hR'
      cases lb with
      | none =>
        cases c <;> simp only [outPost, StmtPost.post] at hc
        obtain ⟨hlb, x', hx, hrep⟩ := hc
        rw [hx] at hrep
        obtain ⟨L', h1, h2, h3, h4, h5⟩ := back s₂ st₃ hrep
        cases hlb
        simp only [SM.afterBody, SM.continues, hkeep', ↓reduceIte] at hR'
        exact ⟨s₂, L', h1, h2, hkeep'.trans hgs, h3, h4, h5, by omega, hR'⟩
      | some lb =>
        cases c <;> simp only [outPost, StmtPost.post] at hc
        obtain ⟨hlb, x', hx, hrep⟩ := hc
        rw [hx] at hrep
        obtain ⟨L', h1, h2, h3, h4, h5⟩ := back s₂ st₃ hrep
        cases hlb
        simp only [SM.afterBody, SM.continues, List.contains_nil, Bool.false_eq_true, ↓reduceIte] at hR'
        refine ⟨iterAt (j + 1) st₃ s₂ L' h1 h3 h4 h5 (by omega), ?_⟩
        show (outPost Δ (E :: es) scs (· = scs) R).cont (some lb) st₃
        rw [← hR']; exact ⟨rfl, scs, rfl, L', h1⟩
    | brk lb s₂ =>
      rw [hm] at hc hR'
      simp only [SM.keepsArr] at hR'
      by_cases hkeep' : getR s₂ = getR s
      case neg => simp [hkeep'] at hR'; exact absurd hR'.symm hns₀
      simp only [hkeep', decide_true, ↓reduceIte] at hR'
      cases lb with
      | none =>
        cases c <;> simp only [outPost, StmtPost.post] at hc
        obtain ⟨hlb, x', hx, hrep⟩ := hc
        rw [hx] at hrep
        obtain ⟨L', h1, h2, h3, h4, h5⟩ := back s₂ st₃ hrep
        cases hlb
        refine ⟨iterAt (j + 1) st₃ s₂ L' h1 h3 h4 h5 (by omega), ?_⟩
        simp only [SM.afterBody] at hR'
        show (outPost Δ (E :: es) scs (· = scs) R).normal st₃
        rw [← hR']; exact ⟨L', h1⟩
      | some lb =>
        cases c <;> simp only [outPost, StmtPost.post] at hc
        obtain ⟨hlb, x', hx, hrep⟩ := hc
        rw [hx] at hrep
        obtain ⟨L', h1, h2, h3, h4, h5⟩ := back s₂ st₃ hrep
        cases hlb
        refine ⟨iterAt (j + 1) st₃ s₂ L' h1 h3 h4 h5 (by omega), ?_⟩
        simp only [SM.afterBody] at hR'
        show (outPost Δ (E :: es) scs (· = scs) R).brk (some lb) st₃
        rw [← hR']; exact ⟨rfl, scs, rfl, L', h1⟩
    | ret v s₂ =>
      rw [hm] at hc hR'
      simp only [SM.keepsArr] at hR'
      by_cases hkeep' : getR s₂ = getR s
      case neg => simp [hkeep'] at hR'; exact absurd hR'.symm hns₀
      simp only [hkeep', decide_true, ↓reduceIte] at hR'
      cases c <;> simp only [outPost, StmtPost.post] at hc
      obtain ⟨L', x', hx, hrep, hrel⟩ := hc
      rw [hx] at hrep
      obtain ⟨L'', h1, h2, h3, h4, h5⟩ := back s₂ st₃ ⟨L', hrep⟩
      refine ⟨iterAt (j + 1) st₃ s₂ L'' h1 h3 h4 h5 (by omega), ?_⟩
      simp only [SM.afterBody] at hR'
      show (outPost Δ (E :: es) scs (· = scs) R).ret _ st₃
      rw [← hR']
      refine ⟨L', scs, rfl, (hrep.tail.ofForOf horig₀).1, Ret.mono _ _ _ _ _ _ (fun l hl => ?_) hrel⟩
      simp only [Fn.forOfCtx, List.map_cons, List.mem_cons] at hl
      rcases hl with rfl | hl
      · exact horig₀
      · exact .inr hl
  · rintro st ⟨s, L, hr, hL, hgs, hiter, hnfo, hG, -, hR⟩
    have hitl := lt_of_obj? hiter
    obtain ⟨st', -, -, hcF, hkF, -, hst'⟩ := (iterAt _ st s L hr hiter hnfo hG (Nat.le_refl _)).finish
    rw [← hst']
    have hr' := hstep st st' s L hr (hr.realmWorld.of_kept hkF hcF) (by rw [hst']; rfl) (by rw [hst']; simp)
      (by rw [hst']; rfl) (by rw [hst']; rfl)
      (fun l hl hl' => by rw [hst', Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hl, hl']) ⟨_, hiter⟩
      (by rw [hst']; rfl)
    have hnS : ¬ vals.length < (getR s).size := by rw [hgs, hrow₀, ← hsize₀]; omega
    rw [SM.forOf_eq] at hR
    simp only [hnS, ↓reduceDIte] at hR
    show (outPost Δ (E :: es) scs (· = scs) R).normal st'
    rw [← hR]; exact ⟨L, hr'⟩

end loop

end JS.Shallow
