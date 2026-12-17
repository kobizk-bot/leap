import JS.Shallow.Closure
import JS.Shallow.ReadOnly

namespace JS.Shallow
open JS.Logic

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ]

/-- The context of an arrow call with the module's realm, owned arguments and the pairs `shared`
the caller lends. -/
def namedArrowCtx (s realm : State) (cl : Closure) (owned : List Loc) (pins : List (ν × Loc))
    (writable : List ν) (shared : List Loc) : Fn ν :=
  ⟨s, realm, s.envs.size, cl.env, ⟨none, none, .undefined⟩, s.objs.size, owned, pins, writable, [], true, none, [], [],
    shared⟩

/-- A module-bound arrow with its code and closure environment. -/
def ArrowAt (s : State) (l : Loc) (f : Function) (env : EnvLoc) : Prop :=
  ∃ o c, s.obj? l = some o ∧ o.kind = .closure c ∧ c.code = .function f ∧ c.env = env ∧ c.kind = .arrow

theorem ArrowAt.callable {st : State} {l : Loc} {f : Function} {env : EnvLoc} (h : ArrowAt st l f env) :
    Callable st (.object l) := by
  obtain ⟨o, c, ho, hk, -⟩ := h
  exact ⟨l, o, rfl, ho, .inl ⟨c, hk⟩⟩

theorem ArrowAt.keepsBut {s s' : State} {owned : List Loc} {l : Loc} {f : Function} {env : EnvLoc}
    (h : ArrowAt s l f env) (hk : KeepsBut s s' owned)
    (hown : ∀ l' ∈ owned, ∀ o, s.obj? l' = some o → ∀ c, o.kind ≠ .closure c) : ArrowAt s' l f env := by
  obtain ⟨o, c, ho, hkd, hcode, henv, hkind⟩ := h
  have hl : l ∉ owned := fun hm => hown l hm o ho c hkd
  exact ⟨o, c, (hk.obj l (lt_of_obj? ho) hl).trans ho, hkd, hcode, henv, hkind⟩

theorem link_namedArrow {s realm : State} {l : Loc} {o : Obj} {cl : Closure} {body : List Stmt} {shared : List Loc}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : ArrowFunction cl (params.map fun sl => VarNames.name sl.var) body)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ) (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν)
    (hpins : ∀ p ∈ pins, L p.1 = p.2)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hobjs : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      (Vars.val s₀ sl.var).Holds s (L sl.var) ∧ realm.objs.size ≤ L sl.var ∧
        (sl.var ∈ writable → L sl.var ∈ owned) ∧ (sl.var, L sl.var) ∈ pins)
    (hdistinct : ∀ x ∈ params, ∀ y ∈ params, (Vars.val s₀ x.var).isObj = true →
      (Vars.val s₀ y.var).isObj = true → x.var ≠ y.var → (x.var ∈ writable ∨ y.var ∈ writable) →
        L x.var ≠ L y.var)
    (hnest : ∀ x ∈ params, ∀ m ∈ (Vars.val s₀ x.var).inner s (L x.var), realm.objs.size ≤ m ∧ x.var ∉ writable ∧
      ∀ y ∈ params, (Vars.val s₀ y.var).isObj = true → y.var ∈ writable →
        L y.var ≠ m ∧ m ∉ (Vars.val s₀ y.var).inner s (L y.var))
    (hflat : ∀ sl ∈ params, ∀ fs, Vars.val s₀ sl.var ≠ .inst fs)
    (hfrozen : FrozenOk (namedArrowCtx s realm cl owned pins writable shared) L [params ++ lex] s₀ s)
    (hhost : HostRep s (Vars.rand s₀) s)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (namedArrowCtx s realm cl owned pins writable shared) [params ++ lex] body m [scN] (FnA params))
    (hns : m s₀ ≠ .stuck) {Q : Post Value} (hq : FnExit (namedArrowCtx s realm cl owned pins writable shared) params scN (m s₀) Q) :
    Total (callFunction · (.object l) .undefined (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var))) Q s := by

  let args := params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var)
  refine callFunction_arrowFunction ho hk hc ?_
  let Δ : Fn ν := namedArrowCtx s realm cl owned pins writable shared
  let R := arrowEnvRec cl (params.map fun sl => VarNames.name sl.var) args (lexicalNames body)
  have hargs : paramBindings (params.map fun sl => VarNames.name sl.var) args = params.map (bindingOf L s₀) :=
    paramBindings_map params hp
  have hrec : R = Δ.record ((params ++ lex).map (bindingOf L s₀)) := by
    simp only [R, Δ, arrowEnvRec, namedArrowCtx, Fn.record, Fn.pre, ↓reduceIte, List.nil_append,
      List.map_append, hargs, hlex, List.map_map]
    congr 2
    exact List.map_congr_left fun sl hsl => by simp [bindingOf, hlinit sl hsl]
  have hwf : EnvWF s s.envs.size R := by
    refine ⟨fun e he => ?_, fun xb hxb v hv => ?_, fun b hb => by cases hb⟩
    · cases he; exact hw.closure_env ho hk
    · simp only [R, arrowEnvRec, hargs, List.mem_append] at hxb
      rcases hxb with hxb | hxb
      · obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 hxb
        have hi := (hp sl hsl).1
        simp only [bindingOf, hi, ↓reduceIte, Option.some.injEq] at hv
        subst v
        cases hob : (Vars.val s₀ sl.var).isObj
        · cases hs : Vars.val s₀ sl.var <;> simp_all [SVal.isObj, SVal.enc, Value.Valid]
        · rw [SVal.enc_obj hob]; exact (hobjs sl hsl hob).1.lt hob
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hxb; cases hv
  have hw' := hw.pushEnv hwf
  have hx : Extends s { s with envs := s.envs.push R } := Extends.pushEnv R
  have hlive : ∀ x, Live [params ++ lex] x → ∃ sl ∈ params, sl.var = x := by
    rintro x ⟨sl, hsl, rfl, hi⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · exact ⟨sl, hsl, rfl⟩
    · rw [hlinit sl hsl] at hi; cases hi
  have hr : RepL Δ L [Δ.fenv] [params ++ lex] s₀ { s with envs := s.envs.push R } := by
    have hin : ∀ x, Live [params ++ lex] x →
        (Vars.val s₀ x).inner { s with envs := s.envs.push R } (L x) = (Vars.val s₀ x).inner s (L x) := by
      intro x hxl
      obtain ⟨sl, hsl, rfl⟩ := hlive x hxl
      by_cases hob : (Vars.val s₀ sl.var).isObj = true
      · exact SVal.inner_kept (hobjs sl hsl hob).1 hx.kept
      · simp only [SVal.inner_scalar (by simpa using hob)]
    refine ⟨hrw, hw', hrx.trans hx, KeepsBut.of_extends hx, hrx, Nat.le_refl _,
      hw.closure_env ho hk, .fn (by rw [← hrec]; exact env?_top), hnd, ?_, ?_, ?_, hpins,
      (fun p hp => by cases hp), ?_, (fun r hr => by cases hr), ?_,
      (fun p hp => by cases hp), hfrozen.kept hx.obj hx.intrinsics (fun x hx' hob => by
        rcases hx' with hx' | hx'
        · obtain ⟨sl, hsl, rfl⟩ := hlive x hx'
          exact (hobjs sl hsl hob).1
        · cases hx'), hhost.congr rfl⟩
    · intro x hxl
      obtain ⟨sl, hsl, rfl⟩ := hlive x hxl
      exact hoks sl hsl
    · intro x hxl hob
      obtain ⟨sl, hsl, rfl⟩ := hlive x hxl
      obtain ⟨hd, h1, h2, h3⟩ := hobjs sl hsl hob
      exact ⟨hd.kept hx.kept, h1, fun hw => .inr (h2 hw), fun _ => .inr (List.mem_map.2 ⟨_, h3, rfl⟩)⟩
    · intro x y hxl hyl ha hb hne
      obtain ⟨sx, hsx, rfl⟩ := hlive x hxl
      obtain ⟨sy, hsy, rfl⟩ := hlive y hyl
      exact hdistinct sx hsx sy hsy ha hb hne
    · intro x hxl
      obtain ⟨sl, hsl, rfl⟩ := hlive x hxl
      rw [hin _ hxl]
      refine ⟨fun m hm => ?_, fun hwx => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hnest sl hsl m hm
        refine ⟨h1, fun hwx => absurd hwx h2, fun y hyl hoy _ hwy => ?_⟩
        obtain ⟨sl', hsl', rfl⟩ := hlive y hyl
        rw [hin _ hyl]
        exact h3 sl' hsl' hoy (hwy.resolve_left h2)
      · cases hi : (Vars.val s₀ sl.var).inner s (L sl.var) with
        | nil => simp
        | cons m ms => exact absurd hwx (hnest sl hsl m (by rw [hi]; exact List.mem_cons_self ..)).2.1
    · rintro x (hxl | hxl) m hm
      · obtain ⟨sl, hsl, rfl⟩ := hlive x hxl
        have hf := hflat sl hsl
        cases hs : Vars.val s₀ sl.var <;> simp_all [SVal.fieldLocs]
      · cases hxl
  refine Total.mono (hbody Δ.fenv [] s₀ _ ⟨L, hr⟩ hns) (fun cpl st' hcpl => ?_) (fun v st' hv => ?_)
  · revert hq hcpl
    cases m s₀ with
    | ok u s' =>
      intro hq hcpl
      cases cpl <;> simp only [outPost, StmtPost.post] at hcpl
      obtain ⟨L', hL'⟩ := hcpl
      exact hq L' st' hL'
    | ret r s' =>
      intro hq hcpl
      cases cpl <;> simp only [outPost, StmtPost.post] at hcpl
      obtain ⟨L', x, ⟨sc, rfl, hpre⟩, hL', hrel⟩ := hcpl
      exact hq.1 L' sc st' _ hpre hL' hrel
    | brk => intro hq; exact hq.elim
    | cont => intro hq; exact hq.elim
    | stuck => intro hq; exact hq.elim
  · revert hq hv
    cases m s₀ <;> intro hq hv <;> simp only [outPost, StmtPost.post, StmtPost.ofCall] at hv ⊢ <;>
      first | exact hv.elim | exact hq.elim | skip
    obtain ⟨ht, L', x, ⟨sc, rfl, hpre⟩, hL'⟩ := hv
    exact hq.2 ht L' sc st' v hpre hL'


theorem link_runArrow {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {s realm : State} {l : Loc} {o : Obj}
    {cl : Closure} {body : List Stmt} {shared : List Loc}
    (hw : World s) (hrw : World realm) (hrx : Extends realm s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : ArrowFunction cl (params.map fun sl => VarNames.name sl.var) body)
    (hp : ∀ sl ∈ params, sl.init = true ∧ sl.mutable = true)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ) (owned : List Loc) (pins : List (ν × Loc)) (writable : List ν)
    (hpins : ∀ p ∈ pins, L p.1 = p.2)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hobjs : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = true →
      (Vars.val s₀ sl.var).Holds s (L sl.var) ∧ realm.objs.size ≤ L sl.var ∧
        (sl.var ∈ writable → L sl.var ∈ owned) ∧ (sl.var, L sl.var) ∈ pins)
    (hdistinct : ∀ x ∈ params, ∀ y ∈ params, (Vars.val s₀ x.var).isObj = true →
      (Vars.val s₀ y.var).isObj = true → x.var ≠ y.var → (x.var ∈ writable ∨ y.var ∈ writable) →
        L x.var ≠ L y.var)
    (hnest : ∀ x ∈ params, ∀ m ∈ (Vars.val s₀ x.var).inner s (L x.var), realm.objs.size ≤ m ∧ x.var ∉ writable ∧
      ∀ y ∈ params, (Vars.val s₀ y.var).isObj = true → y.var ∈ writable →
        L y.var ≠ m ∧ m ∉ (Vars.val s₀ y.var).inner s (L y.var))
    (hfrozen : FrozenOk (namedArrowCtx s realm cl owned pins writable shared) L [params ++ lex] s₀ s)
    (hhost : HostRep s (Vars.rand s₀) s)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (namedArrowCtx s realm cl owned pins writable shared) [params ++ lex] body m [scN] (FnA params))
    {α : Type} {onRet : ρ → σ → Option α} {onOk : σ → Option α} {a : α} (hm : runModel m s₀ onRet onOk = some a)
    {Q : Post Value}
    (hret : ∀ r s', onRet r s' = some a → ∀ L sc st' w, sc.take params.length = params →
      RepL (namedArrowCtx s realm cl owned pins writable shared) L [s.envs.size] [sc] s' st' →
        Ret.rel s (pins.map Prod.snd) r w st' → Q.ok w st')
    (hthrow : ∀ r s', onRet r s' = some a → Ret.thrown r → ∀ L sc st' w, sc.take params.length = params →
      RepL (namedArrowCtx s realm cl owned pins writable shared) L [s.envs.size] [sc] s' st' → Q.throw w st')
    (hok : ∀ s', onOk s' = some a → ∀ L st',
      RepL (namedArrowCtx s realm cl owned pins writable shared) L [s.envs.size] [scN] s' st' → Q.ok .undefined st')
    (hflat : ∀ sl ∈ params, ∀ fs, Vars.val s₀ sl.var ≠ .inst fs := by link_flat) :
    Total (callFunction · (.object l) .undefined (params.map fun sl => (Vars.val s₀ sl.var).enc (L sl.var))) Q s := by
  rcases runModel_some hm with ⟨r, s', hb, hout⟩ | ⟨s', hb, hout⟩
  · exact link_namedArrow hw hrw hrx ho hk params lex hc hp hlex hlinit hnd L s₀ owned pins writable hpins hoks hobjs
      hdistinct hnest hflat hfrozen hhost hbody (by rw [hb]; simp) (by rw [hb]; exact ⟨hret r s' hout, hthrow r s' hout⟩)
  · exact link_namedArrow hw hrw hrx ho hk params lex hc hp hlex hlinit hnd L s₀ owned pins writable hpins hoks hobjs
      hdistinct hnest hflat hfrozen hhost hbody (by rw [hb]; simp) (by rw [hb]; exact hok s' hout)

/-- The caller's view of a function exit: the function scope's parameters are live, and the
pinned object parameters the function writes hold their final contents at the caller's
locations. -/
theorem callPost_exitArrow {s realm : State} {cl : Closure} {pins wpins : List (ν × Loc)} {writable : List ν}
    {shared : List Loc} {params : Scope ν} {L : ν → Loc} {sc : Scope ν} {s' : σ} {st' : State}
    (h : RepL (namedArrowCtx s realm cl (wpins.map Prod.snd) pins writable shared) L [s.envs.size] [sc] s' st')
    (hpre : sc.take params.length = params) (hw : ∀ p ∈ wpins, p ∈ pins)
    (hpins : ∀ p ∈ wpins, ∃ sl ∈ params, sl.var = p.1 ∧ sl.init = true ∧ (Vars.val s' p.1).isObj = true)
    {ret : Value → State → Prop} {thr : Prop} {v : Value} (hret : ret v st') {sh : List Loc}
    (hsh : ∀ p ∈ wpins, ∀ m ∈ (Vars.val s' p.1).frozen st' p.2, m ∈ sh)
    (hwr : ∀ p ∈ wpins, p.1 ∈ writable := by simp) :
    (CallPost s realm (wpins.map fun p => (p.2, Vars.val s' p.1)) sh ret thr (hostOf s.host (Vars.rand s'))).ok v st' := by
  refine ⟨hret, h.world, h.realm, ?_, fun p hp => ?_, h.host⟩
  · have := h.keeps
    simp only [namedArrowCtx] at this
    refine this.mono fun l hl => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
    exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hq, List.mem_cons_self⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨sl, hsl, hv, hi, ho⟩ := hpins q hq
  have hmem : sl ∈ sc := by
    rw [← hpre] at hsl
    exact List.mem_of_mem_take hsl
  have hlive : Live [sc] q.1 := ⟨sl, by simpa using hmem, hv, hi⟩
  have := (h.objs q.1 hlive ho).1
  rw [h.pins q (hw q hq)] at this
  refine ⟨this, h.oks q.1 hlive, fun m hm => .inl ?_, fun m hm => ?_⟩
  rotate_left
  · rw [← h.pins q (hw q hq)] at hm ⊢
    obtain ⟨⟨hr, -⟩, hdis⟩ := h.frozen q.1 (.inl hlive) m (.inr hm)
    obtain ⟨h1, -, h3⟩ := hdis q.1 (.inl hlive) ho (.inl (hwr q hq))
    refine ⟨h1.symm, h3, hr, .inr (hsh q hq m ?_)⟩
    rw [← h.pins q (hw q hq)]; exact hm
  rw [← h.pins q (hw q hq)] at hm
  obtain ⟨-, h2, h3, -⟩ := h.inner q.1 (.inl hlive) m hm
  rcases h2 (hwr q hq) with h' | h'
  · exact h'
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h'
    obtain ⟨sl', hsl', hv', hi', ho'⟩ := hpins q' hq'
    have hmem' : sl' ∈ sc := by
      rw [← hpre] at hsl'
      exact List.mem_of_mem_take hsl'
    exact absurd (h.pins q' (hw q' hq')) (h3 q'.1 (.inl ⟨sl', by simpa using hmem', hv', hi'⟩) ho')

/-- The caller's view of a function exit by a thrown exception. -/
theorem callPost_throwArrow {s realm : State} {cl : Closure} {pins : List (ν × Loc)} {writable : List ν}
    {shared : List Loc} {owned : List Loc} {L : ν → Loc} {sc : Scope ν} {s' : σ} {st' : State}
    (h : RepL (namedArrowCtx s realm cl owned pins writable shared) L [s.envs.size] [sc] s' st')
    {own : List (Loc × SVal)} (hown : own.map Prod.fst = owned) {sh : List Loc}
    {ret : Value → State → Prop} {thr : Prop} (ht : thr) {v : Value} :
    (CallPost s realm own sh ret thr (hostOf s.host (Vars.rand s'))).throw v st' := by
  refine ⟨ht, h.world, h.realm, ?_, h.host⟩
  have := h.keeps
  simp only [namedArrowCtx] at this
  refine this.mono fun l hl => ?_
  rw [← hown] at hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact List.mem_flatMap.2 ⟨_, hq, List.mem_cons_self⟩


end JS.Shallow
