import JS.Shallow.InstVar

/-!
# Instance parameters

A function that writes an instance passed as a parameter, as `b.add(x)` does, owns the instance's
object and its object fields (`ownedLocs`): the body writes the fields' arrays in place. At the
exit (`callPost_exitO`), the instance's final object fields are new or among those it had.
-/

namespace JS.Shallow

open JS.Logic

variable {σ ν : Type} [VarNames ν] [Vars σ ν]

/-- The caller's view of the exit of a function that owns the objects `own`, among them instance
parameters with their object fields: the pinned object parameters the function writes hold their
final contents at the caller's locations, and an instance's final object fields are new or its
own. -/
theorem callPost_exitO {s realm : State} {l : Loc} {cl : Closure} {pins wpins : List (ν × Loc)} {writable : List ν}
    {protos : List (ν × Loc)} {frozenVars : List ν} {shared : List Loc} {own : List (Loc × SVal)}
    {params : Scope ν} {L : ν → Loc} {sc : Scope ν} {s' : σ} {st' : State}
    (h : RepL (fnCtx s realm l cl (ownedLocs s own) pins writable protos frozenVars shared) L [s.envs.size] [sc] s' st')
    (hown : own.map Prod.fst = wpins.map Prod.snd)
    (hsub : ∀ m ∈ ownedLocs s own, m ∈ ownedLocs s (wpins.map fun p => (p.2, Vars.val s' p.1)))
    (hpre : sc.take params.length = params) (hw : ∀ p ∈ wpins, p ∈ pins)
    (hpins : ∀ p ∈ wpins, ∃ sl ∈ params, sl.var = p.1 ∧ sl.init = true ∧ (Vars.val s' p.1).isObj = true)
    (hfl : ∀ p ∈ wpins, ∀ m ∈ (Vars.val s' p.1).fieldLocs st' p.2, m ∈ ownedLocs s own → m ∉ own.map Prod.fst →
      m ∈ (Vars.val s' p.1).fieldLocs s p.2)
    {ret : Value → State → Prop} {thr : Prop} {v : Value} (hret : ret v st') {sh : List Loc}
    (hsh : ∀ p ∈ wpins, ∀ m ∈ (Vars.val s' p.1).frozen st' p.2, m ∈ sh)
    (hwr : ∀ p ∈ wpins, p.1 ∈ writable := by simp) :
    (CallPost s realm (wpins.map fun p => (p.2, Vars.val s' p.1)) sh ret thr (hostOf s.host (Vars.rand s'))).ok v st' := by
  refine ⟨hret, h.world, h.realm, h.keeps.mono hsub, fun p hp => ?_, h.host⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨sl, hsl, hv, hi, ho⟩ := hpins q hq
  have hmem : sl ∈ sc := by
    rw [← hpre] at hsl
    exact List.mem_of_mem_take hsl
  have hlive : Live [sc] q.1 := ⟨sl, by simpa using hmem, hv, hi⟩
  have := (h.objs q.1 hlive ho).1
  rw [h.pins q (hw q hq)] at this
  refine ⟨this, h.oks q.1 hlive, fun m hm => ?_, fun m hm => ?_⟩
  rotate_left
  · rw [← h.pins q (hw q hq)] at hm ⊢
    obtain ⟨⟨hr, hp⟩, hdis⟩ := h.frozen q.1 (.inl hlive) m (.inr hm)
    obtain ⟨h1, -, h3⟩ := hdis q.1 (.inl hlive) ho (.inl (hwr q hq))
    refine ⟨h1.symm, h3, hr, .inr (hsh q hq m ?_)⟩
    rw [← h.pins q (hw q hq)]; exact hm
  have hm' := hm
  rw [← h.pins q (hw q hq)] at hm
  obtain ⟨-, h2, h3, -⟩ := h.inner q.1 (.inl hlive) m hm
  rcases h2 (hwr q hq) with h' | h'
  · exact .inl h'
  · by_cases hl : m ∈ own.map Prod.fst
    · rw [hown] at hl
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hl
      obtain ⟨sl', hsl', hv', hi', ho'⟩ := hpins q' hq'
      have hmem' : sl' ∈ sc := by
        rw [← hpre] at hsl'
        exact List.mem_of_mem_take hsl'
      exact absurd (h.pins q' (hw q' hq')) (h3 q'.1 (.inl ⟨sl', by simpa using hmem', hv', hi'⟩) ho')
    · exact .inr (hfl q hq m hm' h' hl)

/-- An instance whose fields hold no nested arrays or pairs shares no pairs. -/
theorem SVal.frozen_inst_flat {st : State} {l : Loc} {fs : List (PropertyKey × SVal)} (h : ∀ p ∈ fs, ∀ N, p.2 ≠ .nest N) :
    (SVal.inst fs).frozen st l = [] := by
  simp only [SVal.frozen]
  split
  · rename_i o _
    simp only [instFrozen, List.flatMap_eq_nil_iff]
    intro p hp
    have hn := h p.1 (List.of_mem_zip hp).1
    split
    · cases hv : p.1.2 with
      | nest N => exact absurd hv (hn N)
      | _ => simp [SVal.fieldFrozen]
    · rfl
  · rfl

omit [VarNames ν] in
/-- The object fields of the only live object variable, an instance that the function owns with
its object fields. -/
theorem innerOk_single {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s₀ : σ} {st : State}
    (hrecv : Δ.recv = none) (htemps : Δ.temps = []) (x₀ : ν) {fs : List (PropertyKey × SVal)}
    (hval : Vars.val s₀ x₀ = .inst fs) (hd : (SVal.inst fs).Holds st (L x₀))
    (hreal : ∀ m ∈ (SVal.inst fs).fieldLocs st (L x₀), Δ.realm.objs.size ≤ m)
    (hown : x₀ ∈ Δ.writable → ∀ m ∈ (SVal.inst fs).fieldLocs st (L x₀), m ∈ Δ.owned)
    (hother : ∀ y, Live scs y → y ≠ x₀ → (Vars.val s₀ y).isObj = false)
    (hinner : ∀ y, Live scs y → (Vars.val s₀ y).inner st (L y) = []) :
    InnerOk Δ L scs s₀ st := by
  have hlive : ∀ y, LiveR Δ scs y → Live scs y := fun y hy => by
    rcases hy with hy | hy
    · exact hy
    · rw [hrecv] at hy; cases hy
  intro x hx m hm
  by_cases hx₀ : x = x₀
  · subst hx₀
    rw [hval] at hm
    refine ⟨hreal m hm, fun hw => .inr (hown hw m hm), fun y hy ho => ?_, fun y hy hne => ?_, (fun p hp => by rw [htemps] at hp; cases hp),
      (fun y hy => by rw [hinner y (hlive y hy)]; exact List.not_mem_nil)⟩
    · by_cases hy₀ : y = x
      · subst hy₀; exact (SVal.inst_fieldLoc_ne hd hm).symm
      · rw [hother y (hlive y hy) hy₀] at ho; cases ho
    · rw [SVal.fieldLocs_nil (hother y (hlive y hy) hne)]; exact List.not_mem_nil
  · rw [SVal.fieldLocs_nil (hother x (hlive x hx) hx₀)] at hm; cases hm

omit [VarNames ν] in
/-- The prototype of the only live instance variable. -/
theorem protosOk_single {Δ : Fn ν} {L : ν → Loc} {scs : List (Scope ν)} {s₀ : σ} {st : State}
    (hrecv : Δ.recv = none) (x₀ : ν) (P : Loc) (hp : protoOf st (L x₀) = some P)
    (h : ∀ p ∈ Δ.protos, Live scs p.1 → p = (x₀, P)) : ProtosOk Δ L scs s₀ st := by
  intro p hmem hx _ _
  rcases hx with hx | hx
  · rw [h p hmem hx]; exact hp
  · rw [hrecv] at hx; cases hx

theorem SVal.FieldHolds.not_closure {st : State} {l : Loc} {v : SVal} (h : v.FieldHolds st l) {o : Obj}
    (ho : st.obj? l = some o) (c : Closure) : o.kind ≠ .closure c := by
  cases v with
  | arr vs => rw [show st.obj? l = _ from h] at ho; cases ho; simp [denseArray, arrayPrefix]
  | record fs => rw [show st.obj? l = _ from h] at ho; cases ho; simp [recordObject]
  | nest N =>
    obtain ⟨_, hd⟩ := N.dense h.1 l (List.mem_cons_self ..)
    rw [show st.obj? l = _ from hd] at ho; cases ho; simp [denseArray, arrayPrefix]
  | _ => exact h.elim

/-- The objects a function owns for an instance parameter it writes, the instance and its object
fields, hold no closures. -/
theorem ownedLocs_inst_not_closure {st : State} {l : Loc} {fs : List (PropertyKey × SVal)}
    (hd : (SVal.inst fs).Holds st l) :
    ∀ l' ∈ ownedLocs st [(l, .inst fs)], ∀ o, st.obj? l' = some o → ∀ c, o.kind ≠ .closure c := by
  intro l' hl o ho c
  simp only [ownedLocs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact hd.not_closure rfl (fun h => nomatch h) ho c
  · obtain ⟨P, ls, -, hob, hf, -, -⟩ := hd
    simp only [SVal.fieldLocs, hob, recordObject, propLocs_instProps, objLocs, List.mem_map, List.mem_filter] at hl
    obtain ⟨q, ⟨hq, hobj⟩, rfl⟩ := hl
    exact (hf q hq hobj).1.not_closure ho c

end JS.Shallow
