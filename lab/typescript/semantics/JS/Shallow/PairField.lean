import JS.Shallow.Pair
import JS.Shallow.ReadOnly

/-!
# Arrays of pairs in fields

An instance field holding an array of immutable pairs, `[A, B][]`: its array at a location of its
own, which the instance owns, and its pairs, which other values may share (`FrozenSafe`).
`PairsR` gives the array of pairs an expression without effects evaluates to: the receiver's field
(`PairsR.this`), with its length (`pure_lengthP`) and its elements (`pair_elemP`), also at a key
whose effects write nothing (`pair_elemPR`).
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- The array of pairs with the contents `get` that an expression without effects evaluates to,
whose pairs values may share. -/
def PairsR {α β : Type} [Prim α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (ae : Expr)
    (get : σ → Array (α × β)) : Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st → ∃ m, evalP st E ae = some (.object m) ∧
    Nested.ArrAt st m (get s) ∧ ∀ p ∈ Nested.frozenAt st m (get s), FrozenSafe Δ L scs s st p

/-- An array of pairs in a field of the receiver. -/
theorem PairsR.this {α β : Type} [Prim α] [Prim β] {r : ν} (hrecv : RecvAt Δ r)
    (F : σ → List (PropertyKey × SVal)) (hF : ∀ s, Vars.val s r = .inst (F s)) (i : Nat) (key : String)
    (get : σ → Array (α × β)) (hi : ∀ s, (F s)[i]? = some (.string (ofString key), .nest (Nest.of (get s)))) :
    PairsR Δ scs (.member .this key) get := fun L E es s st hr => by
  have hlt : i < (F s).length := by
    have := hi s; rw [List.getElem?_eq_some_iff] at this; exact this.1
  have hfi : (F s)[i]'hlt = (.string (ofString key), .nest (Nest.of (get s))) := by
    have := hi s; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
  have hd := hr.holdsR (.inr hrecv.1) (by rw [hF s]; rfl)
  rw [hF s] at hd
  obtain ⟨m, o, ho, hp, -, -, hob⟩ := hd.field hlt
  rw [hfi] at hp hob
  obtain ⟨hfh, -, -⟩ := hob rfl
  obtain ⟨P, ls, hlen, ho', -, -, -, hmi⟩ :=
    hd.fieldLoc hlt (by rw [hfi]; rfl) ho (by rw [hfi]; simpa [SVal.enc] using hp)
  have he := hr.evalP_recv hrecv
  simp only [evalP] at he
  have hget : getMemberP st (.object (L r)) (.string (ofString key)) = some (.object m) := by
    simp only [getMemberP, propertyKeyP, Option.bind_some]
    simpa [SVal.enc] using getPropP_own ho hp
  refine ⟨m, by simp only [evalP]; rw [he]; exact hget, hfh.1, fun p hpm => ?_⟩
  have hls : ls[i]'(hlen ▸ hlt) = m := by
    rw [List.getElem?_eq_getElem (hlen ▸ hlt)] at hmi; exact Option.some.inj hmi
  refine hr.frozen r (.inr hrecv.1) p (.inr ?_)
  rw [hF s, SVal.frozen_inst ho', List.mem_flatMap]
  refine ⟨((F s)[i]'hlt, ls[i]'(hlen ▸ hlt)), zip_getElem_mem hlen hlt, ?_⟩
  rw [hfi, hls]; exact hpm

/-- `a.length` of an array of pairs. -/
theorem pure_lengthP {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    (ha : PairsR Δ scs ae get) : SimPure Δ scs (.member ae "length") (fun s => some (len (get s))) := by
  intro L E es s st c hr hc
  cases hc
  obtain ⟨m, hev, ⟨vals, hd, hlen, -⟩, -⟩ := ha L E es s st hr
  have hsize := hd.length_le hr.world
  refine ⟨?_, by show ((get s).size : Int).natAbs ≤ 2^53; omega⟩
  simp only [evalP, hev, Option.bind_some, hd.getMemberP_length, Enc.enc, len, hlen]
  rfl

/-- The element `a[i]` of an array of pairs, which values may share. -/
theorem pair_elemP {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    (ha : PairsR Δ scs ae get) {ei : Expr} {fi : σ → Option Int} (hi : SimPure Δ scs ei fi) :
    SimPair Δ scs (.index ae ei) (fun s => (fi s).bind fun i => idx (get s) i) := by
  intro L E es s st p hr hp
  simp only [Option.bind_eq_some_iff] at hp
  obtain ⟨i, hiv, hp⟩ := hp
  simp only [idx] at hp
  split at hp <;> cases hp
  rename_i hin
  obtain ⟨m, hev, hh, hz⟩ := ha L E es s st hr
  obtain ⟨v, hv, ⟨l, rfl, hdl⟩, -, hfz⟩ := getMemberP_elem hr.world hh hin
  refine ⟨l, ?_, hdl, hz l (hfz l (by simp [Nested.frozen]))⟩
  simp only [evalP, hev, Option.bind_some, (hi L E es s st i hr hiv).1, Enc.enc, hv]

/-- An expression whose effects write nothing, whose value is a pair that `f` gives: a dense array
of its two encodings, which values may share. -/
def SimPairR {α β : Type} [Prim α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr)
    (f : σ → Option (α × β)) : Prop :=
  ∀ L E es s st p, RepL Δ L (E :: es) scs s st → f s = some p →
    Total (evalExpr · E e) ⟨fun v st' => ∃ l, v = .object l ∧ DenseArray st' l [Enc.enc p.1, Enc.enc p.2] ∧
      FrozenSafe Δ L scs s st' l ∧ RepL Δ L (E :: es) scs s st' ∧ Extends st st', fun _ _ => False⟩ st

/-- The element `a[k]` of an array of pairs, with a key whose effects write nothing. -/
theorem pair_elemPR {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    (ha : PairsR Δ scs ae get) {k : Expr} {mk : σ → Option (Int × σ)} (hk : SimER Δ scs k mk) :
    SimPairR Δ scs (.index ae k) (fun s => (mk s).bind fun p => idx (get p.2) p.1) := by
  intro L E es s st v hr hv
  simp only [Option.bind_eq_some_iff] at hv
  obtain ⟨⟨x, s₁⟩, hx, hv⟩ := hv
  obtain ⟨hs₁, ht⟩ := hk L E es s st x s₁ hr hx
  subst s₁
  simp only [idx] at hv
  split at hv <;> cases hv
  rename_i hin
  refine evalExpr_index ?_
  obtain ⟨m, hl, -⟩ := ha L E es s st hr
  refine Total.of_converges (evalP_converges ae hl) (Total.mono ht (fun kv st' ⟨hkv, _, hr', hx'⟩ => ?_)
    (fun _ _ h => h.elim))
  obtain ⟨m', hl', hh, hz⟩ := ha L E es s st' hr'
  rw [evalP_extends hx' ae hl] at hl'
  cases hl'
  subst hkv
  obtain ⟨w, hw, ⟨l, rfl, hdl⟩, -, hfz⟩ := getMemberP_elem hr'.world hh hin
  exact ⟨_, by simpa only [Enc.enc] using hw, l, rfl, hdl, hz l (hfz l (by simp [Nested.frozen])), hr', hx'⟩

/-- Writing the array of an array-of-pairs field of an instance variable the body may write: it
becomes the array of the shareable pairs at `refs`, which hold the new contents. -/
theorem RepL.writeFieldPairs {α β : Type} [Prim α] [Prim β] {L : ν → Loc} {s : σ} {st : State}
    {Es : List EnvLoc} (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) (hwr : x ∈ Δ.writable)
    {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs) {i : Nat} (hi : i < fs.length)
    {a : Array (α × β)} (hfi : (fs[i]'hi).2 = .nest (Nest.of a)) {m : Loc}
    (hm : ∃ o, st.obj? (L x) = some o ∧ o.ownProperty? (fs[i]'hi).1 = some (.data (.object m)))
    {a' : Array (α × β)} {refs : List Loc} (hlen' : refs.length = a'.size) (hsize : refs.length ≤ 2^32 - 1)
    (hpairs : ∀ k (hk : k < refs.length) (hk' : k < a'.size),
      DenseArray st refs[k] [Enc.enc a'[k].1, Enc.enc a'[k].2])
    (hsafe : ∀ p ∈ refs, FrozenSafe Δ L scs s st p)
    {s' : σ} (hx' : Vars.val s' x = .inst (fs.set i ((fs[i]'hi).1, .nest (Nest.of a'))))
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s) :
    RepL Δ L Es scs s' (RepL.arrayWrite st m (refs.map .object)) := by
  have hobx : (Vars.val s x).isObj = true := by rw [hfs]; rfl
  have hd := h.holdsR hx hobx
  rw [hfs] at hd
  have hob : (fs[i]'hi).2.isObj = true := by rw [hfi]; rfl
  obtain ⟨o, ho, hmo⟩ := hm
  obtain ⟨P, ls, hlen, ho', hf, hnd, hkeys, hmi⟩ := hd.fieldLoc hi hob ho hmo
  have hmi' : ls[i]'(hlen ▸ hi) = m := by
    rw [List.getElem?_eq_getElem (hlen ▸ hi)] at hmi; exact Option.some.inj hmi
  have hmem : ((fs[i]'hi), m) ∈ fs.zip ls := by
    have := zip_getElem_mem hlen hi
    rwa [hmi'] at this
  have hfh : (fs[i]'hi).2.FieldHolds st m := (hf _ hmem hob).1
  rw [hfi] at hfh
  obtain ⟨⟨vals, hfm, -, -⟩, -⟩ := hfh
  have hmx : m ≠ L x := (hf _ hmem hob).2
  have hminner : m ∈ (Vars.val s x).fieldLocs st (L x) := by
    rw [hfs, SVal.fieldLocs_inst ho']; exact mem_objLocs hmem hob
  obtain ⟨hmr, hmw, hmL, hmI, hmT, hmN⟩ := h.inner x hx m hminner
  have hlt : m < st.objs.size := lt_of_obj? hfm
  have hvalid : ∀ v ∈ refs.map Value.object, v.Valid st := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    exact lt_of_obj? (hpairs k hk (hlen' ▸ hk))
  have hwf : ObjWF st m (denseArray st.intrinsics.arrayPrototype (refs.map .object)) :=
    ObjWF.denseArray (hfm.proto_lt h.world) (by simpa using hsize) hvalid
  obtain ⟨hw, hxr⟩ := World.setObj h.realmWorld h.realm h.world.cells hmr hwf
  have hst : ∀ k, k ≠ m → (RepL.arrayWrite st m (refs.map .object)).obj? k = st.obj? k := by
    intro k hk; simp [RepL.arrayWrite, Ne.symm hk]
  have hst' : ∀ k, k < st.objs.size → k ∉ [m] → (RepL.arrayWrite st m (refs.map .object)).obj? k = st.obj? k :=
    fun k _ hk => hst k (by simpa using hk)
  have hint : (RepL.arrayWrite st m (refs.map .object)).intrinsics = st.intrinsics := rfl
  -- the pairs are other objects than the written array
  have hrefm : ∀ p ∈ refs, p ≠ m := by
    intro p hp e
    subst e
    exact ((hsafe _ hp).2 x hx hobx (.inl hwr)).2.2 hminner
  -- the pairs of the instance are other objects than the written array
  have hmz : ∀ y, LiveR Δ scs y → m ∉ (Vars.val s y).frozen st (L y) := fun y hy hm' =>
    ((h.frozen y hy m (.inr hm')).2 x hx hobx (.inl hwr)).2.2 hminner
  -- the new field
  have hnewF : (SVal.nest (Nest.of a')).FieldHolds (RepL.arrayWrite st m (refs.map .object)) m := by
    refine ⟨⟨refs.map .object, by simp [RepL.arrayWrite, DenseArray, hlt], by simpa using hlen', fun p hp => ?_⟩, ?_⟩
    · obtain ⟨k, h1, h2, rfl⟩ := mem_zip_iff_getElem.1 hp
      simp only [List.length_map] at h1
      simp only [List.getElem_map, Array.getElem_toList]
      have hk' : k < a'.size := by simpa using h2
      refine ⟨refs[k], rfl, ?_⟩
      have := hpairs k h1 hk'
      show (RepL.arrayWrite st m (refs.map .object)).obj? refs[k] = _
      rw [hst _ (hrefm _ (List.getElem_mem h1))]; exact this
    · show Nested.innerAt _ m a' = []
      simp [Nested.innerAt, Nested.locs]
  have hfrozenF : Nested.frozenAt (RepL.arrayWrite st m (refs.map .object)) m a' ⊆ refs := by
    intro p hp
    simp only [Nested.frozenAt, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    have hel : elemsAt (RepL.arrayWrite st m (refs.map .object)) m = refs.map .object := by
      simp [elemsAt, RepL.arrayWrite, hlt, denseArray, arrayPrefix, filterMap_denseProps]
    rw [hel] at hq
    obtain ⟨k, h1, h2, rfl⟩ := mem_zip_iff_getElem.1 hq
    simp only [List.getElem_map, Nested.frozen, List.mem_singleton] at hpq
    subst hpq
    exact List.getElem_mem (by simpa using h1)
  -- the instance after the write
  have hfj : ∀ j (hj : j < fs.length) (hj' : j < ls.length), j ≠ i → (fs[j]'hj).2.isObj = true →
      ls[j]'hj' ≠ m ∧ m ∉ (fs[j]'hj).2.fieldFrozen st (ls[j]'hj') := by
    intro j hj hj' hji hoj
    have hmem' : ((fs[j]'hj), (ls[j]'hj')) ∈ fs.zip ls := zip_getElem_mem' hj hj'
    refine ⟨fun e => hji (objLocs_inj hlen hnd hj hi hj' (hlen ▸ hi) hoj hob (e.trans hmi'.symm)), fun hm' => ?_⟩
    exact hmz x hx (by rw [hfs, SVal.frozen_inst ho']; exact List.mem_flatMap.2 ⟨_, hmem', hm'⟩)
  have hoN : (RepL.arrayWrite st m (refs.map .object)).obj? (L x) = some (recordObject P (instProps (fs.set i ((fs[i]'hi).1, .nest (Nest.of a'))) ls)) := by
    rw [hst _ (Ne.symm hmx), ho', instProps_set hi hlen (fun m => by rw [hfi]; rfl)]
  have hnew : (SVal.inst (fs.set i ((fs[i]'hi).1, .nest (Nest.of a')))).Holds (RepL.arrayWrite st m (refs.map .object)) (L x) := by
    refine ⟨P, ls, by simpa using hlen, hoN, fun q hq hqo => ?_, ?_, ?_⟩
    · rcases zip_set_mem hq with ⟨m', hm', rfl⟩ | ⟨j, hj, hj', hji, rfl⟩
      · rw [hmi] at hm'; cases hm'
        exact ⟨hnewF, hmx⟩
      · obtain ⟨h1, h2⟩ := hfj j hj hj' hji hqo
        have hmem' : ((fs[j]'hj), (ls[j]'hj')) ∈ fs.zip ls := zip_getElem_mem' hj hj'
        exact ⟨(SVal.FieldHolds.setObj (hf _ hmem' hqo).1 h1 h2).1, (hf _ hmem' hqo).2⟩
    · rw [objLocs_set hi hlen (by rw [hfi]; rfl)]; exact hnd
    · have : (fs.map Prod.fst).set i (fs[i]'hi).1 = fs.map Prod.fst := by
        conv => rhs; rw [← List.set_getElem_self (as := fs.map Prod.fst) (i := i) (by simpa using hi)]
        simp
      simpa [this] using hkeys
  have hok' : (Vars.val s' x).Ok := by
    have hok : (Vars.val s x).Ok := by
      rcases hx with hx | hx
      · exact h.oks x hx
      · exact (h.recv x hx).2.2.1
    rw [hfs] at hok; rw [hx']
    intro q hq k hk
    rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact hok q hq k hk
    · cases hk
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y; by_cases hy : y = x
    · subst hy; rw [hx', hfs]; rfl
    · rw [hother y hy]
  have hneL : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → L y ≠ m := hmL
  have hframe : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ≠ x →
      (Vars.val s y).Holds st (L y) → (Vars.val s y).Holds (RepL.arrayWrite st m (refs.map .object)) (L y) :=
    fun y hy hoy hne hv => hv.frame hst' hint (by simpa using hneL y hy hoy)
      (fun _ _ k hk fs' => by simp at hk; subst hk; exact DenseArray.not_record hfm fs')
      (fun k hk => by simp at hk; subst hk; exact hmN y hy)
      (fun k hk => by simp at hk; subst hk; exact hmI y hy hne)
      (fun k hk => by simp at hk; subst hk; exact hmz y hy)
  have hin : ∀ y, LiveR Δ scs y →
      (Vars.val s' y).fieldLocs (RepL.arrayWrite st m (refs.map .object)) (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      rw [hx', hfs, SVal.fieldLocs_inst hoN, SVal.fieldLocs_inst ho', objLocs_set hi hlen (by rw [hfi]; rfl)]
    · rw [hother y hyx]
      cases hv : Vars.val s y with
      | inst fs' => exact SVal.fieldLocs_kept (hst _ (hneL y hy (by rw [hv]; rfl)))
      | _ => rfl
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hv : sl.var = x
    · simp [bindingOf, hv, hx', hfs, SVal.enc]
    · simp [bindingOf, hother _ hv]
  -- the pairs: those of the other fields and the new ones, all shareable
  have hdep : ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s y).isObj = true →
      (Vars.val s y).inner (RepL.arrayWrite st m (refs.map .object)) (L y) = (Vars.val s y).inner st (L y) ∧
      (Vars.val s y).frozen (RepL.arrayWrite st m (refs.map .object)) (L y) = (Vars.val s y).frozen st (L y) ∧
      (Vars.val s y).fieldLocs (RepL.arrayWrite st m (refs.map .object)) (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hne hoy
    refine SVal.deps_frame (h.holdsR hy hoy) (fun k hk => hst k fun e => ?_) hint
    subst e
    rcases List.mem_cons.1 hk with he | hk
    · exact hneL y hy hoy he.symm
    · rcases List.mem_append.1 hk with hk | hk
      · rcases List.mem_append.1 hk with hk | hk
        · exact hmN y hy hk
        · exact hmz y hy hk
      · exact hmI y hy hne hk
  have hxz : ∀ p ∈ (Vars.val s' x).frozen (RepL.arrayWrite st m (refs.map .object)) (L x), p ∈ (Vars.val s x).frozen st (L x) ∨ p ∈ refs := by
    intro p hp
    rw [hx', SVal.frozen_inst hoN, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    rcases zip_set_mem hq with ⟨m', hm', rfl⟩ | ⟨j, hj, hj', hji, rfl⟩
    · rw [hmi] at hm'; cases hm'
      exact .inr (hfrozenF hpq)
    · left
      rw [hfs, SVal.frozen_inst ho', List.mem_flatMap]
      refine ⟨_, zip_getElem_mem' hj hj', ?_⟩
      cases hoj : (fs[j]'hj).2.isObj
      · rw [SVal.fieldFrozen_of_not_obj hoj] at hpq ⊢; exact hpq
      · have hmem' : ((fs[j]'hj), (ls[j]'hj')) ∈ fs.zip ls := zip_getElem_mem' hj hj'
        obtain ⟨h1, h2⟩ := hfj j hj hj' hji hoj
        have heq : (fs[j]'hj).2.fieldFrozen (RepL.arrayWrite st m (refs.map .object)) (ls[j]'hj') =
            (fs[j]'hj).2.fieldFrozen st (ls[j]'hj') :=
          (SVal.FieldHolds.setObj (o := denseArray st.intrinsics.arrayPrototype (refs.map .object)) (hf _ hmem' hoj).1 h1 h2).2
        dsimp only at hpq ⊢
        rw [heq] at hpq; exact hpq
  have hsafe' : ∀ p, FrozenSafe Δ L scs s st p → FrozenSafe Δ L scs s' (RepL.arrayWrite st m (refs.map .object)) p := by
    rintro p ⟨hp, hdis⟩
    refine ⟨hp, fun y hy hoy hwy => ?_⟩
    by_cases hye : y = x
    · subst hye
      obtain ⟨h1, -, h3⟩ := hdis y hy hobx (.inl hwr)
      exact ⟨h1, by rw [hx']; simp [SVal.inner], by rw [hin y hy]; exact h3⟩
    · rw [hother y hye] at hoy hwy ⊢
      rw [(hdep y hy hye hoy).1, (hdep y hy hye hoy).2.2]
      exact hdis y hy hoy hwy
  refine ⟨h.realmWorld, hw, hxr, h.keeps.setObj (hmw hwr) hlt (fun _ => by
      unfold DenseArray at hfm; simp [protoOf, hfm, denseArray]), h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend fun _ _ => rfl, h.nodup, ?_, ?_, ?_, h.pins, ?_,
    h.nest.transport (fun y hy hoy => ?_) rfl rfl rfl fun _ hp => hp, ?_, ?_, ?_, ?_, by rw [hrand]; exact h.host.congr rfl⟩
  rotate_left 4
  · rw [hkind] at hoy
    refine ⟨hy, hoy, rfl, ?_⟩
    by_cases hye : y = x
    · subst hye; rw [hx', hfs]; rfl
    · rw [hother y hye]; exact (hdep y (.inl hy) hye hoy).1
  rotate_left 3
  · intro y hy p hp
    refine hsafe' p ?_
    by_cases hye : y = x
    · subst hye
      rcases hp with ⟨h1, -, h3⟩ | hp
      · exact h.frozen y hy p (.inl ⟨h1, hobx, h3⟩)
      · rcases hxz p hp with hp | hp
        · exact h.frozen y hy p (.inr hp)
        · exact hsafe p hp
    · refine h.frozen y hy p ?_
      unfold FrozenAt at hp ⊢
      rw [hother y hye] at hp
      by_cases hoy : (Vars.val s y).isObj = true
      · rwa [(hdep y hy hye hoy).2.1] at hp
      · have hoy' : (Vars.val s y).isObj = false := by simpa using hoy
        simp only [SVal.frozen_of_not_obj hoy'] at hp ⊢; exact hp
  · intro y hy
    by_cases hye : y = x
    · subst hye; exact hok'
    · rw [hother y hye]; exact h.oks y hy
  · intro y hy hoy
    by_cases hye : y = x
    · subst hye
      obtain ⟨-, h2, h3, h4⟩ := h.objs y hy hobx
      rw [hx']; exact ⟨hnew, h2, h3, h4⟩
    · rw [hother y hye] at hoy ⊢
      obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
      exact ⟨hframe y (.inl hy) hoy hye hdy, h3, h4, h5⟩
  · intro y z hy hz hoy hoz hne
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hne
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by rw [hst _ (fun e => hmT p hp e.symm)]; exact h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩
  · intro r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    by_cases hrx : r = x
    · subst hrx
      refine ⟨h1, ⟨_, hx'⟩, hok', by rw [hx']; exact hnew, h5, h6,
        fun z hz hoz => by rw [hkind] at hoz; exact h7 z hz hoz, h8⟩
    · rw [hother r hrx]
      exact ⟨h1, h2, h3, hframe r (.inr hr) (isObj_of_inst h2) hrx h4, h5, h6,
        fun z hz hoz => by rw [hkind] at hoz; exact h7 z hz hoz, h8⟩
  · intro y hy k hk
    rw [hin y hy] at hk
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hy k hk
    refine ⟨h1, h2, fun z hz hoz => by rw [hkind] at hoz; exact h3 z hz hoz,
      fun z hz hzy => by rw [hin z hz]; exact h4 z hz hzy, h5, fun z hz => ?_⟩
    by_cases hzx : z = x
    · subst hzx; rw [hx']; simp [SVal.inner]
    · rw [hother z hzx]
      by_cases hoz : (Vars.val s z).isObj = true
      · rw [(hdep z hz hzx hoz).1]; exact h6 z hz
      · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
  · intro p hp hy fs' hfs'
    have hold : ∃ fs'', Vars.val s p.1 = .inst fs'' := by
      by_cases hpx : p.1 = x
      · exact ⟨fs, by rw [hpx, hfs]⟩
      · exact ⟨fs', by rw [← hother _ hpx]; exact hfs'⟩
    obtain ⟨fs'', hfs''⟩ := hold
    have hne := hneL p.1 hy (by rw [hfs'']; rfl)
    have := h.protos p hp hy fs'' hfs''
    simp only [protoOf] at this ⊢
    rw [hst _ hne]; exact this

/-! ## Writes of arrays of pairs -/

section writes

variable {ρ : Type}

/-- The pairs of an array of pairs at `m`: the locations its dense array refers to, each holding its
pair. -/
theorem Nested.pairRefs {α β : Type} [Prim α] [Prim β] {st : State} {m : Loc} {a : Array (α × β)}
    (h : Nested.ArrAt st m a) :
    ∃ refs : List Loc, DenseArray st m (refs.map .object) ∧ refs.length = a.size ∧
      (∀ k (hk : k < refs.length) (hk' : k < a.size), DenseArray st refs[k] [Enc.enc a[k].1, Enc.enc a[k].2]) ∧
      Nested.frozenAt st m a = refs := by
  obtain ⟨vals, hd, hlen, hall⟩ := h
  have key : ∀ (vs : List Value) (xs : List (α × β)), vs.length = xs.length →
      (∀ p ∈ vs.zip xs, Nested.At st p.1 p.2) →
      ∃ refs : List Loc, vs = refs.map .object ∧
        (vs.zip xs).flatMap (fun p => Nested.frozen st p.1 p.2) = refs ∧
        ∀ k (h : k < refs.length) (h' : k < xs.length), DenseArray st refs[k] [Enc.enc xs[k].1, Enc.enc xs[k].2] := by
    intro vs xs
    induction vs generalizing xs with
    | nil => intro hl _; cases xs <;> simp at hl ⊢
    | cons v vs ih =>
      intro hl hall'
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        obtain ⟨l, rfl, hdl⟩ := hall' (v, x) (by simp)
        obtain ⟨refs, rfl, hfl, hrk⟩ := ih xs (by simpa using hl) (fun p hp => hall' p (List.mem_cons_of_mem _ hp))
        refine ⟨l :: refs, rfl, ?_, fun k hk hk' => ?_⟩
        · simp only [List.zip_cons_cons, List.flatMap_cons, hfl]; rfl
        · cases k with
          | zero => exact hdl
          | succ k => exact hrk k (by simpa using hk) (by simpa using hk')
  obtain ⟨refs, rfl, hfl, hk⟩ := key vals a.toList (by simpa using hlen) hall
  refine ⟨refs, hd, by simpa using hlen, fun k h1 h2 => ?_, ?_⟩
  · have := hk k h1 (by simpa using h2)
    rw [Array.getElem_toList] at this; exact this
  simp only [Nested.frozenAt, DenseArray.elemsAt hd]; exact hfl

/-- An array of pairs the body may write, with the contents `get` and `set`: its array at `m` holds
references to shareable pairs, and writing it with the references to other shareable pairs gives
the representation of `set s a`. -/
def PairsW {α β : Type} [Prim α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (ae : Expr)
    (get : σ → Array (α × β)) (set : σ → Array (α × β) → σ) : Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st → ∃ (m : Loc) (refs : List Loc), evalP st E ae = some (.object m) ∧
    DenseArray st m (refs.map .object) ∧ refs.length = (get s).size ∧ Δ.realm.objs.size ≤ m ∧
    (∀ k (hk : k < refs.length) (hk' : k < (get s).size),
      DenseArray st refs[k] [Enc.enc (get s)[k].1, Enc.enc (get s)[k].2]) ∧
    (∀ p ∈ refs, FrozenSafe Δ L scs s st p) ∧
    (∀ st', (∀ e, st'.env? e = st.env? e) → st'.intrinsics = st.intrinsics →
      (∀ l', l' < st.objs.size → l' ≠ m → st'.obj? l' = st.obj? l') → evalP st' E ae = some (.object m)) ∧
    ∀ (a : Array (α × β)) (refs' : List Loc), refs'.length = a.size → refs'.length ≤ 2^32 - 1 →
      (∀ k (hk : k < refs'.length) (hk' : k < a.size), DenseArray st refs'[k] [Enc.enc a[k].1, Enc.enc a[k].2]) →
      (∀ p ∈ refs', FrozenSafe Δ L scs s st p) →
      RepL Δ L (E :: es) scs (set s a) (RepL.arrayWrite st m (refs'.map .object))

/-- An array of pairs in a field of the receiver, which the body may write. -/
theorem PairsW.this {α β : Type} [Prim α] [Prim β] {r : ν} (hrecv : RecvAt Δ r) (hwr : r ∈ Δ.writable)
    (F : σ → List (PropertyKey × SVal)) (hF : ∀ s, Vars.val s r = .inst (F s)) (i : Nat) (key : String)
    (get : σ → Array (α × β)) (hi : ∀ s, (F s)[i]? = some (.string (ofString key), .nest (Nest.of (get s))))
    (set : σ → Array (α × β) → σ)
    (hset : ∀ s a, F (set s a) = (F s).set i (.string (ofString key), .nest (Nest.of a)))
    (hother : ∀ s a y, y ≠ r → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) :
    PairsW Δ scs (.member .this key) get set := fun L E es s st hr => by
  have hlt : i < (F s).length := by
    have := hi s; rw [List.getElem?_eq_some_iff] at this; exact this.1
  have hfi : (F s)[i]'hlt = (.string (ofString key), .nest (Nest.of (get s))) := by
    have := hi s; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
  have hd := hr.holdsR (.inr hrecv.1) (by rw [hF s]; rfl)
  rw [hF s] at hd
  obtain ⟨m, o, ho, hp, -, -, hob⟩ := hd.field hlt
  rw [hfi] at hp hob
  obtain ⟨hfh, -, hmf⟩ := hob rfl
  obtain ⟨refs, hdm, hlen, hpairs, hfz⟩ := Nested.pairRefs hfh.1
  obtain ⟨hmr, -, hmL, -, -⟩ := hr.inner r (.inr hrecv.1) m (by rw [hF s]; exact hmf)
  have he := hr.evalP_recv hrecv
  simp only [evalP] at he
  have hpm : o.ownProperty? (.string (ofString key)) = some (.data (.object m)) := by simpa [SVal.enc] using hp
  have hget : getMemberP st (.object (L r)) (.string (ofString key)) = some (.object m) := by
    simp only [getMemberP, propertyKeyP, Option.bind_some]
    exact getPropP_own ho hpm
  have hevm : evalP st E (.member .this key) = some (.object m) := by simp only [evalP]; rw [he]; exact hget
  obtain ⟨m', hev', -, hz'⟩ := (PairsR.this (Δ := Δ) (scs := scs) hrecv F hF i key get hi) L E es s st hr
  have hmm : m' = m := by
    rw [hevm] at hev'; exact (Value.object.inj (Option.some.inj hev')).symm
  subst hmm
  refine ⟨m', refs, hevm, hdm, hlen, hmr, hpairs,
    fun p hp' => hz' p (by rw [hfz]; exact hp'), fun st' he' _ hobj => ?_, fun a refs' hl' hs' hp' hsf' => ?_⟩
  · have hrl : L r < st.objs.size := lt_of_obj? ho
    have ho' : st'.obj? (L r) = some o := (hobj _ hrl (hmL r (.inr hrecv.1) (by rw [hF s]; rfl))).trans ho
    simp only [evalP, thisValueP_envs (fun e _ => he' e) he, Option.bind_some, getMemberP, propertyKeyP]
    exact getPropP_own ho' hpm
  · exact hr.writeFieldPairs (.inr hrecv.1) hwr (hF s) hlt (by rw [hfi]) ⟨o, ho, by rw [hfi]; exact hpm⟩
      hl' hs' hp' hsf' (by rw [hF, hset, hfi]) (hother s a) (hrand s a)

theorem PairsW.toR {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    {set : σ → Array (α × β) → σ} (h : PairsW Δ scs ae get set) : PairsR Δ scs ae get := by
  intro L E es s st hr
  obtain ⟨m, refs, hev, hdm, hlen, -, hpairs, hz, -⟩ := h L E es s st hr
  refine ⟨m, hev, ⟨refs.map .object, hdm, by simpa using hlen, fun p hp => ?_⟩, fun p hp => hz p ?_⟩
  · obtain ⟨k, h1, h2, rfl⟩ := mem_zip_iff_getElem.1 hp
    simp only [List.length_map] at h1
    simp only [List.getElem_map, Array.getElem_toList]
    exact ⟨refs[k], rfl, hpairs k h1 (by simpa using h2)⟩
  · simp only [Nested.frozenAt, DenseArray.elemsAt hdm, List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    obtain ⟨k, h1, h2, rfl⟩ := mem_zip_iff_getElem.1 hq
    simp only [List.getElem_map, Nested.frozen, List.mem_singleton] at hpq
    subst hpq
    exact List.getElem_mem (by simpa using h1)

/-- `a.push(e)` of a shareable pair onto an array of pairs. -/
theorem eff_pushP {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    {set : σ → Array (α × β) → σ} (ha : PairsW Δ scs ae get set) {e : Expr} {fe : σ → Option (α × β)}
    (he : SimPair Δ scs e fe) :
    SimEff (ρ := ρ) Δ scs (.call (.member ae "push") [.expr e])
      (SM.step fun s => (fe s).bind fun v => (pushA (get s) v).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨v, hv, a', ha', rfl⟩ := hs'
  unfold pushA at ha'
  split at ha' <;> cases ha'
  rename_i hsize
  obtain ⟨p, ev, hdp, hsp⟩ := he L E es s st v hr hv
  obtain ⟨m, refs, hl, hd, hlen, -, hpairs, hz, -, hw⟩ := ha L E es s st hr
  have hr' := hw ((get s).push v) (refs ++ [p]) (by simp [hlen]) (by simp; omega)
    (fun k hk hk' => by
      by_cases hkl : k < refs.length
      · rw [List.getElem_append_left hkl, Array.getElem_push_lt (show k < (get s).size by omega)]
        exact hpairs k hkl (by omega)
      · have hk0 : k = refs.length := by simp at hk; omega
        subst hk0
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [show ((get s).push v)[refs.length]'hk' = v from by
          rw [Array.getElem_push]; simp [hlen]]
        exact hdp)
    (fun q hq => by
      rcases List.mem_append.1 hq with hq | hq
      · exact hz q hq
      · simp at hq; subst hq; exact hsp)
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString "push"))
    (name := "Array.prototype.push") hr.world (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, _, _, hpush, _⟩ := hr.world.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hpush)
  refine evalExpr_call_memberP hl hf (argsK_pure ev (argsK_nil hr.world ?_)).evalArgs
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk findBuiltin_push ?_⟩
  refine Total.of_forall (fun _ => run_push hr.world hd (by simpa [hlen] using hsize)) ⟨set s ((get s).push v), ?_, L, ?_⟩
  · simp [SM.step, hv, pushA, hsize]
  · simpa [RepL.arrayWrite] using hr'

/-- `a[k] = e` of a shareable pair inside an array of pairs. -/
theorem eff_indexAssignP {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    {set : σ → Array (α × β) → σ} (ha : PairsW Δ scs ae get set) {key e : Expr} {fk : σ → Option Int}
    {fv : σ → Option (α × β)} (hk : SimPure Δ scs key fk) (he : SimPair Δ scs e fv) :
    SimEff (ρ := ρ) Δ scs (.assign none (.index ae key) e)
      (SM.step fun s => (fk s).bind fun k => (fv s).bind fun v => (upd (get s) k v).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨k, hkv, v, hv, a', ha', rfl⟩ := hs'
  obtain ⟨ek, ok⟩ := hk L E es s st k hr hkv
  obtain ⟨p, ev, hdp, hsp⟩ := he L E es s st v hr hv
  simp only [upd] at ha'; split at ha' <;> cases ha'
  rename_i hb
  obtain ⟨m, refs, hl, hd, hlen, -, hpairs, hz, -, hw⟩ := ha L E es s st hr
  have hsize := hd.length_le hr.world
  simp only [List.length_map] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  have hkr : k.toNat < refs.length := by rw [hlen]; exact hb.2
  have hr' := hw ((get s).set! k.toNat v) (refs.set k.toNat p) (by simp [hlen]) (by simpa using hsize)
    (fun j hj hj' => by
      simp only [Array.set!_eq_setIfInBounds] at hj' ⊢
      by_cases hjk : j = k.toNat
      · subst hjk
        rw [List.getElem_set_self, Array.getElem_setIfInBounds_self]; exact hdp
      · rw [List.getElem_set_ne (Ne.symm hjk), Array.getElem_setIfInBounds_ne (by simpa using hj') (Ne.symm hjk)]
        exact hpairs j (by simpa using hj) (by simpa using hj'))
    (fun q hq => by
      rcases List.mem_or_eq_of_mem_set hq with hq | rfl
      · exact hz q hq
      · exact hsp)
  refine total_assign_index (l := m) (pk := .ofNat k.toNat) hl ek ev
    (by simp [Enc.enc, propertyKeyP, hkey, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]; rfl)
    (fun call => run_putV_index hd (by simpa using hsize) (by simpa using hkr))
    ⟨set s ((get s).set! k.toNat v), by simp [SM.step, upd, hb, hkv, hv], L, ?_⟩
  simpa [RepL.arrayWrite, List.map_set] using hr'

/-- `a[k] = e` of a shareable pair inside an array of pairs, with `e` writing nothing. -/
theorem eff_indexAssignPE {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    {set : σ → Array (α × β) → σ} (ha : PairsW Δ scs ae get set) {key e : Expr} {fk : σ → Option Int}
    {fv : σ → Option (α × β)} (hk : SimPure Δ scs key fk) (he : SimPairR Δ scs e fv) :
    SimEff (ρ := ρ) Δ scs (.assign none (.index ae key) e)
      (SM.step fun s => (fk s).bind fun k => (fv s).bind fun v => (upd (get s) k v).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨k, hkv, v, hv, a', ha', rfl⟩ := hs'
  obtain ⟨ek, -⟩ := hk L E es s st k hr hkv
  simp only [upd] at ha'; split at ha' <;> cases ha'
  rename_i hb
  obtain ⟨m, refs₀, hl, hd₀, hlen₀, -⟩ := ha L E es s st hr
  have hsize₀ := hd₀.length_le hr.world
  simp only [List.length_map] at hsize₀
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  refine total_assign_indexE (l := m) (pk := .ofNat k.toNat) hl ek
    (by simp [Enc.enc, propertyKeyP, hkey, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]; rfl) ?_
  refine Total.mono (he L E es s st v hr hv) (fun w st₂ ⟨p, hw, hdp, hsp, hr₂, hx₂⟩ => ?_) (fun _ _ h => h.elim)
  subst hw
  obtain ⟨m', refs, hl', hd, hlen, -, hpairs, hz, -, hwr⟩ := ha L E es s st₂ hr₂
  rw [evalP_extends hx₂ ae hl] at hl'
  cases hl'
  have hsize := hd.length_le hr₂.world
  simp only [List.length_map] at hsize
  have hkr : k.toNat < refs.length := by rw [hlen]; exact hb.2
  have hr' := hwr ((get s).set! k.toNat v) (refs.set k.toNat p) (by simp [hlen]) (by simpa using hsize)
    (fun j hj hj' => by
      simp only [Array.set!_eq_setIfInBounds] at hj' ⊢
      by_cases hjk : j = k.toNat
      · subst hjk
        rw [List.getElem_set_self, Array.getElem_setIfInBounds_self]; exact hdp
      · rw [List.getElem_set_ne (Ne.symm hjk), Array.getElem_setIfInBounds_ne (by simpa using hj') (Ne.symm hjk)]
        exact hpairs j (by simpa using hj) (by simpa using hj'))
    (fun q hq => by
      rcases List.mem_or_eq_of_mem_set hq with hq | rfl
      · exact hz q hq
      · exact hsp)
  exact ⟨_, fun call => run_putV_index hd (by simpa using hsize) (by simpa using hkr),
    set s ((get s).set! k.toNat v), by simp [SM.step, upd, hb, hkv, hv], L,
    by simpa [RepL.arrayWrite, List.map_set] using hr'⟩

/-- `a.pop()` as a statement on an array of pairs. -/
theorem eff_popP {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    {set : σ → Array (α × β) → σ} (ha : PairsW Δ scs ae get set) :
    SimEff (ρ := ρ) Δ scs (.call (.member ae "pop") []) (SM.step fun s => (popA (get s)).map fun p => set s p.2) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨m, refs, hl, hd, hlen, -, hpairs, hz, -, hw⟩ := ha L E es s st hr
  have hr' := hw (get s).pop refs.dropLast (by simp [hlen])
    (by have := hd.length_le hr.world; simp at this ⊢; omega)
    (fun k hk hk' => by
      have hk2 : k < refs.length := by simp at hk; omega
      have := hpairs k hk2 (by omega)
      simpa [List.getElem_dropLast, Array.getElem_pop] using this)
    (fun q hq => hz q (List.dropLast_subset _ hq))
  refine evalExpr_call_pop hr.world hl hd ⟨(get s).pop |> set s, by simp [SM.step, popA], L, ?_⟩
  simpa [RepL.arrayWrite, List.map_dropLast] using hr'

/-- A destructuring swap of two elements of an array of pairs, with keys that read only the
environment records and shareable pairs. -/
theorem eff_swapP {α β : Type} [Prim α] [Prim β] {ae : Expr} {get : σ → Array (α × β)}
    {set : σ → Array (α × β) → σ} (ha : PairsW Δ scs ae get set)
    {k1E k2E v1E v2E : Expr} {fk1 fk2 : σ → Option Int} {fv1 fv2 : σ → Option (α × β)}
    (hk1 : SimPure Δ scs k1E fk1) (hk2 : SimPure Δ scs k2E fk2) (hv1 : SimPair Δ scs v1E fv1)
    (hv2 : SimPair Δ scs v2E fv2) (henv1 : envOnly k1E = true) (henv2 : envOnly k2E = true) :
    SimEff (ρ := ρ) Δ scs (.assign none (.array [.expr (.index ae k1E), .expr (.index ae k2E)])
        (.array [.expr v1E, .expr v2E]))
      (SM.step fun s => (fv1 s).bind fun x1 => (fv2 s).bind fun x2 => (fk1 s).bind fun k1 =>
        (fk2 s).bind fun k2 => (upd (get s) k1 x1).bind fun a1 => (upd a1 k2 x2).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨x1, hx1, x2, hx2, k1, hk1v, k2, hk2v, a1, ha1, a2, ha2, rfl⟩ := hs'
  simp only [upd] at ha1 ha2
  split at ha1 <;> cases ha1
  rename_i hb1
  split at ha2 <;> cases ha2
  rename_i hb2
  obtain ⟨ek1, -⟩ := hk1 L E es s st k1 hr hk1v
  obtain ⟨ek2, -⟩ := hk2 L E es s st k2 hr hk2v
  obtain ⟨p1, ev1, hd1, hs1⟩ := hv1 L E es s st x1 hr hx1
  obtain ⟨p2, ev2, hd2, hs2⟩ := hv2 L E es s st x2 hr hx2
  obtain ⟨m, refs, hl, hd, hlen, hrealm, hpairs, hz, hstable, hw⟩ := ha L E es s st hr
  have hsize := hd.length_le hr.world
  simp only [List.length_map] at hsize
  have hb2' : k2.toNat < (get s).size := by simpa using hb2.2
  have hb2i : k2 < ((get s).size : Int) := by omega
  have hkey : ∀ k : Int, 0 ≤ k → Number.ofInt k = Number.ofNat k.toNat := fun k hk => by
    rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hk]
  refine total_swapA (realm := Δ.realm) (i1 := k1.toNat) (i2 := k2.toNat) hr.world hr.realmWorld hr.realm.kept hrealm hd
    hstable ev1 ev2 (lt_of_obj? hd1) (lt_of_obj? hd2) henv1 henv2 (by rw [ek1]; simp [Enc.enc, hkey k1 hb1.1])
    (by rw [ek2]; simp [Enc.enc, hkey k2 hb2.1]) (by simp [hlen]; simpa using hb1.2) (by simp [hlen]; exact hb2')
    (fun _ _ h => h)
    (fun v st' hw' henv' hes hos hobj hint hglob hd' hh' => ⟨set s (((get s).set! k1.toNat x1).set! k2.toNat x2),
      by simp [SM.step, hx1, hx2, hk1v, hk2v, upd, hb1, hb2i, hb2.1], L, ?_⟩)
  have hr' := hw (((get s).set! k1.toNat x1).set! k2.toNat x2) ((refs.set k1.toNat p1).set k2.toNat p2)
    (by simp [hlen]) (by simpa using hsize)
    (fun j hj hj' => by
      simp only [Array.set!_eq_setIfInBounds] at hj' ⊢
      by_cases hj2 : j = k2.toNat
      · subst hj2
        rw [List.getElem_set_self, Array.getElem_setIfInBounds_self]; exact hd2
      · rw [List.getElem_set_ne (Ne.symm hj2), Array.getElem_setIfInBounds_ne (by simpa using hj') (Ne.symm hj2)]
        by_cases hj1 : j = k1.toNat
        · subst hj1
          rw [List.getElem_set_self, Array.getElem_setIfInBounds_self]; exact hd1
        · rw [List.getElem_set_ne (Ne.symm hj1), Array.getElem_setIfInBounds_ne (by simpa using hj') (Ne.symm hj1)]
          exact hpairs j (by simpa using hj) (by simpa using hj'))
    (fun q hq => by
      rcases List.mem_or_eq_of_mem_set hq with hq | rfl
      · rcases List.mem_or_eq_of_mem_set hq with hq | rfl
        · exact hz q hq
        · exact hs1
      · exact hs2)
  have hmap : ((refs.set k1.toNat p1).set k2.toNat p2).map Value.object =
      ((refs.map Value.object).set k1.toNat (.object p1)).set k2.toNat (.object p2) := by
    simp [List.map_set]
  rw [hmap] at hr'
  refine hr'.extend hw' ⟨by simp [RepL.arrayWrite]; exact hos, hes, fun l hl' => ?_, fun e he => ?_, hint, hglob⟩ hh'
  · simp only [RepL.arrayWrite, Array.size_set!] at hl'
    by_cases hlm : l = m
    · subst hlm
      rw [show st'.obj? l = _ from hd']; simp [RepL.arrayWrite, State.obj?, hint, hd.lt]
    · rw [hobj l hl' hlm]; simp [RepL.arrayWrite, Ne.symm hlm]
  · rw [henv' e]; rfl

end writes

/-! ## Variables holding shared pairs -/

section shared

variable {ρ : Type} [Ret ρ] [DecidableEq ν]

/-- `const x = e;` for a pair variable `x` of the innermost scope that shares the pair `e` evaluates
to: the variable holds that pair's object, which it does not write. -/
theorem sim_declPairShared {α β : Type} [Prim α] [Prim β] {kind : DeclKind} (hk : kind ≠ .var) {sc : Scope ν}
    {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false) {e : Expr} {f : σ → Option (α × β)}
    (he : SimPair Δ (sc :: scs) e f) (hfv : sl.var ∈ Δ.frozenVars) (hnw : sl.var ∉ Δ.writable)
    (hpin : sl.var ∉ Δ.pins.map Prod.fst)
    (upd : σ → α × β → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Shape.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs) (.decl kind [(.ident (VarNames.name sl.var), some e)])
      (SM.step fun s => (f s).map (upd s)) (sc.initSlot sl.var :: scs) A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨a, ha, rfl⟩ := hs'
  obtain ⟨l, ev, hd, hsafe⟩ := he L E es s st a hr ha
  obtain ⟨⟨hrl, hprov⟩, hdis⟩ := hsafe
  have hobj' : (Vars.val (upd s a) sl.var).isObj = true := by rw [hval]; exact Shape.obj a
  have hL' : ∀ y, y ≠ sl.var → updL L sl.var l y = L y := fun y hy => by simp [updL, hy]
  have hLx : updL L sl.var l sl.var = l := by simp [updL]
  have hfl : ∀ y, LiveR Δ (sc :: scs) y → ∀ m ∈ (Vars.val s y).fieldLocs st (L y), m ≠ l := by
    intro y hy m hm e
    subst e
    cases hv : Vars.val s y with
    | inst fs => exact (hdis y hy (by rw [hv]; rfl) (.inr ⟨fs, hv⟩)).2.2 (by rw [hv] at hm ⊢; exact hm)
    | _ => rw [hv] at hm; simp [SVal.fieldLocs] at hm
  obtain ⟨r, hrE, hlk, hr'⟩ := hr.declareAt (L' := updL L sl.var l) hsl hun (hother s a) (hrand s a) hL'
    (by rw [hLx, SVal.enc_obj hobj']; exact lt_of_obj? hd)
    (by rw [hval]; exact SVal.ok_of_obj (Shape.obj a) (Shape.noInst a)) (fun fs h => by rw [hval] at h; exact absurd h (Shape.noInst a fs))
    (fun _ => by
      rw [hLx, hval]
      refine ⟨by simpa [Pair.shape, Shape.toS, SVal.Holds] using hd, hrl, fun hw => absurd hw hnw,
        fun hn => absurd hfv hn, fun y hy hoy hwy => ?_, fun hw => absurd hw hnw,
        fun r' hr' e => ?_, fun y hy hm => hfl y hy l hm rfl⟩
      · exact (hdis y (.inl hy) hoy (.inl (hwy.resolve_left hnw))).1
      · obtain ⟨fs, hfs⟩ := (hr.recv r' hr').2.1
        exact (hdis r' (.inr hr') (by rw [hfs]; rfl) (.inr ⟨fs, hfs⟩)).1 e)
    (fun _ => by
      rw [NestNew, hLx, hval, Shape.flat]
      refine ⟨fun y hy hoy hwy hm => ?_, fun m hm => (by cases hm), fun hw => absurd hw hnw,
        fun _ _ _ _ hm => (by cases hm)⟩
      exact (hdis y (.inl hy) hoy (.inl (hwy.resolve_left hnw))).2.1 hm)
    (fun _ => by
      rw [hLx, hval]
      have hnw' : ¬(sl.var ∈ Δ.writable ∨ ∃ fs, Shape.toS a = SVal.inst fs) :=
        fun h => h.elim hnw fun ⟨fs, e⟩ => Shape.noInst a fs e
      refine ⟨fun m hm => ?_, fun hw => absurd hw hnw'⟩
      rcases hm with ⟨-, rfl⟩ | hm
      · exact ⟨⟨hrl, hprov⟩, fun y hy hoy hwy => hdis y hy hoy hwy, fun hw => absurd hw hnw'⟩
      · rw [Shape.noFrozen] at hm; cases hm)
    (.inl hpin)
  rw [SVal.enc_obj hobj', hLx] at hr'
  have hm : (SM.step (ρ := ρ) fun s => (f s).map (upd s)) s = .ok () (upd s a) := by simp [SM.step, ha]
  rw [hm]
  refine evalStmt_labeled (evalLabeled_decl (evalDecls_cons hk ?_))
  exact Total.of_converges (evalNamed_P ev hf hc) (bindPattern_ident hrE hlk (evalDecls_nil ⟨_, hr'⟩))

end shared

/-- A pair, as a function returns it: an array of its two encodings, which the caller reads. -/
instance {α β : Type} [Prim α] [Prim β] : Ret (α × β) :=
  ⟨fun _ _ r v st => ∃ l, v = .object l ∧ DenseArray st l [Enc.enc r.1, Enc.enc r.2],
   fun _ _ _ _ _ _ _ h => h, fun _ => False⟩

/-- `return x` for a pair variable `x`. -/
theorem sim_return_pairVar {α β : Type} [Prim α] [Prim β] {sl : Slot ν} (hsl : sl ∈ scs.flatten)
    (hinit : sl.init = true) (get : σ → α × β) (hget : ∀ s, Vars.val s sl.var = Shape.toS (get s)) :
    Sim Δ scs (.return (some (.ident (VarNames.name sl.var)))) (SM.ret (ρ := α × β) fun s => some (get s)) scs
      (· = scs) := by
  intro E es s σ' ⟨L, hr⟩ _
  have hl := hr.read_obj hsl hinit (hget s) (Shape.obj _)
  have hd := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) (Shape.obj _)
  exact evalStmt_labeled (evalLabeled_return (Total.of_converges
    (evalP_converges (.ident _) (v := .object (L sl.var)) (by simpa [evalP] using hl))
    ⟨L, scs, rfl, hr, L sl.var, rfl, by simpa [Pair.shape, Shape.toS, SVal.Holds] using hd⟩))

/-- The pairs a call of a method of the receiver `x` may leave in it: those it had and the shareable
pairs `ls` passed to it. -/
theorem RepL.sharedOk {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : LiveR Δ scs x) {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs) {ls : List Loc}
    (hls : ∀ l ∈ ls, FrozenSafe Δ L scs s st l) :
    ∀ m ∈ L x :: (ls ++ (SVal.inst fs).frozen st (L x)), m ≠ L x →
      (Δ.realm.objs.size ≤ m ∧ (Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.pins.map Prod.snd ∨ m ∈ Δ.shared)) ∧
      ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s y).isObj = true → (y ∈ Δ.writable ∨ ∃ fs, Vars.val s y = .inst fs) →
        L y ≠ m ∧ m ∉ (Vars.val s y).inner st (L y) ∧ m ∉ (Vars.val s y).fieldLocs st (L y) := by
  intro m hm hne
  have hsafe : FrozenSafe Δ L scs s st m := by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact absurd rfl hne
    rcases List.mem_append.1 hm with hm | hm
    · exact hls m hm
    · exact h.frozen x hx m (.inr (by rw [hfs]; exact hm))
  exact ⟨hsafe.1, fun y hy _ hoy hwy => hsafe.2 y hy hoy hwy⟩

end JS.Shallow
