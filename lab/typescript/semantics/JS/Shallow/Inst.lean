import JS.Shallow.ForOf
import JS.Shallow.Shift

/-!
# Instances

The receiver of a method is the instance its `this` binding holds (`Fn.recv`), represented by
`SVal.inst`: an ordinary object whose own data properties are the fields, with the object fields
at locations of their own. `this` evaluates to the receiver's object (`RepL.evalP_this`), and a
field of an instance variable to its value (`RepL.evalP_field`).

Arrays a body reads and writes are given by an expression and the array's contents in the shallow
state (`ArrW`): an array variable (`ArrW.var`) or an array field of the receiver (`ArrW.this`).
The array lemmas (`pure_indexA`, `pure_lengthA`, `eff_pushA`, `eff_indexAssignA`, `eff_swapA`,
`simE_popA`, `simE_shiftA`) hold for both.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section fields

/-- The fields of an instance with the field at index `i` replaced. -/
theorem objLocs_set {fs : List (PropertyKey × SVal)} {ls : List Loc} {i : Nat} {p : PropertyKey × SVal}
    (hi : i < fs.length) (hlen : ls.length = fs.length) (hp : p.2.isObj = (fs[i]'hi).2.isObj) :
    objLocs (fs.set i p) ls = objLocs fs ls := by
  induction fs generalizing i ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hlen
    | cons m ls =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hp
        simp only [objLocs, List.set_cons_zero, List.zip_cons_cons, List.filter_cons, hp]
        split <;> simp
      | succ i =>
        have := ih (i := i) (ls := ls) (by simpa using hi) (by simpa using hlen) (by simpa using hp)
        simp only [objLocs] at this
        simp only [objLocs, List.set_cons_succ, List.zip_cons_cons, List.filter_cons]
        split <;> simp [this]

theorem instProps_lookup {fs : List (PropertyKey × SVal)} {ls : List Loc} (hlen : ls.length = fs.length)
    (hnd : (fs.map Prod.fst).Nodup) {i : Nat} (hi : i < fs.length) :
    (instProps fs ls).lookup (fs[i]'hi).1 = some (.data ((fs[i]'hi).2.enc (ls[i]'(hlen ▸ hi)))) := by
  induction fs generalizing i ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hlen
    | cons m ls =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases i with
      | zero => simp [instProps]
      | succ i =>
        have hne : (fs[i]'(by simpa using hi)).1 ≠ f.1 := fun e =>
          hnd.1 (e ▸ List.mem_map_of_mem (List.getElem_mem _))
        have := ih (ls := ls) (by simpa using hlen) hnd.2 (i := i) (by simpa using hi)
        simp only [instProps, List.zip_cons_cons, List.map_cons, List.lookup, List.getElem_cons_succ] at this ⊢
        rw [beq_false_of_ne hne]
        exact this

theorem zip_getElem_mem {fs : List (PropertyKey × SVal)} {ls : List Loc} (hlen : ls.length = fs.length)
    {i : Nat} (hi : i < fs.length) : ((fs[i]'hi), (ls[i]'(hlen ▸ hi))) ∈ fs.zip ls := by
  have : (fs.zip ls)[i]'(by simp [hlen, hi]) = ((fs[i]'hi), (ls[i]'(hlen ▸ hi))) := by simp
  rw [← this]; exact List.getElem_mem _

/-- A field of an instance: the property of its key holds the encoding of its value, and an object
field holds its contents at a location of its own, one of the instance's object fields. -/
theorem SVal.Holds.field {st : State} {l : Loc} {fs : List (PropertyKey × SVal)} (h : (SVal.inst fs).Holds st l)
    {i : Nat} (hi : i < fs.length) :
    ∃ m o, st.obj? l = some o ∧ o.ownProperty? (fs[i]'hi).1 = some (.data ((fs[i]'hi).2.enc m)) ∧
      o.unmodelled = [] ∧ o.kind = .ordinary ∧
      ((fs[i]'hi).2.isObj = true → (fs[i]'hi).2.FieldHolds st m ∧ m ≠ l ∧ m ∈ (SVal.inst fs).fieldLocs st l) := by
  obtain ⟨P, ls, hlen, ho, hf, hnd, hkeys⟩ := h
  refine ⟨ls[i]'(hlen ▸ hi), _, ho, ?_, rfl, rfl, fun hob => ⟨(hf _ (zip_getElem_mem hlen hi) hob).1,
    (hf _ (zip_getElem_mem hlen hi) hob).2, ?_⟩⟩
  · simp only [Obj.ownProperty?, recordObject]
    exact instProps_lookup hlen hkeys hi
  · rw [SVal.fieldLocs_inst ho]; exact mem_objLocs (zip_getElem_mem hlen hi) hob

end fields

/-! ## The receiver -/

section recv

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν}

/-- The `this` binding of the code of a call is the call's. -/
theorem Chain.thisBindingP {L : ν → Loc} {s : σ} {st : State} {E : EnvLoc} {es : List EnvLoc}
    {scs : List (Scope ν)} (h : Chain Δ L s st (E :: es) scs) (ha : Δ.arrow = false) :
    thisBindingP st E = some (Δ.fenv, Δ.this) := by
  generalize hE : E :: es = Es at h
  induction h generalizing E es with
  | fn he => cases hE; exact thisBindingP_here he (by simp [Fn.record, ha])
  | blk he hlt _ ih => cases hE; rw [thisBindingP_outer he rfl rfl hlt]; exact ih rfl

/-- `this` evaluates to the value of the call's `this` binding. -/
theorem RepL.evalP_this {L : ν → Loc} {s : σ} {st : State} {E : EnvLoc} {es : List EnvLoc}
    {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st) (ha : Δ.arrow = false) {v : Value}
    (hv : Δ.this.value = some v) : evalP st E .this = some v := by
  simp [evalP, thisValueP, h.chain.thisBindingP ha, hv]

/-- The receiver's `this` binding: the instance at the location the receiver is pinned to, of a
record that binds `this`. -/
def RecvAt (Δ : Fn ν) (r : ν) : Prop :=
  Δ.recv = some r ∧ (∃ l, Δ.this.value = some (.object l) ∧ (r, l) ∈ Δ.pins) ∧ Δ.arrow = false

theorem RepL.evalP_recv {L : ν → Loc} {s : σ} {st : State} {E : EnvLoc} {es : List EnvLoc}
    {scs : List (Scope ν)} (h : RepL Δ L (E :: es) scs s st) {r : ν} (hr : RecvAt Δ r) :
    evalP st E .this = some (.object (L r)) := by
  obtain ⟨-, ⟨l, hl, hp⟩, ha⟩ := hr
  rw [h.pins _ hp]; exact h.evalP_this ha hl

/-- The receiver's object, an ordinary object, is no array inside a variable. -/
theorem RepL.recv_notin_inner {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : RepL Δ L Es scs s st) {r : ν} (hr : Δ.recv = some r) :
    ∀ y, LiveR Δ scs y → y ≠ r → L r ∉ (Vars.val s y).inner st (L y) := by
  intro y hy _ hm
  obtain ⟨-, ⟨fs, hfs⟩, -, hd, -⟩ := h.recv r hr
  rw [hfs] at hd
  obtain ⟨P, ls, -, ho, -⟩ := hd
  by_cases hoy : (Vars.val s y).isObj = true
  · exact SVal.not_mem_inner (h.holdsR hy hoy) ho (fun n e => by simp [recordObject] at e) hm
  · rw [SVal.inner_scalar (by simpa using hoy)] at hm; cases hm

/-- A field of an instance variable: its value. -/
theorem RepL.getMemberP_field {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc}
    {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x)
    {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs) {i : Nat} (hi : i < fs.length)
    {k : String} (hk : (fs[i]'hi).1 = .string (ofString k)) :
    ∃ m, getMemberP st (.object (L x)) (.string (ofString k)) = some ((fs[i]'hi).2.enc m) ∧
      ((fs[i]'hi).2.isObj = true → (fs[i]'hi).2.FieldHolds st m ∧ m ≠ L x ∧
        m ∈ (Vars.val s x).fieldLocs st (L x)) := by
  have hd := h.holdsR hx (by rw [hfs]; rfl)
  rw [hfs] at hd ⊢
  obtain ⟨m, o, ho, hp, hu, -, hob⟩ := hd.field hi
  refine ⟨m, ?_, hob⟩
  simp only [getMemberP, propertyKeyP, Option.bind_some]
  rw [← hk]
  exact getPropP_own ho hp

/-- The location of an object field of an instance, from the property of its key. -/
theorem SVal.Holds.fieldLoc {st : State} {l : Loc} {fs : List (PropertyKey × SVal)} (h : (SVal.inst fs).Holds st l)
    {i : Nat} (hi : i < fs.length) (hob : (fs[i]'hi).2.isObj = true) {m : Loc} {o : Obj} (ho : st.obj? l = some o)
    (hm : o.ownProperty? (fs[i]'hi).1 = some (.data (.object m))) :
    ∃ P ls, ls.length = fs.length ∧ st.obj? l = some (recordObject P (instProps fs ls)) ∧
      (∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.1.2.FieldHolds st p.2 ∧ p.2 ≠ l) ∧ (objLocs fs ls).Nodup ∧
      (fs.map Prod.fst).Nodup ∧ ls[i]? = some m := by
  obtain ⟨P, ls, hlen, ho', hf, hnd, hkeys⟩ := h
  refine ⟨P, ls, hlen, ho', hf, hnd, hkeys, ?_⟩
  rw [ho'] at ho; cases ho
  simp only [Obj.ownProperty?, recordObject] at hm
  rw [instProps_lookup hlen hkeys hi, SVal.enc_obj hob] at hm
  simp only [Option.some.injEq, Property.data.injEq, Value.object.injEq, and_true] at hm
  rw [List.getElem?_eq_getElem (hlen ▸ hi), hm]

theorem instProps_set {fs : List (PropertyKey × SVal)} {ls : List Loc} {i : Nat} {v : SVal} (hi : i < fs.length)
    (hlen : ls.length = fs.length) (hv : ∀ m, v.enc m = (fs[i]'hi).2.enc m) :
    instProps (fs.set i ((fs[i]'hi).1, v)) ls = instProps fs ls := by
  induction fs generalizing i ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hlen
    | cons m ls =>
      cases i with
      | zero => simp only [List.getElem_cons_zero] at hv; simp [instProps, hv]
      | succ i =>
        have := ih (i := i) (ls := ls) (by simpa using hi) (by simpa using hlen) (by simpa using hv)
        simp only [instProps] at this
        simp [instProps, this]

theorem zip_getElem_mem' {α β : Type} {xs : List α} {ys : List β} {j : Nat} (hj : j < xs.length)
    (hj' : j < ys.length) : (xs[j], ys[j]) ∈ xs.zip ys := by
  rw [List.mem_iff_getElem]
  exact ⟨j, by simp; omega, by simp⟩

theorem zip_set_mem {fs : List (PropertyKey × SVal)} {ls : List Loc} {i : Nat} {p : PropertyKey × SVal}
    {q : (PropertyKey × SVal) × Loc} (hq : q ∈ (fs.set i p).zip ls) :
    (∃ m, ls[i]? = some m ∧ q = (p, m)) ∨
      ∃ j, ∃ hj : j < fs.length, ∃ hj' : j < ls.length, j ≠ i ∧ q = (fs[j], ls[j]) := by
  induction fs generalizing i ls with
  | nil => simp at hq
  | cons f fs ih =>
    cases ls with
    | nil => simp at hq
    | cons m ls =>
      cases i with
      | zero =>
        simp only [List.set_cons_zero, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact .inl ⟨m, rfl, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
          simp only [List.getElem_zip] at hj ⊢
          refine .inr ⟨j + 1, by simp at hj ⊢; omega, by simp at hj ⊢; omega, by omega, by simp⟩
      | succ i =>
        simp only [List.set_cons_succ, List.zip_cons_cons, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact .inr ⟨0, by simp, by simp, by omega, by simp⟩
        · rcases ih hq with ⟨m', hm', rfl⟩ | ⟨j, hj, hj', hji, rfl⟩
          · exact .inl ⟨m', by simpa using hm', rfl⟩
          · exact .inr ⟨j + 1, by simpa using hj, by simpa using hj', by omega, by simp⟩

/-- The pairs of an instance after one of its fields is replaced by one without pairs, the other
fields keeping theirs: no new ones. -/
theorem frozen_inst_set {st st' : State} {l : Loc} {fs : List (PropertyKey × SVal)} {P P' : Loc}
    {ls : List Loc} {i : Nat} {p : PropertyKey × SVal}
    (ho : st.obj? l = some (recordObject P (instProps fs ls)))
    (ho' : st'.obj? l = some (recordObject P' (instProps (fs.set i p) ls)))
    (hp : ∀ m, ls[i]? = some m → p.2.fieldFrozen st' m = [])
    (hother : ∀ j (hj : j < fs.length) (hj' : j < ls.length), j ≠ i →
      (fs[j]'hj).2.fieldFrozen st' (ls[j]'hj') = (fs[j]'hj).2.fieldFrozen st (ls[j]'hj')) :
    ∀ m ∈ (SVal.inst (fs.set i p)).frozen st' l, m ∈ (SVal.inst fs).frozen st l := by
  intro m hm
  rw [SVal.frozen_inst ho', List.mem_flatMap] at hm
  rw [SVal.frozen_inst ho, List.mem_flatMap]
  obtain ⟨q, hq, hm⟩ := hm
  rcases zip_set_mem hq with ⟨m', hm', rfl⟩ | ⟨j, hj, hj', hji, rfl⟩
  · rw [hp m' hm'] at hm; cases hm
  · refine ⟨(fs[j], ls[j]), zip_getElem_mem' hj hj', ?_⟩
    simpa [hother j hj hj' hji] using hm

/-- Distinct object fields of an instance are at distinct locations. -/
theorem objLocs_inj {fs : List (PropertyKey × SVal)} {ls : List Loc} (hlen : ls.length = fs.length)
    (hnd : (objLocs fs ls).Nodup)
    {i j : Nat} (hi : i < fs.length) (hj : j < fs.length) (hi' : i < ls.length) (hj' : j < ls.length)
    (hoi : (fs[i]'hi).2.isObj = true) (hoj : (fs[j]'hj).2.isObj = true) (he : ls[i] = ls[j]) : i = j := by
  induction fs generalizing i j ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hi'
    | cons m ls =>
      have hnd' : (objLocs fs ls).Nodup ∧ (f.2.isObj = true → m ∉ objLocs fs ls) := by
        simp only [objLocs, List.zip_cons_cons, List.filter_cons] at hnd ⊢
        split at hnd
        · rename_i hf
          simp only [List.map_cons, List.nodup_cons] at hnd
          exact ⟨hnd.2, fun _ => hnd.1⟩
        · rename_i hf
          exact ⟨hnd, fun h => absurd h (by simpa using hf)⟩
      have hlen' : ls.length = fs.length := by simpa using hlen
      have hmem : ∀ k (hk : k < fs.length) (hk' : k < ls.length), (fs[k]'hk).2.isObj = true →
          ls[k] ∈ objLocs fs ls := fun k hk hk' hok => mem_objLocs (zip_getElem_mem hlen' hk) hok
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hoi hoj he
          exact absurd (he ▸ hmem j (by simpa using hj) (by simpa using hj') hoj) (hnd'.2 hoi)
      | succ i =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hoi hoj he
          exact absurd (he ▸ hmem i (by simpa using hi) (by simpa using hi') hoi) (hnd'.2 hoj)
        | succ j =>
          simp only [List.getElem_cons_succ] at hoi hoj he
          rw [ih hlen' hnd'.1 (by simpa using hi) (by simpa using hj) (by simpa using hi') (by simpa using hj') hoi hoj he]

/-- Writing the array of an array field of an instance variable, which may be written: the
representation with the new contents. -/
theorem RepL.writeFieldArr {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) (hwr : x ∈ Δ.writable)
    {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs) {i : Nat} (hi : i < fs.length)
    {vs : List Value} (hfi : (fs[i]'hi).2 = .arr vs) {m : Loc}
    (hm : ∃ o, st.obj? (L x) = some o ∧ o.ownProperty? (fs[i]'hi).1 = some (.data (.object m)))
    {vs' : List Value} (hsize : vs'.length ≤ 2^32 - 1) (hvalid : ∀ v ∈ vs', v.Valid st)
    {s' : σ} (hx' : Vars.val s' x = .inst (fs.set i ((fs[i]'hi).1, .arr vs')))
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s) :
    RepL Δ L Es scs s' (RepL.arrayWrite st m vs') := by
  have hobx : (Vars.val s x).isObj = true := by rw [hfs]; rfl
  have hd := h.holdsR hx hobx
  rw [hfs] at hd
  have hob : (fs[i]'hi).2.isObj = true := by rw [hfi]; rfl
  obtain ⟨o, ho, hmo⟩ := hm
  obtain ⟨P, ls, hlen, ho', hf, hnd, hkeys, hmi⟩ := hd.fieldLoc hi hob ho hmo
  have hmem : ((fs[i]'hi), m) ∈ fs.zip ls := by
    have := zip_getElem_mem hlen hi
    rwa [show ls[i]'(hlen ▸ hi) = m from by rw [List.getElem?_eq_getElem (hlen ▸ hi)] at hmi; exact Option.some.inj hmi] at this
  have hfm : DenseArray st m vs := by have := (hf _ hmem hob).1; rw [hfi] at this; exact this
  have hmx : m ≠ L x := (hf _ hmem hob).2
  have hminner : m ∈ (Vars.val s x).fieldLocs st (L x) := by
    rw [hfs, SVal.fieldLocs_inst ho']; exact mem_objLocs hmem hob
  obtain ⟨hmr, hmw, hmL, hmI, hmT, hmN⟩ := h.inner x hx m hminner
  have hlt : m < st.objs.size := lt_of_obj? hfm
  have hmz : ∀ y, LiveR Δ scs y → m ∉ (Vars.val s y).frozen st (L y) := fun y hy hm' =>
    ((h.frozen y hy m (.inr hm')).2 x hx hobx (.inl hwr)).2.2 hminner
  have hinY : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true →
      (Vars.val s y).inner (RepL.arrayWrite st m vs') (L y) = (Vars.val s y).inner st (L y) :=
    fun y hy hoy => SVal.inner_setObj (h.holdsR hy hoy) (hmL y hy hoy) (hmN y hy) (hmz y hy)
  have hwf : ObjWF st m (denseArray st.intrinsics.arrayPrototype vs') :=
    ObjWF.denseArray (hfm.proto_lt h.world) hsize hvalid
  obtain ⟨hw, hxr⟩ := World.setObj h.realmWorld h.realm h.world.cells hmr hwf
  have hst : ∀ k, k ≠ m → (RepL.arrayWrite st m vs').obj? k = st.obj? k := by
    intro k hk; simp [RepL.arrayWrite, Ne.symm hk]
  have hst' : ∀ k, k < st.objs.size → k ∉ [m] → (RepL.arrayWrite st m vs').obj? k = st.obj? k :=
    fun k _ hk => hst k (by simpa using hk)
  have hint : (RepL.arrayWrite st m vs').intrinsics = st.intrinsics := rfl
  -- the instance after the write
  have hnew : (SVal.inst (fs.set i ((fs[i]'hi).1, .arr vs'))).Holds (RepL.arrayWrite st m vs') (L x) := by
    refine ⟨P, ls, by simpa using hlen, ?_, fun q hq hqo => ?_, ?_, ?_⟩
    · rw [hst _ (Ne.symm hmx), ho', instProps_set hi hlen (fun m => by rw [hfi]; rfl)]
    · rcases zip_set_mem hq with ⟨m', hm', rfl⟩ | ⟨j, hj, hj', hji, rfl⟩
      · rw [hmi] at hm'; cases hm'
        refine ⟨by simp [SVal.FieldHolds, DenseArray, RepL.arrayWrite, hlt], hmx⟩
      · have hmem' : ((fs[j]'hj), (ls[j]'hj')) ∈ fs.zip ls := by
          have := zip_getElem_mem hlen hj; exact this
        have hq2 : ls[j]'hj' ≠ m := by
          intro e
          have hmi' : ls[i]'(hlen ▸ hi) = m := by
            rw [List.getElem?_eq_getElem (hlen ▸ hi)] at hmi; exact Option.some.inj hmi
          exact hji (objLocs_inj hlen hnd hj hi hj' (hlen ▸ hi) hqo hob (e.trans hmi'.symm))
        have hz : m ∉ (fs[j]'hj).2.fieldFrozen st (ls[j]'hj') := fun hm' =>
          ((h.frozen x hx m (.inr (by rw [hfs, SVal.frozen_inst ho']; exact List.mem_flatMap.2 ⟨_, hmem', hm'⟩))).2
            x hx hobx (.inl hwr)).2.2 hminner
        exact ⟨(SVal.FieldHolds.setObj (hf _ hmem' hqo).1 hq2 hz).1, (hf _ hmem' hqo).2⟩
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
      (Vars.val s y).Holds st (L y) → (Vars.val s y).Holds (RepL.arrayWrite st m vs') (L y) :=
    fun y hy hoy hne hv => hv.frame hst' hint (by simpa using hneL y hy hoy)
      (fun _ _ k hk fs' => by simp at hk; subst hk; exact DenseArray.not_record hfm fs')
      (fun k hk => by simp at hk; subst hk; exact hmN y hy)
      (fun k hk => by simp at hk; subst hk; exact hmI y hy hne)
      (fun k hk hm' => by
        simp at hk; subst hk
        exact ((h.frozen y hy k (.inr hm')).2 x hx hobx (.inl hwr)).2.2 hminner)
  have hin : ∀ y, LiveR Δ scs y →
      (Vars.val s' y).fieldLocs (RepL.arrayWrite st m vs') (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx; rw [hx', hfs]; simp only [SVal.fieldLocs, hst _ (Ne.symm hmx)]
    · rw [hother y hyx]
      cases hv : Vars.val s y with
      | inst fs' => exact SVal.fieldLocs_kept (hst _ (hneL y hy (by rw [hv]; rfl)))
      | _ => rfl
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hv : sl.var = x
    · simp [bindingOf, hv, hx', hfs, SVal.enc]
    · simp [bindingOf, hother _ hv]
  refine ⟨h.realmWorld, hw, hxr, h.keeps.setObj (hmw hwr) hlt (fun _ => by
      unfold DenseArray at hfm; simp [protoOf, hfm, denseArray]), h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend fun _ _ => rfl, h.nodup, ?_, ?_, ?_, h.pins, ?_,
    h.nest.transport (fun y hy hoy => ?_) rfl rfl rfl fun _ hp => hp, ?_, ?_, ?_, ?_, by rw [hrand]; exact h.host.congr rfl⟩
  rotate_left 4
  · rw [hkind] at hoy
    refine ⟨hy, hoy, rfl, ?_⟩
    by_cases hye : y = x
    · subst hye; rw [hx', hfs]; rfl
    · rw [hother y hye]; exact hinY y (.inl hy) hoy
  rotate_left 3
  · -- the pairs: the written array is none of them
    have hdep : ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s y).isObj = true →
        (Vars.val s y).inner (RepL.arrayWrite st m vs') (L y) = (Vars.val s y).inner st (L y) ∧
        (Vars.val s y).frozen (RepL.arrayWrite st m vs') (L y) = (Vars.val s y).frozen st (L y) ∧
        (Vars.val s y).fieldLocs (RepL.arrayWrite st m vs') (L y) = (Vars.val s y).fieldLocs st (L y) := by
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
    have hoN : (RepL.arrayWrite st m vs').obj? (L x) =
        some (recordObject P (instProps (fs.set i ((fs[i]'hi).1, .arr vs')) ls)) := by
      rw [hst _ (Ne.symm hmx), ho', instProps_set hi hlen (fun m => by rw [hfi]; rfl)]
    have hxz : ∀ m' ∈ (Vars.val s' x).frozen (RepL.arrayWrite st m vs') (L x), m' ∈ (Vars.val s x).frozen st (L x) := by
      rw [hx', hfs]
      refine frozen_inst_set ho' hoN (fun _ _ => rfl) fun j hj hj' hji => ?_
      cases hoj : (fs[j]'hj).2.isObj
      · rw [SVal.fieldFrozen_of_not_obj hoj, SVal.fieldFrozen_of_not_obj hoj]
      · have hmem' := zip_getElem_mem' hj hj'
        have hq2 : ls[j]'hj' ≠ m := by
          intro e
          have hmi' : ls[i]'(hlen ▸ hi) = m := by
            rw [List.getElem?_eq_getElem (hlen ▸ hi)] at hmi; exact Option.some.inj hmi
          exact hji (objLocs_inj hlen hnd hj hi hj' (hlen ▸ hi) hoj hob (e.trans hmi'.symm))
        have hz : m ∉ (fs[j]'hj).2.fieldFrozen st (ls[j]'hj') := fun hm' => hmz x hx (by
          rw [hfs, SVal.frozen_inst ho']; exact List.mem_flatMap.2 ⟨_, hmem', hm'⟩)
        exact (SVal.FieldHolds.setObj (hf _ hmem' hoj).1 hq2 hz).2
    refine h.frozen.transport (fun y hy => ⟨fun m' hm' => ⟨hy, ?_⟩, fun hoy hwy => ⟨hy, rfl, ?_⟩⟩) fun _ h => h
    · by_cases hye : y = x
      · subst hye
        rcases hm' with ⟨h1, h2, h3⟩ | hm'
        · exact .inl ⟨h1, by rw [← hkind]; exact h2, h3⟩
        · exact .inr (hxz m' hm')
      · unfold FrozenAt at hm' ⊢
        rw [hother y hye] at hm'
        by_cases hoy : (Vars.val s y).isObj = true
        · rwa [(hdep y hy hye hoy).2.1] at hm'
        · have hoy' : (Vars.val s y).isObj = false := by simpa using hoy
          simp only [SVal.frozen_of_not_obj hoy'] at hm' ⊢; exact hm'
    · rw [hkind] at hoy
      refine ⟨hoy, fun m' hm' => ?_, fun m' hm' => (by rwa [hin y hy] at hm'), ?_⟩
      · by_cases hye : y = x
        · subst hye; rw [hx'] at hm'; simp [SVal.inner] at hm'
        · rw [hother y hye] at hm'; rwa [hinY y hy hoy] at hm'
      by_cases hye : y = x
      · subst hye; exact .inl hwr
      · rwa [hother y hye] at hwy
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
      · rw [hinY z hz hoz]; exact h6 z hz
      · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
  · intro p hp hy fs' hfs'
    have hold : ∃ fs'', Vars.val s p.1 = .inst fs'' := by
      by_cases hpx : p.1 = x
      · exact ⟨fs, by rw [hpx, hfs]⟩
      · exact ⟨fs', by rw [← hother _ hpx]; exact hfs'⟩
    obtain ⟨fs'', hfs''⟩ := hold
    have hne := hneL p.1 hy (by rw [hfs'']; rfl)
    simp only [protoOf, hst _ hne]
    exact h.protos p hp hy fs'' hfs''

theorem SVal.enc_scalar {v : SVal} (h : v.isObj = false) (l m : Loc) : v.enc l = v.enc m := by
  cases v <;> simp_all [SVal.isObj, SVal.enc]

theorem replaceData_instProps_absent {fs : List (PropertyKey × SVal)} {ls : List Loc} {k : PropertyKey} {w : Value}
    (hk : ∀ q ∈ fs, q.1 ≠ k) : replaceData (instProps fs ls) k w = instProps fs ls := by
  induction fs generalizing ls with
  | nil => simp [instProps, replaceData]
  | cons g gs ih =>
    cases ls with
    | nil => simp [instProps, replaceData]
    | cons n ns =>
      have := ih (ls := ns) (fun q hq => hk q (by simp [hq]))
      simp only [instProps, replaceData, List.zip_cons_cons, List.map_cons] at this ⊢
      rw [ite_eq_right (hk g (by simp)), this]

theorem instProps_replace {fs : List (PropertyKey × SVal)} {ls : List Loc} {i : Nat} {v : SVal} (hi : i < fs.length)
    (hlen : ls.length = fs.length) (hkeys : (fs.map Prod.fst).Nodup) (hv : v.isObj = false) :
    replaceData (instProps fs ls) (fs[i]'hi).1 (v.enc 0) = instProps (fs.set i ((fs[i]'hi).1, v)) ls := by
  induction fs generalizing i ls with
  | nil => cases hi
  | cons f fs ih =>
    cases ls with
    | nil => cases hlen
    | cons m ls =>
      rw [List.map_cons] at hkeys
      have hk := List.nodup_cons.1 hkeys
      cases i with
      | zero =>
        have hrest : ∀ q ∈ fs, q.1 ≠ f.1 := fun q hq e => hk.1 (by rw [← e]; exact List.mem_map_of_mem hq)
        have hr := replaceData_instProps_absent (ls := ls) (w := v.enc 0) hrest
        simp only [instProps, replaceData, List.zip_cons_cons, List.map_cons, List.getElem_cons_zero,
          List.set_cons_zero]
        simp only [instProps, replaceData] at hr
        rw [ite_eq_left trivial, hr, SVal.enc_scalar hv 0 m]
      | succ i =>
        have hne : f.1 ≠ (fs[i]'(by simpa using hi)).1 := fun e => hk.1 (by
          rw [e]; exact List.mem_map_of_mem (List.getElem_mem _))
        have := ih (i := i) (ls := ls) (by simpa using hi) (by simpa using hlen) hk.2
        simp only [instProps, replaceData, List.zip_cons_cons, List.map_cons, List.getElem_cons_succ,
          List.set_cons_succ] at this ⊢
        rw [ite_eq_right hne, this]

theorem replaceData_mem {props : Fields} {k : PropertyKey} {w : Value} {kp : PropertyKey × Property}
    (h : kp ∈ replaceData props k w) : kp ∈ props ∨ kp = (k, .data w) := by
  simp only [replaceData, List.mem_map] at h
  obtain ⟨⟨k', p⟩, hm, he⟩ := h
  split at he
  · rename_i hk; subst hk; exact .inr he.symm
  · exact .inl (he ▸ hm)

/-- Writing a scalar field of the receiver, which may be written: the representation with the new
value. -/
theorem RepL.writeFieldScalar {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : RepL Δ L Es scs s st) {x : ν} (hx : Δ.recv = some x) (hwr : x ∈ Δ.writable)
    {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs) {i : Nat} (hi : i < fs.length)
    (hsc : (fs[i]'hi).2.isObj = false) {v : SVal} (hv : v.isObj = false) (hvok : v.Ok)
    {o : Obj} (ho : st.obj? (L x) = some o)
    {s' : σ} (hx' : Vars.val s' x = .inst (fs.set i ((fs[i]'hi).1, v)))
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hrand : Vars.rand s' = Vars.rand s)
    (hnorecs : ∀ y rs, Vars.val s y ≠ .records rs) :
    RepL Δ L Es scs s' { st with objs := st.objs.set! (L x) { o with props := replaceData o.props (fs[i]'hi).1 (v.enc 0) } } := by
  have hobx : (Vars.val s x).isObj = true := by rw [hfs]; rfl
  obtain ⟨-, -, hok0, hd, hrealm, hown, hneL, hneT⟩ := h.recv x hx
  rw [hfs] at hd hok0
  obtain ⟨P, ls, hlen, ho', hf, hnd, hkeys⟩ := hd
  rw [ho'] at ho; cases ho
  let o' : Obj := recordObject P (instProps (fs.set i ((fs[i]'hi).1, v)) ls)
  have ho'eq : { recordObject P (instProps fs ls) with props := replaceData (recordObject P (instProps fs ls)).props (fs[i]'hi).1 (v.enc 0) } = o' := by
    simp only [o', recordObject, instProps_replace hi hlen hkeys hv]
  rw [ho'eq]
  have hlt : L x < st.objs.size := lt_of_obj? ho'
  have hst : ∀ k, k ≠ L x → ({ st with objs := st.objs.set! (L x) o' } : State).obj? k = st.obj? k := by
    intro k hk; simp [State.obj?, Ne.symm hk]
  have hst' : ∀ k, k < st.objs.size → k ∉ [L x] → ({ st with objs := st.objs.set! (L x) o' } : State).obj? k = st.obj? k :=
    fun k _ hk => hst k (by simpa using hk)
  have hlx : ({ st with objs := st.objs.set! (L x) o' } : State).obj? (L x) = some o' := by
    simp [State.obj?, hlt]
  have hP : P < L x := (h.world.cells.objs _ _ ho').proto P rfl
  have hwf : ObjWF st (L x) o' := by
    refine ⟨fun p hp => by simp only [o', recordObject, Option.some.injEq] at hp; subst hp; exact hP, fun kp hkp => ?_, trivial⟩
    simp only [o', recordObject] at hkp
    rw [← instProps_replace hi hlen hkeys hv] at hkp
    rcases replaceData_mem hkp with hm | rfl
    · exact (h.world.cells.objs _ _ ho').props kp (by simpa [recordObject] using hm)
    · cases v <;> simp_all [SVal.isObj, SVal.enc, Property.Valid, Value.Valid]
  obtain ⟨hw, hxr⟩ := World.setObj h.realmWorld h.realm h.world.cells hrealm hwf
  have hnew : (SVal.inst (fs.set i ((fs[i]'hi).1, v))).Holds { st with objs := st.objs.set! (L x) o' } (L x) := by
    refine ⟨P, ls, by simpa using hlen, hlx, fun q hq hqo => ?_, ?_, ?_⟩
    · rcases zip_set_mem hq with ⟨m', hm', rfl⟩ | ⟨j, hj, hj', hji, rfl⟩
      · simp [hv] at hqo
      · have hmem' : ((fs[j]'hj), (ls[j]'hj')) ∈ fs.zip ls := zip_getElem_mem hlen hj
        obtain ⟨h1, h2⟩ := hf _ hmem' hqo
        refine ⟨(SVal.FieldHolds.frame h1 (fun k hk => hst k ?_) rfl).1, h2⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact h2
        · have hkx : k ∈ (Vars.val s x).frozen st (L x) := by
            rw [hfs, SVal.frozen_inst ho']; exact List.mem_flatMap.2 ⟨_, hmem', hk⟩
          exact fun e => ((h.frozen x (.inr hx) k (.inr hkx)).2 x (.inr hx) hobx (.inl hwr)).1 e.symm
    · rw [objLocs_set hi hlen (by rw [hv, hsc])]; exact hnd
    · have : (fs.map Prod.fst).set i (fs[i]'hi).1 = fs.map Prod.fst := by
        conv => rhs; rw [← List.set_getElem_self (as := fs.map Prod.fst) (i := i) (by simpa using hi)]
        simp
      simpa [this] using hkeys
  have hok' : (Vars.val s' x).Ok := by
    rw [hx']
    intro q hq k hk
    rcases List.mem_or_eq_of_mem_set hq with hq | rfl
    · exact hok0 q hq k hk
    · simp only at hk; rw [hk] at hvok; exact hvok
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y; by_cases hy : y = x
    · subst hy; rw [hx', hfs]; rfl
    · rw [hother y hy]
  have hxL : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ≠ x → L y ≠ L x := by
    rintro y (hy | hy) hoy hne
    · exact hneL y hy hoy
    · exact absurd (Option.some.inj (hy.symm.trans hx)) hne
  have hninner : ∀ y, LiveR Δ scs y → L x ∉ (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hm
    exact (h.inner y hy (L x) hm).2.2.1 x (.inr hx) hobx rfl
  -- the instance is no array inside a variable, being an ordinary object
  have hxin : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → L x ∉ (Vars.val s y).inner st (L y) :=
    fun y hy hoy => SVal.not_mem_inner (h.holdsR hy hoy) ho' (fun n e => by simp [recordObject] at e)
  have hxz : ∀ y, LiveR Δ scs y → L x ∉ (Vars.val s y).frozen st (L y) := fun y hy hm =>
    ((h.frozen y hy _ (.inr hm)).2 x (.inr hx) hobx (.inl hwr)).1 rfl
  have hinY : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ≠ x →
      (Vars.val s y).inner { st with objs := st.objs.set! (L x) o' } (L y) = (Vars.val s y).inner st (L y) :=
    fun y hy hoy hne => SVal.inner_setObj (h.holdsR hy hoy) (hxL y hy hoy hne) (hxin y hy hoy) (hxz y hy)
  have hframe : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ≠ x →
      (Vars.val s y).Holds st (L y) → (Vars.val s y).Holds { st with objs := st.objs.set! (L x) o' } (L y) :=
    fun y hy hoy hne hv' => hv'.frame hst' rfl (by simpa using hxL y hy hoy hne)
      (fun rs hrs => absurd hrs (hnorecs y rs)) (fun k hk => by simp at hk; subst hk; exact hxin y hy hoy)
      (fun k hk => by simp at hk; subst hk; exact hninner y hy)
      (fun k hk hm => by
        simp at hk; subst hk
        exact ((h.frozen y hy _ (.inr hm)).2 x (.inr hx) hobx (.inl hwr)).1 rfl)
  have hin : ∀ y, LiveR Δ scs y →
      (Vars.val s' y).fieldLocs { st with objs := st.objs.set! (L x) o' } (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      rw [hx', hfs]
      simp only [SVal.fieldLocs]
      rw [hlx, ho']
      simp only [o', recordObject, propLocs_instProps]
      rw [objLocs_set hi hlen (by rw [hv, hsc])]
    · rw [hother y hyx]
      cases hv' : Vars.val s y with
      | inst fs' => exact SVal.fieldLocs_kept (hst _ (hxL y hy (by rw [hv']; rfl) hyx))
      | _ => rfl
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hvx : sl.var = x
    · simp [bindingOf, hvx, hx', hfs, SVal.enc]
    · simp [bindingOf, hother _ hvx]
  refine ⟨h.realmWorld, hw, hxr, h.keeps.setObj (hown hwr) hlt (fun _ => by
      simp [protoOf, ho', recordObject, o']), h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend fun _ _ => rfl, h.nodup, ?_, ?_, ?_, h.pins, ?_,
    h.nest.transport (fun y hy hoy => ?_) rfl rfl rfl fun _ hp => hp, ?_, ?_, ?_, ?_, by rw [hrand]; exact h.host.congr rfl⟩
  rotate_left 4
  · rw [hkind] at hoy
    refine ⟨hy, hoy, rfl, ?_⟩
    by_cases hye : y = x
    · subst hye; rw [hx', hfs]; rfl
    · rw [hother y hye]; exact hinY y (.inl hy) hoy hye
  rotate_left 3
  · refine h.frozenOk_write (.inr hx) hobx hwr (w := L x) (.inl rfl) hst rfl hother
      (fun y hy hne hoy => ⟨hxL y hy hoy hne, hxin y hy hoy, hninner y hy⟩)
      (by rw [hx']; rfl) ?_ (fun m hm => by rw [hx'] at hm; simp [SVal.inner] at hm) (fun m hm => by rw [hin x (.inr hx)] at hm; exact hm)
    rw [hx', hfs]
    refine frozen_inst_set ho' hlx (fun m _ => by rw [SVal.fieldFrozen_of_not_obj hv]) fun j hj hj' hji => ?_
    cases hoj : (fs[j]'hj).2.isObj
    · rw [SVal.fieldFrozen_of_not_obj hoj, SVal.fieldFrozen_of_not_obj hoj]
    · have hmem' : ((fs[j]'hj), (ls[j]'hj')) ∈ fs.zip ls := zip_getElem_mem hlen hj
      obtain ⟨h1, h2⟩ := hf _ hmem' hoj
      refine (SVal.FieldHolds.frame h1 (fun k hk => hst k ?_) rfl).2
      rcases List.mem_cons.1 hk with rfl | hk
      · exact h2
      · have hkx : k ∈ (Vars.val s x).frozen st (L x) := by
          rw [hfs, SVal.frozen_inst ho']; exact List.mem_flatMap.2 ⟨_, hmem', hk⟩
        exact fun e => ((h.frozen x (.inr hx) k (.inr hkx)).2 x (.inr hx) hobx (.inl hwr)).1 e.symm
  · intro y hy
    have hyx : y ≠ x := fun e => h.live_ne_recv hy hx e
    rw [hother y hyx]; exact h.oks y hy
  · intro y hy hoy
    have hyx : y ≠ x := fun e => h.live_ne_recv hy hx e
    rw [hother y hyx] at hoy ⊢
    obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
    exact ⟨hframe y (.inl hy) hoy hyx hdy, h3, h4, h5⟩
  · intro y z hy hz hoy hoz hne
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hne
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    exact ⟨by rw [hst _ (fun e => hneT p hp e.symm)]; exact h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩
  · intro r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    have hrx : r = x := Option.some.inj (hr.symm.trans hx)
    subst hrx
    refine ⟨h1, ⟨_, hx'⟩, hok', by rw [hx']; exact hnew, h5, h6,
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
      · rw [hinY z hz hoz hzx]; exact h6 z hz
      · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
  · intro p hp hy fs' hfs'
    have hold : ∃ fs'', Vars.val s p.1 = .inst fs'' := by
      by_cases hpx : p.1 = x
      · exact ⟨fs, by rw [hpx, hfs]⟩
      · exact ⟨fs', by rw [← hother _ hpx]; exact hfs'⟩
    obtain ⟨fs'', hfs''⟩ := hold
    by_cases hpx : p.1 = x
    · have hold' := h.protos p hp hy fs'' hfs''
      rw [hpx] at hold' ⊢
      rw [protoOf, ho'] at hold'
      rw [protoOf, hlx]
      exact hold'
    · simp only [protoOf, hst _ (hxL p.1 hy (by rw [hfs'']; rfl) hpx)]
      exact h.protos p hp hy fs'' hfs''

end recv

/-- The object fields of an instance are not the instance. -/
theorem SVal.Holds.fieldLocs_ne {st : State} {l m : Loc} {fs : List (PropertyKey × SVal)} (h : (SVal.inst fs).Holds st l)
    (hm : m ∈ (SVal.inst fs).fieldLocs st l) : m ≠ l := by
  obtain ⟨P, ls, -, ho, hf, -⟩ := h
  rw [SVal.fieldLocs_inst ho] at hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
  obtain ⟨hp, hob⟩ := List.mem_filter.1 hp
  exact (hf p hp hob).2

/-! ## Calls that write an instance -/

section afterCall

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν}

/-- After a call that kept every object of the state except an instance variable's object and
object fields, the instance holding its new fields, whose object fields are new objects or ones it
had: the representation with the instance's new value. -/
theorem RepL.afterInstCall {L : ν → Loc} {s : σ} {st : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : RepL Δ L Es scs s st) {x : ν} (hx : LiveR Δ scs x) (hwr : x ∈ Δ.writable)
    {fs : List (PropertyKey × SVal)} (hfs : Vars.val s x = .inst fs)
    {fs' : List (PropertyKey × SVal)} {s' : σ} (hx' : Vars.val s' x = .inst fs')
    (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y) (hok' : (SVal.inst fs').Ok)
    (hnorecs : ∀ y rs, Vars.val s y ≠ .records rs)
    (hxin : ∀ y, LiveR Δ scs y → y ≠ x → L x ∉ (Vars.val s y).inner st (L y))
    {st' : State} (hw : World st') (hrx : Extends Δ.realm st')
    (hk : KeepsBut st st' (L x :: (SVal.inst fs).fieldLocs st (L x))) (hd : (SVal.inst fs').Holds st' (L x))
    (hprov : ∀ m ∈ (SVal.inst fs').fieldLocs st' (L x), st.objs.size ≤ m ∨ m ∈ (SVal.inst fs).fieldLocs st (L x))
    {ext : List Loc}
    (hzx : ∀ m ∈ (SVal.inst fs').frozen st' (L x), m ≠ L x ∧ m ∉ (SVal.inst fs').fieldLocs st' (L x) ∧
      (st.objs.size ≤ m ∨ m ∈ (SVal.inst fs).frozen st (L x) ∨ m ∈ ext))
    (hext : ∀ m ∈ ext, m ≠ L x → (Δ.realm.objs.size ≤ m ∧ (Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.pins.map Prod.snd ∨ m ∈ Δ.shared)) ∧
      ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s y).isObj = true → (y ∈ Δ.writable ∨ ∃ fs, Vars.val s y = .inst fs) →
        L y ≠ m ∧ m ∉ (Vars.val s y).inner st (L y) ∧ m ∉ (Vars.val s y).fieldLocs st (L y))
    (hh : HostRep Δ.s₀ (Vars.rand s') st') :
    RepL Δ L Es scs s' st' := by
  have hobx : (Vars.val s x).isObj = true := by rw [hfs]; rfl
  have hdx := h.holdsR hx hobx
  have hlx : L x < st.objs.size := hdx.lt hobx
  obtain ⟨ms, hms⟩ : ∃ ms, ms = L x :: (SVal.inst fs).fieldLocs st (L x) := ⟨_, rfl⟩
  rw [← hms] at hk
  have hinx : (Vars.val s x).fieldLocs st (L x) = (SVal.inst fs).fieldLocs st (L x) := by rw [hfs]
  -- the locations of the instance are its own or fresh
  have hown : ∀ m ∈ ms, Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.owned := by
    intro m hm
    simp only [hms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · rcases hx with hx | hx
      · exact (h.objs x hx hobx).2.2.1 hwr
      · exact (h.recv x hx).2.2.2.2.2.1 hwr
    · rw [← hinx] at hm; exact (h.inner x hx m hm).2.1 hwr
  have hneR : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ≠ x → L y ∉ ms := by
    intro y hy hoy hne hm
    simp only [hms, List.mem_cons] at hm
    rcases hm with hm | hm
    · rcases hy with hy | hy
      · rcases hx with hx | hx
        · exact h.distinct y x hy hx hoy hobx hne (.inr hwr) hm
        · exact (h.recv x hx).2.2.2.2.2.2.1 y hy hoy hm
      · rcases hx with hx | hx
        · exact (h.recv y hy).2.2.2.2.2.2.1 x hx hobx hm.symm
        · exact hne (Option.some.inj (hy.symm.trans hx))
    · rw [← hinx] at hm; exact (h.inner x hx _ hm).2.2.1 y hy hoy rfl
  have hninner : ∀ y, LiveR Δ scs y → y ≠ x → ∀ m ∈ ms, m ∉ (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hne m hm hm'
    simp only [hms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact (h.inner y hy _ hm').2.2.1 x hx hobx rfl
    · rw [← hinx] at hm; exact (h.inner x hx m hm).2.2.2.1 y hy hne hm'
  have hobj : ∀ l, l < st.objs.size → l ∉ ms → st'.obj? l = st.obj? l := fun l hl hn => hk.obj l hl hn
  have hnin2 : ∀ y, LiveR Δ scs y → y ≠ x → ∀ m ∈ ms, m ∉ (Vars.val s y).inner st (L y) := by
    intro y hy hne m hm
    simp only [hms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hxin y hy hne
    · rw [← hinx] at hm; exact (h.inner x hx m hm).2.2.2.2.2 y hy
  have hzy : ∀ y, LiveR Δ scs y → y ≠ x → ∀ m ∈ ms, m ∉ (Vars.val s y).frozen st (L y) := by
    intro y hy hne m hm hm'
    obtain ⟨h1, -, h3⟩ := (h.frozen y hy m (.inr hm')).2 x hx hobx (.inl hwr)
    simp only [hms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h1 rfl
    · rw [← hinx] at hm; exact h3 hm
  have hframe : ∀ y, LiveR Δ scs y → (Vars.val s y).isObj = true → y ≠ x →
      (Vars.val s y).Holds st (L y) → (Vars.val s y).Holds st' (L y) :=
    fun y hy hoy hne hv => hv.frame hobj hk.intrinsics (hneR y hy hoy hne)
      (fun rs e => absurd e (hnorecs y rs)) (hnin2 y hy hne) (hninner y hy hne)
      (hzy y hy hne)
  have hinY : ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s' y).fieldLocs st' (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hne
    rw [hother y hne]
    cases hv : Vars.val s y with
    | inst fs'' =>
      have hd' := h.holdsR hy (by rw [hv]; rfl)
      rw [hv] at hd'
      exact SVal.fieldLocs_kept (hobj _ (hd'.lt rfl) (hneR y hy (by rw [hv]; rfl) hne))
    | _ => rfl
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y; by_cases hy : y = x
    · subst hy; rw [hx', hfs]; rfl
    · rw [hother y hy]
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hv : sl.var = x
    · simp [bindingOf, hv, hx', hfs, SVal.enc]
    · simp [bindingOf, hother _ hv]
  have hxlt : ∀ m ∈ ms, m < st.objs.size := by
    intro m hm
    simp only [hms, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hlx
    · rw [← hinx] at hm; exact h.fieldLocs_lt hx hm
  have hdep : ∀ y, LiveR Δ scs y → y ≠ x → (Vars.val s y).isObj = true →
      (Vars.val s y).inner st' (L y) = (Vars.val s y).inner st (L y) ∧
      (Vars.val s y).frozen st' (L y) = (Vars.val s y).frozen st (L y) ∧
      (Vars.val s y).fieldLocs st' (L y) = (Vars.val s y).fieldLocs st (L y) := by
    intro y hy hne hoy
    have hdy := h.holdsR hy hoy
    refine SVal.deps_frame hdy (fun k hk => hobj k (SVal.deps_lt hdy hoy k hk) fun hm => ?_) hk.intrinsics
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hneR y hy hoy hne hm
    · rcases List.mem_append.1 hk with hk | hk
      · rcases List.mem_append.1 hk with hk | hk
        · exact hnin2 y hy hne k hm hk
        · exact hzy y hy hne k hm hk
      · exact hninner y hy hne k hm hk
  refine ⟨h.realmWorld, hw, hrx, ?_, h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend hk.env, h.nodup, ?_, ?_, ?_, h.pins, ?_,
    h.nest.transport (fun y hy hoy => ?_) rfl rfl rfl fun _ hp => hp, ?_, ?_, ?_, ?_, hh⟩
  rotate_left 5
  · rw [hkind] at hoy
    refine ⟨hy, hoy, rfl, ?_⟩
    by_cases hye : y = x
    · subst hye; rw [hx', hfs]; rfl
    · rw [hother y hye]; exact (hdep y (.inl hy) hye hoy).1
  rotate_left 3
  · intro y hy m hm
    by_cases hye : y = x
    · subst hye
      have hm' : m ∈ (SVal.inst fs').frozen st' (L y) := by
        rcases hm with ⟨hfv, -, rfl⟩ | hm
        · exact absurd rfl ((h.frozen y hx (L y) (.inl ⟨hfv, hobx, rfl⟩)).2 y hx hobx (.inl hwr)).1
        · rwa [hx'] at hm
      obtain ⟨hne1, hne2, hp⟩ := hzx m hm'
      have hlt : m < st'.objs.size := SVal.frozen_lt hd m hm'
      rcases hp with hfr | hold | hext'
      · refine ⟨⟨by have := h.keeps.objs_size; have := h.realm_s₀.objs_size; lomega,
          .inl (by have := h.keeps.objs_size; lomega)⟩, fun z hz hoz hwz => ?_⟩
        by_cases hzx : z = y
        · subst hzx; rw [hx']; exact ⟨hne1.symm, by simp [SVal.inner], hne2⟩
        · rw [hother z hzx] at hoz hwz ⊢
          rw [(hdep z hz hzx hoz).1, (hdep z hz hzx hoz).2.2]
          have hdz := h.holdsR hz hoz
          refine ⟨fun e => ?_, fun hm'' => ?_, fun hm'' => ?_⟩
          · have := hdz.lt hoz; lomega
          · have := SVal.inner_lt hdz m hm''; lomega
          · have := SVal.fieldLocs_lt hdz m hm''; lomega
      · rw [← hfs] at hold
        obtain ⟨hp', hdis⟩ := h.frozen y hx m (.inr hold)
        refine ⟨hp', fun z hz hoz hwz => ?_⟩
        by_cases hzx : z = y
        · subst hzx; rw [hx']; exact ⟨hne1.symm, by simp [SVal.inner], hne2⟩
        · rw [hother z hzx] at hoz hwz ⊢
          rw [(hdep z hz hzx hoz).1, (hdep z hz hzx hoz).2.2]
          exact hdis z hz hoz hwz
      · obtain ⟨hp', hdis⟩ := hext m hext' hne1
        refine ⟨hp', fun z hz hoz hwz => ?_⟩
        by_cases hzx : z = y
        · subst hzx; rw [hx']; exact ⟨hne1.symm, by simp [SVal.inner], hne2⟩
        · rw [hother z hzx] at hoz hwz ⊢
          rw [(hdep z hz hzx hoz).1, (hdep z hz hzx hoz).2.2]
          exact hdis z hz hzx hoz hwz
    · have hm' : FrozenAt Δ L s st y m := by
        unfold FrozenAt at hm ⊢
        rw [hother y hye] at hm
        by_cases hoy : (Vars.val s y).isObj = true
        · rwa [(hdep y hy hye hoy).2.1] at hm
        · have hoy' : (Vars.val s y).isObj = false := by simpa using hoy
          simp only [SVal.frozen_of_not_obj hoy'] at hm ⊢; exact hm
      obtain ⟨hp', hdis⟩ := h.frozen y hy m hm'
      refine ⟨hp', fun z hz hoz hwz => ?_⟩
      by_cases hzx : z = x
      · subst hzx
        obtain ⟨h1, -, h3⟩ := hdis z hz hobx (.inl hwr)
        rw [hx']
        refine ⟨h1, by simp [SVal.inner], fun hm'' => ?_⟩
        rcases hprov m hm'' with hfr | hold
        · have : m < st.objs.size := by
            rcases hm' with ⟨-, ho, rfl⟩ | hm'
            · exact (h.holdsR hy ho).lt ho
            · by_cases hoy : (Vars.val s y).isObj = true
              · exact SVal.frozen_lt (h.holdsR hy hoy) m hm'
              · rw [SVal.frozen_of_not_obj (by simpa using hoy)] at hm'; cases hm'
          lomega
        · rw [← hinx] at hold; exact h3 hold
      · rw [hother z hzx] at hoz hwz ⊢
        rw [(hdep z hz hzx hoz).1, (hdep z hz hzx hoz).2.2]
        exact hdis z hz hoz hwz
  · refine ⟨Nat.le_trans h.keeps.objs_size hk.objs_size, Nat.le_trans h.keeps.envs_size hk.envs_size,
      fun l hl ho => ?_, fun e he => (hk.env e (Nat.lt_of_lt_of_le he h.keeps.envs_size)).trans (h.keeps.env e he),
      hk.intrinsics.trans h.keeps.intrinsics, hk.globalEnv.trans h.keeps.globalEnv,
      fun l hl => (hk.proto l (Nat.lt_of_lt_of_le hl h.keeps.objs_size)).trans (h.keeps.proto l hl)⟩
    have hnot : l ∉ ms := by
      intro hm
      rcases hown l hm with h' | h'
      · lomega
      · exact ho h'
    rw [hk.obj l (Nat.lt_of_lt_of_le hl h.keeps.objs_size) hnot]
    exact h.keeps.obj l hl ho
  · intro y hy
    by_cases hye : y = x
    · subst hye; rw [hx']; exact hok'
    · rw [hother y hye]; exact h.oks y hy
  · intro y hy hoy
    by_cases hye : y = x
    · subst hye
      obtain ⟨-, h2, h3, h4⟩ := h.objs y hy hobx
      rw [hx']; exact ⟨hd, h2, h3, h4⟩
    · rw [hother y hye] at hoy ⊢
      obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
      exact ⟨hframe y (.inl hy) hoy hye hdy, h3, h4, h5⟩
  · intro y z hy hz hoy hoz hne
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hne
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    have hpn : p.1 ∉ ms := by
      intro hm
      simp only [hms, List.mem_cons] at hm
      rcases hm with hm | hm
      · rcases hx with hx | hx
        · exact h3 x hx hobx hwr hm.symm
        · exact (h.recv x hx).2.2.2.2.2.2.2 p hp hm.symm
      · rw [← hinx] at hm; exact (h.inner x hx _ hm).2.2.2.2.1 p hp rfl
    exact ⟨by rw [hobj p.1 (lt_of_obj? h1) hpn]; exact h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩
  · intro r hr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.recv r hr
    by_cases hrx' : r = x
    · subst hrx'
      exact ⟨h1, ⟨_, hx'⟩, by rw [hx']; exact hok', by rw [hx']; exact hd, h5, h6,
        fun z hz hoz => by rw [hkind] at hoz; exact h7 z hz hoz, h8⟩
    · rw [hother r hrx']
      exact ⟨h1, h2, h3, hframe r (.inr hr) (isObj_of_inst h2) hrx' h4, h5, h6,
        fun z hz hoz => by rw [hkind] at hoz; exact h7 z hz hoz, h8⟩
  · intro y hy m hm
    by_cases hyx : y = x
    · subst hyx
      rw [hx'] at hm
      rcases hprov m hm with hfr | hold
      · have hst := h.keeps.objs_size
        refine ⟨by have := h.realm.objs_size; lomega, fun _ => .inl (by lomega), fun z hz hoz e => ?_,
          fun z hz hne hm' => ?_, fun p hp e => ?_, fun z hz hm' => ?_⟩
        rotate_right
        · by_cases hzx : z = y
          · subst hzx; rw [hx'] at hm'; simp [SVal.inner] at hm'
          · rw [hother z hzx] at hm'
            by_cases hoz : (Vars.val s z).isObj = true
            · rw [(hdep z hz hzx hoz).1] at hm'
              have := SVal.inner_lt (h.holdsR hz hoz) m hm'; lomega
            · rw [SVal.inner_scalar (by simpa using hoz)] at hm'; cases hm'
        · rw [hkind] at hoz
          by_cases hzx : z = y
          · subst hzx; exact hd.fieldLocs_ne hm e.symm
          · have := (h.holdsR hz hoz).lt hoz; lomega
        · rw [hinY z hz hne] at hm'
          have := h.fieldLocs_lt hz hm'; lomega
        · have := lt_of_obj? (h.temps p hp).1; lomega
      · rw [← hinx] at hold
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hy m hold
        refine ⟨h1, h2, fun z hz hoz => by rw [hkind] at hoz; exact h3 z hz hoz, fun z hz hne => ?_, h5, fun z hz => ?_⟩
        · rw [hinY z hz hne]; exact h4 z hz hne
        · by_cases hzx : z = y
          · subst hzx; rw [hx']; simp [SVal.inner]
          · rw [hother z hzx]
            by_cases hoz : (Vars.val s z).isObj = true
            · rw [(hdep z hz hzx hoz).1]; exact h6 z hz
            · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
    · rw [hinY y hy hyx] at hm
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner y hy m hm
      refine ⟨h1, h2, fun z hz hoz => by rw [hkind] at hoz; exact h3 z hz hoz, fun z hz hne hm' => ?_, h5, fun z hz => ?_⟩
      · by_cases hzx : z = x
        · subst hzx
          rw [hx'] at hm'
          rcases hprov m hm' with hfr | hold
          · have := h.fieldLocs_lt hy hm; lomega
          · rw [← hinx] at hold; exact h4 z hz hne hold
        · rw [hinY z hz hzx] at hm'; exact h4 z hz hne hm'
      · by_cases hzx : z = x
        · subst hzx; rw [hx']; simp [SVal.inner]
        · rw [hother z hzx]
          by_cases hoz : (Vars.val s z).isObj = true
          · rw [(hdep z hz hzx hoz).1]; exact h6 z hz
          · rw [SVal.inner_scalar (by simpa using hoz)]; exact List.not_mem_nil
  · intro p hp hy fs'' hfs''
    by_cases hpx : p.1 = x
    · have := h.protos p hp hy fs (by rw [hpx, hfs])
      rw [hpx] at this ⊢
      rw [← hk.proto (L x) hlx] at this; exact this
    · rw [hother _ hpx] at hfs''
      have hne := hneR p.1 hy (by rw [hfs'']; rfl) hpx
      have := h.protos p hp hy fs'' hfs''
      have hlt : L p.1 < st.objs.size := by
        simp only [protoOf, Option.bind_eq_some_iff] at this
        obtain ⟨o, ho, -⟩ := this; exact lt_of_obj? ho
      simp only [protoOf, hobj _ hlt hne]
      exact this

end afterCall

/-! ## Calls of methods -/

section calls

variable {s : State} {env : EnvLoc} {Q : Post Value}

/-- A call of a method found as a data property of an object an expression without effects
evaluates to: its `this` is the object. -/
theorem evalExpr_call_memberP {obj : Expr} {name : String} {args : List ArrayElem} {l : Loc}
    {f : Value} (hobj : evalP s env obj = some (.object l))
    (hf : getPropP s l (ofString name) = some f)
    (h : Total (evalArgs · env args) (Q.call f (.object l)) s) :
    Total (evalExpr · env (.call (.member obj name) args)) Q s := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]
  apply Total.bind
  refine ⟨_, evalP_converges obj hobj, ?_⟩
  show Total _ Q s
  conv => enter [1, k]; simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_toPropertyKey (key := .string (ofString name)) rfl) ?_
  refine Total.bind_run (fun _ => run_getPropOf hf) ?_
  exact total_call_tail (Post.call_succ h)

set_option maxRecDepth 100000 in
theorem findBuiltin_pop :
    findBuiltin "Array.prototype.pop" = some { name := "Array.prototype.pop", call := fun _ => Builtins.Array.pop } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_shift :
    findBuiltin "Array.prototype.shift" =
      some { name := "Array.prototype.shift", call := fun _ => Builtins.Array.shift } := rfl

/-- `a.pop()` on a dense array: the last element, `undefined` for an empty array, and the array
without it. -/
theorem evalExpr_call_pop (hw : World s) {obj : Expr} {l : Loc} {vals : List Value}
    (hobj : evalP s env obj = some (.object l)) (hd : DenseArray s l vals)
    (hq : Q.ok (vals.getLast?.getD .undefined)
      { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype vals.dropLast) }) :
    Total (evalExpr · env (.call (.member obj "pop") [])) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString "pop"))
    (name := "Array.prototype.pop") hw (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, hm⟩ := hw.realm.arrayMethods
      rw [hao] at ho; cases ho; exact hm "pop" (by simp [arrayMethodNames]))
  refine evalExpr_call_memberP hobj hf (evalArgs_pure (vs := []) (by simp [evalPureArgs]) ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk findBuiltin_pop ?_⟩
  have hlen := hd.length_le hw
  rcases List.eq_nil_or_concat vals with rfl | ⟨init, v, rfl⟩
  · refine Total.of_forall (fun _ => run_pop_nil hd) ?_
    have hst : ({ s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype []) } : State) = s := by
      simp only [Array.set!_eq_setIfInBounds, setIfInBounds_self hd]
    simp only [List.getLast?_nil, Option.getD_none, List.dropLast_nil] at hq
    rw [hst] at hq; exact hq
  · rw [List.concat_eq_append] at hd hq hlen
    refine Total.of_forall (fun _ => run_pop hd (by simp at hlen; omega)) ?_
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some,
      List.dropLast_concat] at hq
    exact hq

/-- `a.shift()` on a dense array: the first element, `undefined` for an empty array, and the array
without it. -/
theorem evalExpr_call_shift (hw : World s) {obj : Expr} {l : Loc} {vals : List Value}
    (hobj : evalP s env obj = some (.object l)) (hd : DenseArray s l vals)
    (hq : Q.ok (vals.head?.getD .undefined)
      { s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype vals.tail) }) :
    Total (evalExpr · env (.call (.member obj "shift") [])) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString "shift"))
    (name := "Array.prototype.shift") hw (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, hm⟩ := hw.realm.arrayMethods
      rw [hao] at ho; cases ho; exact hm "shift" (by simp [arrayMethodNames]))
  refine evalExpr_call_memberP hobj hf (evalArgs_pure (vs := []) (by simp [evalPureArgs]) ?_)
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk findBuiltin_shift ?_⟩
  have hlen := hd.length_le hw
  cases vals with
  | nil =>
    refine Total.of_forall (fun _ => run_shift_nil hd) ?_
    have hst : ({ s with objs := s.objs.set! l (denseArray s.intrinsics.arrayPrototype []) } : State) = s := by
      simp only [Array.set!_eq_setIfInBounds, setIfInBounds_self hd]
    simp only [List.head?_nil, Option.getD_none, List.tail_nil] at hq
    rw [hst] at hq; exact hq
  | cons v rest =>
    refine Total.of_forall (fun _ => run_shift hd (by simp at hlen; omega)) ?_
    exact hq

end calls

/-! ## Arrays of variables and fields -/

section arrays

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- The expression `ae` reads, without effects, the array `get s`. -/
def ArrR {α : Type} [Prim α] (Δ : Fn ν) (scs : List (Scope ν)) (ae : Expr) (get : σ → Array α) : Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st → ∃ m, evalP st E ae = some (.object m) ∧
    DenseArray st m ((get s).toList.map Enc.enc)

/-- The expression `ae` reads, without effects, the array `get s`, whose object, allocated after the
realm, the body may write: `ae` evaluates to it as long as the environment records and the other
objects are kept, and writing it with the contents of an array `a` represents the state `set s a`. -/
def ArrW {α : Type} [Prim α] (Δ : Fn ν) (scs : List (Scope ν)) (ae : Expr) (get : σ → Array α)
    (set : σ → Array α → σ) : Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st → ∃ m, evalP st E ae = some (.object m) ∧
    DenseArray st m ((get s).toList.map Enc.enc) ∧ Δ.realm.objs.size ≤ m ∧
    (∀ st', (∀ e, st'.env? e = st.env? e) → st'.intrinsics = st.intrinsics →
      (∀ l', l' < st.objs.size → l' ≠ m → st'.obj? l' = st.obj? l') → evalP st' E ae = some (.object m)) ∧
    ∀ a : Array α, a.size ≤ 2^32 - 1 →
      RepL Δ L (E :: es) scs (set s a) (RepL.arrayWrite st m (a.toList.map Enc.enc))

theorem ArrW.toR {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (h : ArrW Δ scs ae get set) : ArrR Δ scs ae get := fun L E es s st hr => by
  obtain ⟨m, h1, h2, -⟩ := h L E es s st hr
  exact ⟨m, h1, h2⟩

/-- An array variable. -/
theorem ArrR.var {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc)) :
    ArrR Δ scs (.ident (VarNames.name sl.var)) get := fun L E es s st hr =>
  ⟨L sl.var, by simp [evalP, hr.read_obj hsl hinit (hget s) rfl], hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl⟩

/-- An array variable the body may write. -/
theorem ArrW.var {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hwr : sl.var ∈ Δ.writable)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    (set : σ → Array α → σ) (hval : ∀ s a, Vars.val (set s a) sl.var = .arr (a.toList.map Enc.enc))
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) :
    ArrW Δ scs (.ident (VarNames.name sl.var)) get set := fun L E es s st hr => by
  have hl := hr.read_obj hsl hinit (hget s) rfl
  refine ⟨L sl.var, by simp [evalP, hl], hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl,
    (hr.objs sl.var ⟨sl, hsl, rfl, hinit⟩ (by rw [hget s]; rfl)).2.1, fun st' he _ _ => ?_,
    fun a ha => hr.writeArr ⟨sl, hsl, rfl, hinit⟩ hwr (hget s) (by simpa using ha)
      (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x st) (hval s a) (hother s a) (hrand s a)⟩
  simp only [evalP, lookupVar, lookupBinding_envs he]
  simpa [lookupVar] using hl

/-- An array field of the receiver. -/
theorem ArrR.this {α : Type} [Prim α] {r : ν} (hrecv : RecvAt Δ r) (F : σ → List (PropertyKey × SVal))
    (hF : ∀ s, Vars.val s r = .inst (F s)) (i : Nat) (key : String) (get : σ → Array α)
    (hi : ∀ s, (F s)[i]? = some (.string (ofString key), .arr ((get s).toList.map Enc.enc))) :
    ArrR Δ scs (.member .this key) get := fun L E es s st hr => by
  have hlt : i < (F s).length := by
    have := hi s; rw [List.getElem?_eq_some_iff] at this; exact this.1
  have hfi : (F s)[i]'hlt = (.string (ofString key), .arr ((get s).toList.map Enc.enc)) := by
    have := hi s; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
  obtain ⟨m, hm, hob⟩ := hr.getMemberP_field (.inr hrecv.1) (hF s) hlt (by rw [hfi])
  rw [hfi] at hm hob
  have he := hr.evalP_recv hrecv
  simp only [evalP] at he
  refine ⟨m, by simp only [evalP]; rw [he]; simpa [SVal.enc] using hm, (hob rfl).1⟩

/-- An array field of the receiver, which the body may write. -/
theorem ArrW.this {α : Type} [Prim α] {r : ν} (hrecv : RecvAt Δ r) (hwr : r ∈ Δ.writable)
    (F : σ → List (PropertyKey × SVal))
    (hF : ∀ s, Vars.val s r = .inst (F s)) (i : Nat) (key : String) (get : σ → Array α)
    (hi : ∀ s, (F s)[i]? = some (.string (ofString key), .arr ((get s).toList.map Enc.enc)))
    (set : σ → Array α → σ)
    (hset : ∀ s a, F (set s a) = (F s).set i (.string (ofString key), .arr (a.toList.map Enc.enc)))
    (hother : ∀ s a y, y ≠ r → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) :
    ArrW Δ scs (.member .this key) get set := fun L E es s st hr => by
  have hlt : i < (F s).length := by
    have := hi s; rw [List.getElem?_eq_some_iff] at this; exact this.1
  have hfi : (F s)[i]'hlt = (.string (ofString key), .arr ((get s).toList.map Enc.enc)) := by
    have := hi s; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
  obtain ⟨m, hm, hob⟩ := hr.getMemberP_field (.inr hrecv.1) (hF s) hlt (by rw [hfi])
  rw [hfi] at hm hob
  have he := hr.evalP_recv hrecv
  simp only [evalP] at he
  have hd := hr.holdsR (.inr hrecv.1) (by rw [hF s]; rfl)
  rw [hF s] at hd
  obtain ⟨_, o, ho, hp, -, -, -⟩ := hd.field hlt
  rw [hfi] at hp
  have hpm : o.ownProperty? (.string (ofString key)) = some (.data (.object m)) := by
    have hm' : getMemberP st (.object (L r)) (.string (ofString key)) = some (.object m) := by simpa [SVal.enc] using hm
    simp only [getMemberP, propertyKeyP, Option.bind_some] at hm'
    rw [getPropP_own ho hp] at hm'
    simp only [SVal.enc, Option.some.injEq] at hm'
    rw [← hm']; simpa [SVal.enc] using hp
  have hminner := (hob rfl).2.2
  obtain ⟨hmr, -, hmL, -, -⟩ := hr.inner r (.inr hrecv.1) m hminner
  refine ⟨m, by simp only [evalP]; rw [he]; simpa [SVal.enc] using hm, (hob rfl).1, hmr, fun st' he' _ hobj => ?_,
    fun a ha => ?_⟩
  · have hrl : L r < st.objs.size := lt_of_obj? ho
    have ho' : st'.obj? (L r) = some o := (hobj _ hrl (hmL r (.inr hrecv.1) (by rw [hF s]; rfl))).trans ho
    simp only [evalP, thisValueP_envs (fun e _ => he' e) he, Option.bind_some, getMemberP, propertyKeyP]
    exact getPropP_own ho' hpm
  · exact hr.writeFieldArr (.inr hrecv.1) hwr (hF s) hlt (by rw [hfi]) ⟨o, ho, by rw [hfi]; exact hpm⟩
      (by simpa using ha) (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x st)
      (by rw [hF, hset, hfi]) (hother s a) (hrand s a)

/-- A scalar field of the receiver. -/
theorem pure_thisScalar {α : Type} [Slotted α] {r : ν} (hrecv : RecvAt Δ r) (F : σ → List (PropertyKey × SVal))
    (hF : ∀ s, Vars.val s r = .inst (F s)) (i : Nat) (key : String) (get : σ → α)
    (hi : ∀ s, (F s)[i]? = some (.string (ofString key), Slotted.toS (get s))) :
    SimPure Δ scs (.member .this key) (fun s => some (get s)) := by
  intro L E es s st c hr hc
  cases hc
  have hlt : i < (F s).length := by
    have := hi s; rw [List.getElem?_eq_some_iff] at this; exact this.1
  have hfi : (F s)[i]'hlt = (.string (ofString key), Slotted.toS (get s)) := by
    have := hi s; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
  obtain ⟨m, hm, -⟩ := hr.getMemberP_field (.inr hrecv.1) (hF s) hlt (by rw [hfi])
  rw [hfi] at hm
  have he := hr.evalP_recv hrecv
  simp only [evalP] at he
  have hok : (Slotted.toS (get s)).Ok := by
    have := (hr.recv r hrecv.1).2.2.1
    rw [hF s] at this
    cases ht : Slotted.toS (get s) with
    | int k => exact this _ (List.mem_of_getElem? (hi s)) k (by rw [ht])
    | _ => first | trivial | exact absurd (Slotted.scalar (get s)) (by rw [ht]; simp [SVal.isObj])
  refine ⟨?_, (Slotted.ok_iff _).1 hok⟩
  simp only [evalP]; rw [he]; simpa [Slotted.enc_toS] using hm

/-! ### Reads -/

/-- `a[k]` of an array. -/
theorem pure_indexA {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} (ha : ArrR Δ scs ae get) {e : Expr}
    {f : σ → Option Int} (hk : SimPure Δ scs e f) :
    SimPure Δ scs (.index ae e) (fun s => (f s).bind fun k => read (get s) k) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨k, hkv, hc⟩ := hc
  obtain ⟨ek, ok⟩ := hk L E es s st k hr hkv
  simp only [read] at hc; split at hc <;> cases hc
  rename_i hb
  refine ⟨?_, trivial⟩
  obtain ⟨m, hl, hd⟩ := ha L E es s st hr
  have hsize := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  simp only [evalP, hl, Option.bind_some, ek, Enc.enc, hkey]
  by_cases hin : 0 ≤ k ∧ k.toNat < (get s).size
  · simp only [idx, hin, and_self, ↓reduceDIte]
    rw [hd.getMemberP_index (by simpa using hsize) (by simpa using hin.2)]
    simp
  · simp only [idx, hin, ↓reduceDIte]
    have hge : (get s).size ≤ k.toNat := by omega
    simp only [getMemberP, propertyKeyP, Option.bind_some, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]
    rw [getPropP, show PropertyKey.string (JSString.ofNat k.toNat) = .ofNat k.toNat from rfl,
      findPropertyP_beyond hr.world hd (by simpa using hge) (by omega)]
    rfl

/-- `a.length` of an array. -/
theorem pure_lengthA {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} (ha : ArrR Δ scs ae get) :
    SimPure Δ scs (.member ae "length") (fun s => some (len (get s))) := by
  intro L E es s st c hr hc
  cases hc
  obtain ⟨m, hl, hd⟩ := ha L E es s st hr
  have hsize := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  refine ⟨?_, by show ((get s).size : Int).natAbs ≤ 2^53; omega⟩
  simp only [evalP, hl, Option.bind_some, hd.getMemberP_length, Enc.enc, len, List.length_map,
    Array.length_toList]
  rfl

/-! ### Writes -/

/-- `obj.key = e` with `obj` and `e` without effects, for an ordinary object with a writable own
field `key`. -/
theorem total_assign_memberP {st : State} {E : EnvLoc} {obj rhs : Expr} {key : String} {l : Loc} {o : Obj}
    {old v : Value} {Q : Post Value} (hobj : evalP st E obj = some (.object l)) (hrhs : evalP st E rhs = some v)
    (ho : st.obj? l = some o) (hk : o.kind = .ordinary) (he : o.extensible = true) (hu : o.unmodelled = [])
    (hp : o.props.lookup (.string (ofString key)) = some (.data old))
    (hq : Q.ok v { st with objs := st.objs.set! l { o with props := replaceData o.props (.string (ofString key)) v } }) :
    Total (evalExpr · E (.assign none (.member obj key) rhs)) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  conv => enter [1, k]; rw [evalExpr, evalRef]; simp only [bind_assoc, pure_bind]
  apply Total.bind
  refine ⟨_, evalP_converges obj hobj, ?_⟩
  apply Total.bind
  refine ⟨_, (evalP_converges rhs hrhs).succ, ?_⟩
  refine Total.of_forall (o := (.ok _, _)) (fun _ => ?_) hq
  simp [putRef, putV, run_bind, run_toPropertyKey (v := .string (ofString key)) rfl,
    run_objSet_ordinary ho hk he hu hp]

/-- `this.key = e` for a scalar field of the receiver, with `e` without effects. -/
theorem eff_thisScalar {α : Type} [Slotted α] {r : ν} (hrecv : RecvAt Δ r) (hwr : r ∈ Δ.writable)
    (F : σ → List (PropertyKey × SVal)) (hF : ∀ s, Vars.val s r = .inst (F s)) (i : Nat) (key : String)
    (get : σ → α) (hi : ∀ s, (F s)[i]? = some (.string (ofString key), Slotted.toS (get s)))
    (set : σ → α → σ) (hset : ∀ s a, F (set s a) = (F s).set i (.string (ofString key), Slotted.toS a))
    (hother : ∀ s a y, y ≠ r → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s)
    (hnorecs : ∀ (s : σ) (y : ν) rs, Vars.val s y ≠ .records rs) {e : Expr} {f : σ → Option α} (he : SimPure Δ scs e f) :
    SimEff (ρ := ρ) Δ scs (.assign none (.member .this key) e) (SM.step fun s => (f s).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨a, ha, rfl⟩ := hs'
  obtain ⟨ev, ok⟩ := he L E es s st a hr ha
  have hlt : i < (F s).length := by
    have := hi s; rw [List.getElem?_eq_some_iff] at this; exact this.1
  have hfi : (F s)[i]'hlt = (.string (ofString key), Slotted.toS (get s)) := by
    have := hi s; rw [List.getElem?_eq_getElem hlt] at this; exact Option.some.inj this
  have hd := hr.holdsR (.inr hrecv.1) (by rw [hF s]; rfl)
  rw [hF s] at hd
  obtain ⟨P, ls, hlen, ho, -, -, hkeys⟩ := hd
  have hthis : evalP st E .this = some (.object (L r)) := hr.evalP_recv hrecv
  have hlook : (instProps (F s) ls).lookup (.string (ofString key)) = some (.data (Slotted.toS (get s) |>.enc (ls[i]'(hlen ▸ hlt)))) := by
    have := instProps_lookup hlen hkeys hlt
    rw [hfi] at this; exact this
  have hr' := hr.writeFieldScalar (o := recordObject P (instProps (F s) ls)) hrecv.1 hwr (hF s) hlt
    (by rw [hfi]; exact Slotted.scalar _) (Slotted.scalar a) ((Slotted.ok_iff a).2 ok) ho
    (s' := set s a) (by rw [hF, hset, hfi]) (hother s a) (hrand s a) (hnorecs s)
  rw [hfi] at hr'
  simp only [Slotted.enc_toS] at hr'
  exact total_assign_memberP hthis ev ho rfl rfl rfl hlook ⟨set s a, by simp [SM.step, ha], L, hr'⟩

theorem RepL.arrayWrite_eq {st : State} {m : Loc} {vs vs' : List Value} (hd : DenseArray st m vs) (he : vs' = vs) :
    RepL.arrayWrite st m vs' = st := by
  subst he
  have : st.objs.set! m (denseArray st.intrinsics.arrayPrototype vs') = st.objs := by
    simp only [Array.set!_eq_setIfInBounds]; exact setIfInBounds_self hd
  simp only [RepL.arrayWrite, this]

/-- `a.push(e)` inside the array capacity, with `e` without effects. -/
theorem eff_pushA {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (ha : ArrW Δ scs ae get set) {e : Expr} {fe : σ → Option α} (he : SimPure Δ scs e fe) :
    SimEff (ρ := ρ) Δ scs (.call (.member ae "push") [.expr e])
      (SM.step fun s => (fe s).bind fun v => (pushA (get s) v).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨v, hv, a', ha', rfl⟩ := hs'
  unfold pushA at ha'
  split at ha' <;> cases ha'
  rename_i hsize
  obtain ⟨ev, -⟩ := he L E es s st v hr hv
  obtain ⟨m, hl, hd, -, -, hw⟩ := ha L E es s st hr
  have hr' := hw ((get s).push v) (by simp; omega)
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString "push"))
    (name := "Array.prototype.push") hr.world (by decide) (by decide) (fun o ho => by
      obtain ⟨ao, hao, _, _, hpush, _⟩ := hr.world.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hpush)
  refine evalExpr_call_memberP hl hf (argsK_pure ev (argsK_nil hr.world ?_)).evalArgs
  refine ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo hk findBuiltin_push ?_⟩
  refine Total.of_forall (fun _ => run_push hr.world hd (by simpa using hsize)) ⟨set s ((get s).push v), ?_, L, ?_⟩
  · simp [SM.step, hv, pushA, hsize]
  · simpa [RepL.arrayWrite] using hr'

/-- `a[k] = e` inside the array, with `k` and `e` without effects. -/
theorem eff_indexAssignA {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (ha : ArrW Δ scs ae get set) {key e : Expr} {fk : σ → Option Int} {fv : σ → Option α}
    (hk : SimPure Δ scs key fk) (he : SimPure Δ scs e fv) :
    SimEff (ρ := ρ) Δ scs (.assign none (.index ae key) e)
      (SM.step fun s => (fk s).bind fun k => (fv s).bind fun v => (upd (get s) k v).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨k, hkv, v, hv, a', ha', rfl⟩ := hs'
  obtain ⟨ek, ok⟩ := hk L E es s st k hr hkv
  obtain ⟨ev, -⟩ := he L E es s st v hr hv
  simp only [upd] at ha'; split at ha' <;> cases ha'
  rename_i hb
  obtain ⟨m, hl, hd, -, -, hw⟩ := ha L E es s st hr
  have hsize := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  have hr' := hw ((get s).set! k.toNat v) (by simpa using hsize)
  refine total_assign_index (l := m) (pk := .ofNat k.toNat) hl ek ev
    (by simp [Enc.enc, propertyKeyP, hkey, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]; rfl)
    (fun call => run_putV_index hd (by simpa using hsize) (by simpa using hb.2))
    ⟨set s ((get s).set! k.toNat v), by simp [SM.step, upd, hb, hkv, hv], L, ?_⟩
  rw [map_enc_set] at hr'
  exact hr'

/-- `a.pop()`: the last element, `undefined` for an empty array, and the array without it. -/
theorem simE_popA {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (ha : ArrW Δ scs ae get set) :
    SimE Δ scs (.call (.member ae "pop") []) (fun s => (popA (get s)).map fun p => (p.1, set s p.2)) := by
  intro L E es s st a s' hr hm
  simp only [popA, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨m, hl, hd, -, -, hw⟩ := ha L E es s st hr
  have hr' := hw (get s).pop (by have := hd.length_le hr.world; simp at this ⊢; omega)
  refine evalExpr_call_pop hr.world hl hd ⟨?_, trivial, ?_⟩
  · cases h : (get s).back? with
    | none =>
      have : (get s) = #[] := by simpa [Array.back?_eq_none_iff] using h
      simp [this, Enc.enc]
    | some x =>
      rw [Array.back?_eq_some_iff] at h
      obtain ⟨ys, hys⟩ := h
      simp [hys, Enc.enc]
  · have : ((get s).pop.toList.map Enc.enc) = ((get s).toList.map Enc.enc).dropLast := by
      simp [Array.toList_pop, List.map_dropLast]
    simpa [RepL.arrayWrite, this] using hr'

/-- `a.shift()`: the first element, `undefined` for an empty array, and the array without it. -/
theorem simE_shiftA {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (ha : ArrW Δ scs ae get set) :
    SimE Δ scs (.call (.member ae "shift") []) (fun s => (shiftA (get s)).map fun p => (p.1, set s p.2)) := by
  intro L E es s st a s' hr hm
  simp only [shiftA, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨m, hl, hd, -, -, hw⟩ := ha L E es s st hr
  have hr' := hw ((get s).extract 1 (get s).size) (by have := hd.length_le hr.world; simp at this ⊢; omega)
  refine evalExpr_call_shift hr.world hl hd ⟨?_, trivial, ?_⟩
  · have h0 : (get s)[0]? = (get s).toList.head? := by
      rw [← Array.getElem?_toList, List.head?_eq_getElem?]
    rw [h0]
    cases h : (get s).toList with
    | nil => simp [Enc.enc]
    | cons x xs => simp [Enc.enc]
  · have e1 : (((get s).extract 1 (get s).size).toList.map Enc.enc) = ((get s).toList.map Enc.enc).tail := by
      simp only [Array.toList_extract, List.extract, List.drop_one]
      rw [List.take_of_length_le (by simp), List.map_tail]
    rw [RepL.arrayWrite, e1] at hr'
    exact hr'

/-- A destructuring swap of two elements of an array, with keys that read only the environment
records and values without effects. -/
theorem eff_swapA {α : Type} [Prim α] {ae : Expr} {get : σ → Array α} {set : σ → Array α → σ}
    (ha : ArrW Δ scs ae get set)
    {k1E k2E v1E v2E : Expr} {fk1 fk2 : σ → Option Int} {fv1 fv2 : σ → Option α}
    (hk1 : SimPure Δ scs k1E fk1) (hk2 : SimPure Δ scs k2E fk2) (hv1 : SimPure Δ scs v1E fv1)
    (hv2 : SimPure Δ scs v2E fv2) (henv1 : envOnly k1E = true) (henv2 : envOnly k2E = true) :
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
  obtain ⟨ev1, -⟩ := hv1 L E es s st x1 hr hx1
  obtain ⟨ev2, -⟩ := hv2 L E es s st x2 hr hx2
  obtain ⟨m, hl, hd, hrealm, hstable, hw⟩ := ha L E es s st hr
  have hsize := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hb2' : k2.toNat < (get s).size := by simpa using hb2.2
  have hb2i : k2 < ((get s).size : Int) := by omega
  have hkey : ∀ k : Int, 0 ≤ k → Number.ofInt k = Number.ofNat k.toNat := fun k hk => by
    rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hk]
  refine total_swapA (realm := Δ.realm) (i1 := k1.toNat) (i2 := k2.toNat) hr.world hr.realmWorld hr.realm.kept hrealm hd
    hstable ev1 ev2 (Prim.valid _ _) (Prim.valid _ _) henv1 henv2 (by rw [ek1]; simp [Enc.enc, hkey k1 hb1.1])
    (by rw [ek2]; simp [Enc.enc, hkey k2 hb2.1]) (by simpa using hb1.2) (by simpa using hb2') (fun _ _ h => h)
    (fun v st' hw' henv' hes hos hobj hint hglob hd' hh' => ⟨set s (((get s).set! k1.toNat x1).set! k2.toNat x2),
      by simp [SM.step, hx1, hx2, hk1v, hk2v, upd, hb1, hb2i, hb2.1], L, ?_⟩)
  have hr' := hw (((get s).set! k1.toNat x1).set! k2.toNat x2) (by simp; omega)
  rw [map_enc_set, map_enc_set] at hr'
  refine hr'.extend hw' ⟨by simp [RepL.arrayWrite]; exact hos, hes, fun l hl => ?_, fun e he => ?_, hint, hglob⟩ hh'
  · simp only [RepL.arrayWrite, Array.size_set!] at hl
    by_cases hlm : l = m
    · subst hlm
      rw [show st'.obj? l = _ from hd']; simp [RepL.arrayWrite, State.obj?, hint, hd.lt]
    · rw [hobj l hl hlm]; simp [RepL.arrayWrite, Ne.symm hlm]
  · rw [henv' e]; rfl

end arrays

end JS.Shallow
