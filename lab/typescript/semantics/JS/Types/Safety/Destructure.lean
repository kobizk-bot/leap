import JS.Types.Safety.Spread

/-!
# Iterating typed sources of array patterns

An array pattern iterates its source one element at a time. For a source of an array, tuple or
string type, the element at each position has the type the pattern gives it there, the iterator
is done only past the elements the pattern may assume, and the rest has the rest type. Each step
changes only the iterator, allocated after the destructuring started and not typed, and adds a
result object.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

section steps

variable {W₀ W : StoreTy} {s₀ s : State} {env : EnvLoc} {sm : Summary} {inits : List String}

/-- A step of a built-in iterator allocated after `s₀`, which the store typing does not type,
keeps a step from `s₀`. -/
theorem Step.stepped (hs₀ : StoreOK W₀ s₀) (henv : ∃ e, s₀.env? env = some e)
    (hst : Step W₀ s₀ W s env sm inits) {it : Loc} {o₀ o res : Obj} (hit : s₀.objs.size ≤ it)
    (ho : s.obj? it = some o₀) (hw : W.objs it = none) (hk : KindGrows o₀.kind o.kind)
    (hlib : LibraryOK W s) (hne : s.intrinsics.objectPrototype ≠ it) (hwf : Logic.ObjWF s it o)
    (hres : Logic.ObjWF (Logic.stepped s it o res) s.objs.size res) (hresk : ∀ c, res.kind ≠ .closure c) :
    Step W₀ s₀ W (Logic.stepped s it o res) env sm inits := by
  have h₁ := Step.setObj_fresh hst hit ho hw hk hlib.toRealmOK hne hwf
  have hc : Logic.CellsWF (Logic.stepped s it o res) := cells_stepped hst.ok.cells hwf hres
  have hg : Grows ({ s with objs := s.objs.set! it o } : State) (Logic.stepped s it o res) := by
    simpa [Logic.stepped, Array.set!_eq_setIfInBounds] using Grows.push ({ s with objs := s.objs.set! it o } : State) res
  have hcl : ClosuresFrom ({ s with objs := s.objs.set! it o } : State) (Logic.stepped s it o res) := by
    simpa [Logic.stepped, Array.set!_eq_setIfInBounds] using
      ClosuresFrom.push ({ s with objs := s.objs.set! it o } : State) res hresk
  exact (Step.trans hs₀ henv h₁ (hg.step h₁.ok hc hcl env {} inits)).mono (fun _ h => by simpa using h)
    (fun h => by simpa using h) (fun _ h => h)

end steps

/-- The iterator `it` with the `next` method `nf` at position `i` of a source of type `src` under
`σ` that has at least `n` elements: an array iterator over an array or tuple object, or a string
iterator. -/
def SrcAt (W : StoreTy) (s : State) (it nf : Loc) (σ : List (String × Ty)) (src : Ty) (n i : Nat) : Prop :=
  s.intrinsics.objectPrototype < s.objs.size ∧ Logic.CellsWF s ∧
  ((∃ l o len w fo, s.obj? l = some o ∧ o.kind = .array len w ∧ l ≠ it ∧
      s.obj? it = some (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l i) ∧
      s.intrinsics.arrayIteratorPrototype < it ∧
      s.obj? nf = some fo ∧ fo.kind = .builtin "%ArrayIteratorPrototype%.next" ∧
      ((∃ t ro, src = .array t ro ∧ ArrayView W s l (t.subst σ) ∧ n ≤ len) ∨
       (∃ ts ro, src = .tuple ts ro ∧ ArrayView W s l ((Ty.ofMembers ts).subst σ) ∧ len = ts.length ∧
         ∀ j (hj : j < ts.length) v, o.props.lookup (.ofNat j) = some (.data v true true true) →
           ValueHasType W v ((ts[j]'hj).subst σ)))) ∨
   (∃ str pos fo, (src = .string ∨ ∃ x, src = .lit (.str x)) ∧
      s.obj? it = some (stringIterator s.intrinsics.stringIteratorPrototype str pos) ∧
      s.intrinsics.stringIteratorPrototype < it ∧
      s.obj? nf = some fo ∧ fo.kind = .builtin "%StringIteratorPrototype%.next"))

/-- The type of the element at position `i` of a source of type `src` with at least `n` elements. -/
def elemTy (σ : List (String × Ty)) (src : Ty) (n i : Nat) : Ty := ((src.elemAt n i).getD .never).subst σ

/-- The type of the elements of a source of type `src` from position `i` on. -/
def restTy (σ : List (String × Ty)) (src : Ty) (i : Nat) : Ty := ((src.restElem i).getD .never).subst σ

section src

variable {W : StoreTy} {s : State} {it nf : Loc} {σ : List (String × Ty)} {src : Ty} {n i : Nat}

theorem join_undefined {t : Ty} {v : Value} (h : ValueHasType W v (t.subst σ) ∨ v = .undefined) :
    ValueHasType W v ((Ty.join t .undefined).subst σ) :=
  ValueHasType.subst_join_iff.mpr (h.imp id fun h => by subst h; simp [ValueHasType])

/-- A step of the iterator: the element at `i`, of its type, with the iterator at `i + 1`; or
none, when every later position may be `undefined`. Only the iterator changes, and a result
object is added. -/
theorem SrcAt.step (h : SrcAt W s it nf σ src n i) (k : Nat) :
    (∃ x s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok (some x), s') ∧
      ValueHasType W x (elemTy σ src n i) ∧ ValueHasType W x (restTy σ src i) ∧ x.Valid s' ∧
      SrcAt W s' it nf σ src n (i + 1) ∧
      ∃ o₀ o res, s.obj? it = some o₀ ∧ KindGrows o₀.kind o.kind ∧ s' = Logic.stepped s it o res ∧
        Logic.ObjWF s it o ∧ Logic.ObjWF s' s.objs.size res ∧ ∀ c, res.kind ≠ .closure c) ∨
    (∃ s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok none, s') ∧
      (∀ j, i ≤ j → ValueHasType W .undefined (elemTy σ src n j)) ∧
      ∃ o₀ o res, s.obj? it = some o₀ ∧ KindGrows o₀.kind o.kind ∧ s' = Logic.stepped s it o res ∧
        Logic.ObjWF s it o ∧ Logic.ObjWF s' s.objs.size res ∧ ∀ c, res.kind ≠ .closure c) := by
  obtain ⟨hop, hc, hsrc⟩ := h
  have hresWF : ∀ (o' : Obj) (v : Value) (done : Bool), v.Valid s →
      Logic.ObjWF (Logic.stepped s it o' (Logic.iterResult s.intrinsics.objectPrototype v done)) s.objs.size
        (Logic.iterResult s.intrinsics.objectPrototype v done) := by
    intro o' v done hvv
    refine ⟨fun p hp => by cases hp; exact hop, fun kp hkp => ?_, trivial⟩
    simp only [Logic.iterResult, List.mem_cons, List.not_mem_nil, or_false] at hkp
    rcases hkp with rfl | rfl
    · exact Value.Valid.mono (by simp [Logic.stepped]) hvv
    · trivial
  have hresk : ∀ (v : Value) (done : Bool) c, (Logic.iterResult s.intrinsics.objectPrototype v done).kind ≠ .closure c :=
    fun _ _ _ h => by simp [Logic.iterResult] at h
  rcases hsrc with ⟨l, o, len, w, fo, ho, hk, hne, hit, haip, hfo, hfk, hview⟩ |
      ⟨str, pos, fo, hstr, hit, hsip, hfo, hfk⟩
  · have hitl := Logic.lt_of_obj? hit
    have hv : ArrayView W s l ((match src with | .array t _ => t | .tuple ts _ => Ty.ofMembers ts | _ => .never).subst σ) := by
      rcases hview with ⟨t, ro, rfl, hv, _⟩ | ⟨ts, ro, rfl, hv, _⟩ <;> exact hv
    have hiterWF : ∀ g, Logic.ObjWF s it
        { kind := .generator .arrayIterator g, proto := some s.intrinsics.arrayIteratorPrototype } :=
      fun g => ⟨fun p hp => by cases hp; exact haip, fun kp hkp => by simp at hkp, trivial⟩
    rcases run_iterStep_array hc hit hv ho hk hne hfo hfk k with ⟨v, hi, hrun, hvv, hvt, hlv, _⟩ | ⟨hi, hrun, _⟩
    · refine .inl ⟨v, _, hrun, ?_, ?_, Value.Valid.mono (by simp [Logic.stepped]) hvv, ?_, _, _, _, hit,
        .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)), rfl, hiterWF _, hresWF _ v false hvv, hresk v false⟩
      · rcases hview with ⟨t, ro, rfl, _, hn⟩ | ⟨ts, ro, rfl, _, hlen, hpos⟩
        · simp only [elemTy, Ty.elemAt, Option.getD_some]
          split
          · exact hvt
          · exact join_undefined (.inl hvt)
        · subst hlen
          simp only [elemTy, Ty.elemAt, Option.getD_some, List.getElem?_eq_getElem hi, Option.getD_some]
          exact hpos i hi v hlv
      · rcases hview with ⟨t, ro, rfl, _, hn⟩ | ⟨ts, ro, rfl, _, hlen, hpos⟩
        · exact hvt
        · subst hlen
          simp only [restTy, Ty.restElem, Option.getD_some]
          exact ValueHasType.subst_ofMembers_iff.mpr ⟨_, List.mem_drop_iff_getElem.mpr ⟨0, by simp; omega,
            by simp⟩, hpos i hi v hlv⟩
      · have hr := IterOnly.stepped (o := Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l (i + 1))
          (res := Logic.iterResult s.intrinsics.objectPrototype v false) hitl
          (fun _ h => by simp [Logic.arrayIterator] at h) (hresk v false)
        have hll := Logic.lt_of_obj? ho
        have hnfl := Logic.lt_of_obj? hfo
        have hnfit : nf ≠ it := by intro h; rw [h, hit] at hfo; cases hfo; simp [Logic.arrayIterator] at hfk
        refine ⟨Nat.lt_of_lt_of_le hop (by simp [Logic.stepped]), cells_stepped hc (hiterWF _) (hresWF _ v false hvv),
          .inl ⟨l, o, len, w, fo, by rw [hr.objs l hll hne]; exact ho, hk, hne,
            by rw [Logic.Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hitl],
            haip, by rw [hr.objs nf hnfl hnfit]; exact hfo, hfk, ?_⟩⟩
        rcases hview with ⟨t, ro, rfl, hv', hn⟩ | ⟨ts, ro, rfl, hv', hlen, hpos⟩
        · exact .inl ⟨t, ro, rfl, hv'.iterOnly hr hne, hn⟩
        · exact .inr ⟨ts, ro, rfl, hv'.iterOnly hr hne, hlen, hpos⟩
    · refine .inr ⟨_, hrun, fun j hj => ?_, _, _, _, hit, .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)), rfl, hiterWF _,
        hresWF _ .undefined true trivial, hresk .undefined true⟩
      rcases hview with ⟨t, ro, rfl, _, hn⟩ | ⟨ts, ro, rfl, _, hlen, _⟩
      · simp only [elemTy, Ty.elemAt, Option.getD_some, show ¬ j < n by omega, ↓reduceIte]
        exact join_undefined (.inr rfl)
      · subst hlen
        simp [elemTy, Ty.elemAt, show ts.length ≤ j by omega, ValueHasType]
  · have hitl := Logic.lt_of_obj? hit
    have hiterWF : ∀ g, Logic.ObjWF s it
        { kind := .generator .stringIterator g, proto := some s.intrinsics.stringIteratorPrototype } :=
      fun g => ⟨fun p hp => by cases hp; exact hsip, fun kp hkp => by simp at hkp, trivial⟩
    have hty : ∀ j, (src.elemAt n j).getD .never = Ty.join .string .undefined := by
      intro j; rcases hstr with rfl | ⟨x, rfl⟩ <;> rfl
    rcases run_iterStep_string hit hfo hfk k with ⟨_, hrun, _⟩ | ⟨_, hrun, _⟩
    · refine .inl ⟨_, _, hrun, ?_, ?_, trivial, ?_, _, _, _, hit, .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)), rfl, hiterWF _,
        hresWF _ _ false trivial, hresk _ false⟩
      · simp only [elemTy, hty]
        exact join_undefined (.inl (by simp [ValueHasType]))
      · rcases hstr with rfl | ⟨x, rfl⟩ <;> simp [restTy, Ty.restElem, ValueHasType]
      · have hnfl := Logic.lt_of_obj? hfo
        have hnfit : nf ≠ it := by intro h; rw [h, hit] at hfo; cases hfo; simp [stringIterator] at hfk
        have hr := IterOnly.stepped (o := stringIterator s.intrinsics.stringIteratorPrototype str
          (pos + Builtins.Iterator.codeUnitCount str pos))
          (res := Logic.iterResult s.intrinsics.objectPrototype
            (.string (str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos))) false) hitl
          (fun _ h => by simp [stringIterator] at h) (hresk _ false)
        exact ⟨Nat.lt_of_lt_of_le hop (by simp [Logic.stepped]), cells_stepped hc (hiterWF _) (hresWF _ _ false trivial),
          .inr ⟨str, _, fo, hstr, by rw [Logic.Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hitl]; rfl,
            hsip, by rw [hr.objs nf hnfl hnfit]; exact hfo, hfk⟩⟩
    · refine .inr ⟨_, hrun, fun j _ => ?_, _, _, _, hit, .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)), rfl, hiterWF _,
        hresWF _ .undefined true trivial, hresk .undefined true⟩
      simp only [elemTy, hty]
      exact join_undefined (.inr rfl)

/-- Skipping an element steps the iterator as reading it does, without the value. -/
theorem SrcAt.skip (h : SrcAt W s it nf σ src n i) (k : Nat) :
    ∃ x s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok x, s') ∧
      run (skipUnlessDone (callFunction (k + 1)) ⟨it, .object nf⟩ false) s = (.ok x.isNone, s') := by
  obtain ⟨_, hc, hsrc⟩ := h
  rcases hsrc with ⟨l, o, len, w, fo, ho, hk, hne, hit, _, hfo, hfk, hview⟩ | ⟨str, pos, fo, _, hit, _, hfo, hfk⟩
  · have hv : ArrayView W s l ((match src with | .array t _ => t | .tuple ts _ => Ty.ofMembers ts | _ => .never).subst σ) := by
      rcases hview with ⟨t, ro, rfl, hv, _⟩ | ⟨ts, ro, rfl, hv, _⟩ <;> exact hv
    rcases run_iterStep_array hc hit hv ho hk hne hfo hfk k with ⟨v, _, hrun, _, _, _, hstep⟩ | ⟨_, hrun, hstep⟩
    · exact ⟨_, _, hrun, by simp [skipUnlessDone, Logic.run_map, hstep]⟩
    · exact ⟨_, _, hrun, by simp [skipUnlessDone, Logic.run_map, hstep]⟩
  · rcases run_iterStep_string hit hfo hfk k with ⟨_, hrun, hstep⟩ | ⟨_, hrun, hstep⟩
    · exact ⟨_, _, hrun, by simp [skipUnlessDone, Logic.run_map, hstep]⟩
    · exact ⟨_, _, hrun, by simp [skipUnlessDone, Logic.run_map, hstep]⟩

theorem restTy_succ {v : Value} (h : ValueHasType W v (restTy σ src (i + 1))) : ValueHasType W v (restTy σ src i) := by
  cases src with
  | tuple ts ro =>
    simp only [restTy, Ty.restElem, Option.getD_some] at h ⊢
    obtain ⟨t, ht, hvt⟩ := ValueHasType.subst_ofMembers_iff.mp h
    refine ValueHasType.subst_ofMembers_iff.mpr ⟨t, ?_, hvt⟩
    rw [← List.drop_drop] at ht
    exact List.mem_of_mem_drop ht
  | lit l => cases l <;> simpa [restTy, Ty.restElem] using h
  | _ => simpa [restTy, Ty.restElem] using h

/-- The iterator's prototype has no `return` method: GetMethod finds `undefined`. -/
theorem SrcAt.getReturn (h : SrcAt W s it nf σ src n i) (hl : LibraryOK W s) (k : Nat) :
    run (getMethod (callFunction k) (.object it) (ofString "return")) s = (.ok .undefined, s) := by
  obtain ⟨_, hcells, hsrc⟩ := h
  obtain ⟨io, hio, hiop, hior⟩ := hl.iterProto
  obtain ⟨oo, hoo, hoop, _⟩ := hl.objectProto
  obtain ⟨oo', hoo', hres⟩ := hl.reserved
  rw [hoo] at hoo'
  cases hoo'
  have hret := hres "return" (by decide)
  have hP : ∃ P b g, s.obj? it = some { kind := .generator b g, proto := some P } ∧
      ∃ po, s.obj? P = some po ∧ po.proto = some s.intrinsics.iteratorPrototype ∧
        Logic.Lacks po (.ofString "return") := by
    rcases hsrc with ⟨_, _, _, _, _, _, _, _, hit, _⟩ | ⟨_, _, _, _, hit, _⟩
    · obtain ⟨ao, hao, haop, haor⟩ := hl.arrayIterProto
      exact ⟨_, _, _, hit, ao, hao, haop, haor⟩
    · obtain ⟨so, hso, hsop, hsor⟩ := hl.stringIterProto
      exact ⟨_, _, _, hit, so, hso, hsop, hsor⟩
  obtain ⟨P, b, g, hit, po, hpo, hpop, hpor⟩ := hP
  have hf : Logic.findPropertyP s it (PropertyKey.ofString "return") = some none := by
    rw [Logic.findPropertyP_proto hit rfl rfl rfl ((hcells.objs it _ hit).proto _ rfl),
      Logic.findPropertyP_proto hpo hpor.1 hpor.2 hpop ((hcells.objs _ po hpo).proto _ hpop),
      Logic.findPropertyP_proto hio hior.1 hior.2 hiop ((hcells.objs _ io hio).proto _ hiop)]
    exact Logic.findPropertyP_end hoo hret.1 hret.2 hoop
  have hf' : Logic.findPropertyP s it (.string (ofString "return")) = some none := hf
  simp [getMethod, getV, getPropOf, objGet, run_bind, Logic.run_findProperty hf', propertyValue]

theorem SrcAt.close (h : SrcAt W s it nf σ src n i) (hl : LibraryOK W s) (k : Nat) :
    run (iteratorClose (callFunction k) ⟨it, .object nf⟩) s = (.ok ⟨⟩, s) := by
  simp [iteratorClose, run_bind, h.getReturn hl k]

theorem SrcAt.closeThrow {α : Type} (h : SrcAt W s it nf σ src n i) (hl : LibraryOK W s) (k : Nat) (v : Value) :
    run (iteratorCloseThrow (α := α) (callFunction k) ⟨it, .object nf⟩ v) s = (.error (.throw v), s) := by
  simp [iteratorCloseThrow, run_bind, Logic.run_tryCatch, h.getReturn hl k, run_throw]

/-- The iteration is kept when the objects and the realm stay and the store typing grows. -/
theorem SrcAt.transfer {W' : StoreTy} {s' : State} (h : SrcAt W s it nf σ src n i) (hw : W ≼ W')
    (ho : s'.objs = s.objs) (hi : s'.intrinsics = s.intrinsics) (hc' : Logic.CellsWF s') :
    SrcAt W' s' it nf σ src n i := by
  have hobj : ∀ l, s'.obj? l = s.obj? l := fun l => by simp [State.obj?, ho]
  have hview : ∀ {l t}, ArrayView W s l t → ArrayView W' s' l t := by
    intro l t hv
    obtain ⟨o, len, w, hol, hk, hlen, hel, hp, hu, hr⟩ := hv.obj
    refine ⟨⟨o, len, w, by rw [hobj]; exact hol, hk, hlen, fun j hj => ?_, by rw [hi]; exact hp, hu,
      fun k p hkp => ?_⟩⟩
    · obtain ⟨v, hv, ht⟩ := hel j hj
      exact ⟨v, hv, ValueHasType.mono hw _ ht⟩
    · obtain ⟨hk', v, w', e, c, rfl, ht⟩ := hr k p hkp
      exact ⟨hk', v, w', e, c, rfl, ValueHasType.mono hw _ ht⟩
  obtain ⟨hop, -, hsrc⟩ := h
  refine ⟨by rw [hi, ho]; exact hop, hc', ?_⟩
  rcases hsrc with ⟨l, o, len, w, fo, hol, hk, hne, hit, haip, hfo, hfk, hv⟩ | ⟨str, pos, fo, hstr, hit, hsip, hfo, hfk⟩
  · refine .inl ⟨l, o, len, w, fo, by rw [hobj]; exact hol, hk, hne, by rw [hobj, hi]; exact hit, by rw [hi]; exact haip,
      by rw [hobj]; exact hfo, hfk, ?_⟩
    rcases hv with ⟨t, ro, rfl, hv, hn⟩ | ⟨ts, ro, rfl, hv, hlen, hpos⟩
    · exact .inl ⟨t, ro, rfl, hview hv, hn⟩
    · exact .inr ⟨ts, ro, rfl, hview hv, hlen, fun j hj v hv => ValueHasType.mono hw _ (hpos j hj v hv)⟩
  · exact .inr ⟨str, pos, fo, hstr, by rw [hobj, hi]; exact hit, by rw [hi]; exact hsip, by rw [hobj]; exact hfo, hfk⟩

end src

/-- Every array of `s` is an array of the same length in `s'`. -/
def ArraysKept (s s' : State) : Prop :=
  ∀ l len w, (s.obj? l).map (·.kind) = some (.array len w) → (s'.obj? l).map (·.kind) = some (.array len w)

theorem ArraysKept.trans {s₁ s₂ s₃ : State} (h₁ : ArraysKept s₁ s₂) (h₂ : ArraysKept s₂ s₃) : ArraysKept s₁ s₃ :=
  fun l len w h => h₂ l len w (h₁ l len w h)

theorem ArraysKept.stepped {s : State} {it : Loc} {o₀ o res : Obj} (ho : s.obj? it = some o₀)
    (hgen : ∀ len w, o₀.kind ≠ .array len w) : ArraysKept s (Logic.stepped s it o res) := by
  intro l len w hk
  have hl : l < s.objs.size := by
    cases hs : s.obj? l with
    | none => rw [hs] at hk; cases hk
    | some _ => exact Logic.lt_of_obj? hs
  have hne : l ≠ it := by
    rintro rfl
    rw [ho] at hk
    exact hgen len w (Option.some.inj hk)
  rw [Logic.Iterating.obj?_stepped (Logic.lt_of_obj? ho)]
  simp [Nat.ne_of_lt hl, hne, hk]

theorem ClosuresFrom.trans {s₁ s₂ s₃ : State} (h₁ : ClosuresFrom s₁ s₂) (h₂ : ClosuresFrom s₂ s₃) :
    ClosuresFrom s₁ s₃ := fun l o c ho hk =>
  let ⟨o', ho', hk'⟩ := h₂ l o c ho hk
  h₁ l o' c ho' hk'

theorem ClosuresFrom.refl (s : State) : ClosuresFrom s s := fun _ o _ h hk => ⟨o, h, hk⟩

theorem ClosuresFrom.stepped {s : State} {it : Loc} {o₀ o res : Obj} (ho : s.obj? it = some o₀)
    (hk : KindGrows o₀.kind o.kind) (hc₀ : ∀ c, o₀.kind ≠ .closure c) (hres : ∀ c, res.kind ≠ .closure c) :
    ClosuresFrom s (Logic.stepped s it o res) := by
  intro l o' c h hc
  rw [Logic.Iterating.obj?_stepped (Logic.lt_of_obj? ho)] at h
  split at h
  · cases h; exact absurd hc (hres c)
  · split at h
    · cases h
      rename_i hl
      subst hl
      rcases hk with he | ⟨_, _, _, _, he, _⟩ | ⟨_, _, _, _, he⟩ | ⟨_, hnc, _, _⟩
      · rw [he] at hc; exact absurd hc (hc₀ c)
      · rw [he] at hc; cases hc
      · rw [he] at hc; cases hc
      · exact absurd hc (hnc c)
    · exact ⟨o', h, hc⟩

/-- Evaluation from `s` to `s'` creates no closures and no environment records. -/
def NoNew (s s' : State) : Prop := ClosuresFrom s s' ∧ s'.envs.size = s.envs.size

theorem NoNew.refl (s : State) : NoNew s s := ⟨ClosuresFrom.refl s, rfl⟩

theorem NoNew.trans {s₁ s₂ s₃ : State} (h₁ : NoNew s₁ s₂) (h₂ : NoNew s₂ s₃) : NoNew s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem NoNew.push (s : State) (o : Obj) (hk : ∀ c, o.kind ≠ .closure c) : NoNew s { s with objs := s.objs.push o } :=
  ⟨ClosuresFrom.push s o hk, rfl⟩

theorem NoNew.write {s : State} {l : EnvLoc} {r : EnvRec} {x : String} {b : Binding} :
    NoNew s (Logic.writeBinding s l r x b) :=
  ⟨fun _ o _ h hk => ⟨o, h, hk⟩, by simp [Logic.writeBinding]⟩

section base

variable {W₀ W : StoreTy} {s₀ s : State} {env : EnvLoc} {sm : Summary} {inits : List String}
  {it nf : Loc} {σ : List (String × Ty)} {src : Ty} {n i : Nat}

/-- What destructuring keeps from its start `s₀`: a step to the current state, with the iterator
allocated after `s₀`, not typed, and existing. -/
structure Base (W₀ : StoreTy) (s₀ : State) (env : EnvLoc) (sm : Summary) (inits : List String)
    (it : Loc) (W : StoreTy) (s : State) : Prop where
  store : StoreOK W₀ s₀
  library : LibraryOK W₀ s₀
  henv : ∃ e, s₀.env? env = some e
  step : Step W₀ s₀ W s env sm inits
  fresh : s₀.objs.size ≤ it
  untyped : W.objs it = none
  lt : it < s.objs.size

theorem Base.lib (h : Base W₀ s₀ env sm inits it W s) : LibraryOK W s := h.library.step h.step

theorem Base.objProto (h : Base W₀ s₀ env sm inits it W s) : s.intrinsics.objectPrototype ≠ it := by
  obtain ⟨oo, hoo, _⟩ := h.library.objectProto
  have h1 := Logic.lt_of_obj? hoo
  have h2 := h.fresh
  have h3 := h.step.preserves.intrinsics
  intro he
  rw [h3] at he
  rw [he] at h1
  exact absurd h1 (Nat.not_lt.mpr h2)

theorem Base.stepped (h : Base W₀ s₀ env sm inits it W s) {o₀ o res : Obj} (ho : s.obj? it = some o₀)
    (hk : KindGrows o₀.kind o.kind) (hwf : Logic.ObjWF s it o)
    (hres : Logic.ObjWF (Logic.stepped s it o res) s.objs.size res) (hresk : ∀ c, res.kind ≠ .closure c) :
    Base W₀ s₀ env sm inits it W (Logic.stepped s it o res) :=
  { h with step := Step.stepped h.store h.henv h.step h.fresh ho h.untyped hk h.lib h.objProto hwf hres hresk
           lt := Nat.lt_of_lt_of_le h.lt (by simp [Logic.stepped]) }

/-- A step of the iterator from a base. -/
theorem SrcAt.stepBase (h : SrcAt W s it nf σ src n i) (hb : Base W₀ s₀ env sm inits it W s) (k : Nat) :
    (∃ x s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok (some x), s') ∧
      ValueHasType W x (elemTy σ src n i) ∧ ValueHasType W x (restTy σ src i) ∧ x.Valid s' ∧
      SrcAt W s' it nf σ src n (i + 1) ∧ Base W₀ s₀ env sm inits it W s' ∧ s'.envs = s.envs ∧
      s.objs.size ≤ s'.objs.size ∧ ArraysKept s s' ∧ ClosuresFrom s s') ∨
    (∃ s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok none, s') ∧
      (∀ j, i ≤ j → ValueHasType W .undefined (elemTy σ src n j)) ∧ Base W₀ s₀ env sm inits it W s' ∧
      s'.envs = s.envs ∧ s.objs.size ≤ s'.objs.size ∧ ArraysKept s s' ∧ ClosuresFrom s s') := by
  have hgen : ∀ {o₀ : Obj}, s.obj? it = some o₀ → ∀ len w, o₀.kind ≠ .array len w := by
    intro o₀ ho len w hk
    obtain ⟨_, _, hsrc⟩ := h
    rcases hsrc with ⟨_, _, _, _, _, _, _, _, hit, _⟩ | ⟨_, _, _, _, hit, _⟩ <;>
      · rw [hit] at ho; cases ho; simp [Logic.arrayIterator, stringIterator] at hk
  have hclo : ∀ {o₀ : Obj}, s.obj? it = some o₀ → ∀ c, o₀.kind ≠ .closure c := by
    intro o₀ ho c hk
    obtain ⟨_, _, hsrc⟩ := h
    rcases hsrc with ⟨_, _, _, _, _, _, _, _, hit, _⟩ | ⟨_, _, _, _, hit, _⟩ <;>
      · rw [hit] at ho; cases ho; simp [Logic.arrayIterator, stringIterator] at hk
  rcases h.step k with ⟨x, s', hrun, hx, hxr, hxv, h', o₀, o, res, ho, hk, rfl, hwf, hres, hresk⟩ |
      ⟨s', hrun, hu, o₀, o, res, ho, hk, rfl, hwf, hres, hresk⟩
  · exact .inl ⟨x, _, hrun, hx, hxr, hxv, h', hb.stepped ho hk hwf hres hresk, rfl, by simp [Logic.stepped],
      ArraysKept.stepped ho (hgen ho), ClosuresFrom.stepped ho hk (hclo ho) hresk⟩
  · exact .inr ⟨_, hrun, hu, hb.stepped ho hk hwf hres hresk, rfl, by simp [Logic.stepped],
      ArraysKept.stepped ho (hgen ho), ClosuresFrom.stepped ho hk (hclo ho) hresk⟩

/-- The iterator run to its end from a base: values of the rest type. -/
theorem SrcAt.toList (k : Nat) : ∀ (m : Nat) {s : State} {i : Nat}, SrcAt W s it nf σ src n i →
    Base W₀ s₀ env sm inits it W s →
    (run (iteratorToList m (callFunction (k + 1)) ⟨it, .object nf⟩) s).1 = .error .outOfFuel ∨
    ∃ vs s', run (iteratorToList m (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok vs, s') ∧
      (∀ v ∈ vs, ValueHasType W v (restTy σ src i) ∧ v.Valid s') ∧ Base W₀ s₀ env sm inits it W s' ∧
      s'.envs = s.envs ∧ s.objs.size ≤ s'.objs.size ∧ ArraysKept s s' ∧ ClosuresFrom s s'
  | 0, _, _, _, _ => .inl (by simp [iteratorToList, run_throw])
  | m + 1, s, i, h, hb => by
    rcases h.stepBase hb k with ⟨x, s₁, hrun, _, hxr, hxv, h₁, hb₁, he₁, hz₁, hk₁, hc₁⟩ |
        ⟨s₁, hrun, _, hb₁, he₁, hz₁, hk₁, hc₁⟩
    · rcases SrcAt.toList k m h₁ hb₁ with hf | ⟨vs, s', hrun', hvs, hb', he', hz', hk', hc'⟩
      · refine .inl ?_
        simp only [iteratorToList, run_bind, hrun]
        revert hf
        rcases run (iteratorToList m (callFunction (k + 1)) ⟨it, .object nf⟩) s₁ with ⟨r, s''⟩
        intro hf; simp only at hf; subst hf; rfl
      · refine .inr ⟨x :: vs, s', by simp [iteratorToList, run_bind, hrun, Logic.run_map, hrun'], fun v hv => ?_,
          hb', he'.trans he₁, Nat.le_trans hz₁ hz', hk₁.trans hk', hc₁.trans hc'⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨hxr, Value.Valid.mono hz' hxv⟩
        · exact ⟨restTy_succ (hvs v hv).1, (hvs v hv).2⟩
    · refine .inr ⟨[], s₁, ?_, fun _ h => absurd h List.not_mem_nil, hb₁, he₁, hz₁, hk₁, hc₁⟩
      simp [iteratorToList, run_bind, hrun, run_pure]

end base

section start

variable {W : StoreTy} {s : State}

/-- A value of a tuple type is an array object with the tuple's length whose elements have the
types of their positions. -/
theorem ValueHasType.tupleObj {σ : List (String × Ty)} {b : Value} {ts : List Ty} {ro : Bool}
    (hs : StoreOK W s) (hv : ValueHasType W b ((Ty.tuple ts ro).subst σ)) :
    ∃ l o w, b = .object l ∧ s.obj? l = some o ∧ o.kind = .array ts.length w ∧
      ∀ j (hj : j < ts.length) v, o.props.lookup (.ofNat j) = some (.data v true true true) →
        ValueHasType W v ((ts[j]'hj).subst σ) := by
  rw [Ty.subst_tuple] at hv
  obtain ⟨l, d, rfl, hd, hview⟩ := hv
  obtain ⟨o, ho, hok⟩ := hs.objs l d hd
  cases d with
  | tuple ds =>
    simp only [ObjTy.view, sub, Bool.and_eq_true, Bool.not_eq_true'] at hview
    obtain ⟨hlen, hsub⟩ := tupleSub_get hview.2
    obtain ⟨⟨hk, _, hel⟩, _⟩ := hok
    have hl : ds.length = ts.length := by simpa using hlen
    refine ⟨l, o, true, rfl, ho, by rw [hk, hl], fun j hj v hv => ?_⟩
    have hj' : j < ds.length := by omega
    obtain ⟨v', hv', ht⟩ := hel j hj'
    rw [hv] at hv'
    cases hv'
    have := hsub j hj' (by simpa using hj)
    simp only [List.getElem_map] at this
    exact ht.of_subtype this
  | array t' => simp [ObjTy.view, sub] at hview
  | record _ => simp [ObjTy.view, sub] at hview
  | function F | builtin _ F =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hok.1
    simp [ObjTy.view, sub] at hview
  | intrinsic _ =>
    rcases ObjTy.intrinsic_view_sub hview with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ <;> first | cases h | simp_all

/-- GetIterator of a value of a source type: a new iterator at the start of the source. -/
theorem SrcAt.start (hs : StoreOK W s) (hl : LibraryOK W s) {v : Value} {σ : List (String × Ty)} {src : Ty}
    {n : Nat} (hv : ValueHasType W v (src.subst σ)) (hr : src.restElem 0 ≠ none)
    (hn : ∀ t ro l o len w, src = .array t ro → v = .object l → s.obj? l = some o → o.kind = .array len w →
      n ≤ len) (k : Nat) :
    ∃ nf o, run (getIterator (callFunction (k + 1)) v) s =
        (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
      Logic.ObjWF s s.objs.size o ∧ SrcAt W { s with objs := s.objs.push o } s.objs.size nf σ src n 0 := by
  obtain ⟨oo, hoo, _⟩ := hl.objectProto
  have hop := Logic.lt_of_obj? hoo
  have arr : ∀ {l : Loc} {u : Ty}, ArrayView W s l u →
      ∃ nf o, run (getIterator (callFunction (k + 1)) (.object l)) s =
        (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
      Logic.ObjWF s s.objs.size o ∧ o = Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0 ∧
      ∃ ol len w fo, s.obj? l = some ol ∧ ol.kind = .array len w ∧
        s.intrinsics.arrayIteratorPrototype < s.objs.size ∧
        s.obj? nf = some fo ∧ fo.kind = .builtin "%ArrayIteratorPrototype%.next" := by
    intro l u hview
    obtain ⟨nf, hrun, ao, w, e, c, fo, hao, _, hfo, hfk⟩ := run_getIterator_array hs hl hview k
    obtain ⟨ol, len, w', hol, hk, _⟩ := hview.obj
    exact ⟨nf, _, hrun, fun _ h => by simp [Logic.arrayIterator] at h,
      ⟨fun p hp => by simp [Logic.arrayIterator] at hp; rw [← hp]; exact Logic.lt_of_obj? hao,
        fun _ h => by simp [Logic.arrayIterator] at h, trivial⟩, rfl, ol, len, w', fo, hol, hk, Logic.lt_of_obj? hao,
      hfo, hfk⟩
  have arrAt : ∀ {l : Loc} {u : Ty} (hview : ArrayView W s l u) {nf : Loc} {ol : Obj} {len : Nat} {w : Bool}
      {fo : Obj}, s.obj? l = some ol → ol.kind = .array len w →
      s.intrinsics.arrayIteratorPrototype < s.objs.size → s.obj? nf = some fo →
      fo.kind = .builtin "%ArrayIteratorPrototype%.next" →
      (ArrayView W { s with objs := s.objs.push (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) } l u →
        ((∃ t ro, src = .array t ro ∧ ArrayView W { s with objs := s.objs.push (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) } l (t.subst σ) ∧ n ≤ len) ∨
         (∃ ts ro, src = .tuple ts ro ∧ ArrayView W { s with objs := s.objs.push (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) } l ((Ty.ofMembers ts).subst σ) ∧ len = ts.length ∧
           ∀ j (hj : j < ts.length) v, ol.props.lookup (.ofNat j) = some (.data v true true true) →
             ValueHasType W v ((ts[j]'hj).subst σ)))) →
      SrcAt W { s with objs := s.objs.push (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) } s.objs.size nf σ src n 0 := by
    intro l u hview nf ol len w fo hol hk haip hfo hfk hcase
    have hll := Logic.lt_of_obj? hol
    have hr₁ : IterOnly s { s with objs := s.objs.push (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) } s.objs.size :=
      IterOnly.push (fun _ h => by simp [Logic.arrayIterator] at h) _
    have hnfl := Logic.lt_of_obj? hfo
    refine ⟨Nat.lt_of_lt_of_le hop (by simp), hs.cells.pushObj ⟨fun p hp => by simp [Logic.arrayIterator] at hp; rw [← hp]; exact haip,
      fun _ h => by simp [Logic.arrayIterator] at h, trivial⟩, .inl ⟨l, ol, len, w, fo,
        by rw [hr₁.objs l hll (Nat.ne_of_lt hll)]; exact hol, hk, Nat.ne_of_lt hll, by simp, by simp; exact haip,
        by rw [hr₁.objs nf hnfl (Nat.ne_of_lt hnfl)]; exact hfo, hfk, hcase (hview.iterOnly hr₁ (Nat.ne_of_lt hll))⟩⟩
  cases src with
  | array t ro =>
    obtain ⟨l, rfl, hview⟩ := hv.arrayView hs
    obtain ⟨nf, o, hrun, hk, hwf, rfl, ol, len, w, fo, hol, hok, haip, hfo, hfk⟩ := arr hview
    exact ⟨nf, _, hrun, hk, hwf, arrAt hview hol hok haip hfo hfk fun hv' =>
      .inl ⟨t, ro, rfl, hv', hn t ro l ol len w rfl rfl hol hok⟩⟩
  | tuple ts ro =>
    obtain ⟨l, rfl, hview⟩ := hv.tupleView hs
    obtain ⟨l', ol, w, he, hol, hok, hpos⟩ := hv.tupleObj hs
    cases he
    obtain ⟨nf, o, hrun, hk, hwf, rfl, ol', len, w', fo, hol', hok', haip, hfo, hfk⟩ := arr hview
    rw [hol] at hol'
    cases hol'
    rw [hok] at hok'
    cases hok'
    exact ⟨nf, _, hrun, hk, hwf, arrAt hview hol hok haip hfo hfk fun hv' => .inr ⟨ts, ro, rfl, hv', rfl, hpos⟩⟩
  | string =>
    obtain ⟨x, rfl⟩ : ∃ x, v = .string x := by simpa [ValueHasType] using hv
    obtain ⟨nf, hrun, so, w, e, c, fo, hso, _, hfo, hfk⟩ := run_getIterator_string hs hl x k
    have hsip := Logic.lt_of_obj? hso
    have hnfl := Logic.lt_of_obj? hfo
    exact ⟨nf, _, hrun, fun _ h => by simp [stringIterator] at h,
      ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip, fun _ h => by simp [stringIterator] at h,
        trivial⟩, Nat.lt_of_lt_of_le hop (by simp), hs.cells.pushObj ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip,
          fun _ h => by simp [stringIterator] at h, trivial⟩,
      .inr ⟨x, 0, fo, .inl rfl, by simp, by simp; exact hsip, by
        simp [State.obj?, Array.getElem?_push, Nat.ne_of_lt hnfl]; exact hfo, hfk⟩⟩
  | lit l =>
    cases l with
    | str y =>
      have hv' : v = .string y := by simpa [ValueHasType] using hv
      subst hv'
      obtain ⟨nf, hrun, so, w, e, c, fo, hso, _, hfo, hfk⟩ := run_getIterator_string hs hl y k
      have hsip := Logic.lt_of_obj? hso
      have hnfl := Logic.lt_of_obj? hfo
      exact ⟨nf, _, hrun, fun _ h => by simp [stringIterator] at h,
        ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip, fun _ h => by simp [stringIterator] at h,
          trivial⟩, Nat.lt_of_lt_of_le hop (by simp), hs.cells.pushObj ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip,
            fun _ h => by simp [stringIterator] at h, trivial⟩,
        .inr ⟨y, 0, fo, .inr ⟨y, rfl⟩, by simp, by simp; exact hsip, by
          simp [State.obj?, Array.getElem?_push, Nat.ne_of_lt hnfl]; exact hfo, hfk⟩⟩
    | _ => simp [Ty.restElem] at hr
  | _ => simp [Ty.restElem] at hr

/-- GetIterator of a value of a source type without fuel for the call of its `@@iterator`. -/
theorem run_getIterator_zero (hs : StoreOK W s) (hl : LibraryOK W s) {v : Value} {σ : List (String × Ty)}
    {src : Ty} (hv : ValueHasType W v (src.subst σ)) (hr : src.restElem 0 ≠ none) :
    run (getIterator (callFunction 0) v) s = (.error .outOfFuel, s) := by
  have arr : ∀ {l : Loc} {u : Ty}, ArrayView W s l u →
      run (getIterator (callFunction 0) (.object l)) s = (.error .outOfFuel, s) := by
    intro l u hv
    obtain ⟨o, len, w, ho, hk, hlen, _, hp, hu, _⟩ := hv.obj
    obtain ⟨ap, wv, ev, cv, vf, vfo, hap, hvp, hvu, hvfo, hvk, _⟩ := hl.arrayValues
    have hapl : s.intrinsics.arrayPrototype < l := (hs.cells.objs l o ho).proto _ hp
    have hown : o.ownProperty? (.ofWellKnown .iterator) = none := hv.symbol_none ho _
    have hfind : Logic.getPropP s l (.ofWellKnown .iterator) = some (.object vf) := by
      unfold Logic.getPropP
      rw [Logic.findPropertyP_proto ho hown (by simp [hu]) hp hapl, Logic.findPropertyP_own hap hvp]
      rfl
    simp [getIterator, run_bind, Logic.run_getMethod_builtin hfind hvfo hvk, getIteratorFromMethod, callValue,
      Logic.run_isCallable_builtin hvfo hvk, callFunction, run_throw]
  have str : ∀ x : JSString, run (getIterator (callFunction 0) (.string x)) s = (.error .outOfFuel, s) := by
    intro x
    obtain ⟨sp, wv, ev, cv, vf, vfo, hsp, hvp, hvu, hvfo, hvk, _⟩ := hl.stringIter
    have hfind : FindsProp s (.ofWellKnown .iterator) s.intrinsics.stringPrototype
        (some (.data (.object vf) wv ev cv)) := .own hsp hvp
    have hprim : primitiveOwnProperty? (.string x) (.ofWellKnown .iterator) = none := by
      simp [primitiveOwnProperty?, PropertyKey.ofWellKnown, PropertyKey.isArrayIndex?]
    simp [getIterator, getMethod, getV, getPropOf, findPrimitiveProperty?, hprim, primitivePrototype, run_bind,
      JS.intrinsics, run_findProperty hs hfind, propertyValue, Logic.run_isCallable_builtin hvfo hvk,
      getIteratorFromMethod, callValue, callFunction, run_throw]
  cases src with
  | array t ro => obtain ⟨l, rfl, hview⟩ := hv.arrayView hs; exact arr hview
  | tuple ts ro => obtain ⟨l, rfl, hview⟩ := hv.tupleView hs; exact arr hview
  | string =>
    obtain ⟨x, rfl⟩ : ∃ x, v = .string x := by simpa [ValueHasType] using hv
    exact str x
  | lit l =>
    cases l with
    | str y =>
      have hv' : v = .string y := by simpa [ValueHasType] using hv
      subst hv'
      exact str y
    | _ => simp [Ty.restElem] at hr
  | _ => simp [Ty.restElem] at hr

end start

/-! ## Iterators between evaluation -/

/-- The iterator `it`, with the `next` method `nf`, of a `for`-`of` loop or an array pattern over the
value `v` of type `src` under `σ`, which the store typing does not type: an array iterator over the array or tuple
`v`, or a string iterator over the string `v`. -/
def OfIter (W : StoreTy) (s : State) (it nf : Loc) (σ : List (String × Ty)) (src : Ty) (v : Value) : Prop :=
  s.intrinsics.objectPrototype < s.objs.size ∧ Logic.CellsWF s ∧ ValueHasType W v (src.subst σ) ∧
  W.objs it = none ∧ (∀ d, W.objs nf = some d → d.storage = false) ∧
  ((∃ l i fo, v = .object l ∧ l ≠ it ∧
      s.obj? it = some (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l i) ∧
      s.intrinsics.arrayIteratorPrototype < it ∧ s.obj? nf = some fo ∧
      fo.kind = .builtin "%ArrayIteratorPrototype%.next" ∧
      ((∃ t ro, src = .array t ro) ∨ (∃ ts ro, src = .tuple ts ro))) ∨
   (∃ str pos fo, v = .string str ∧ (src = .string ∨ ∃ x, src = .lit (.str x)) ∧
      s.obj? it = some (stringIterator s.intrinsics.stringIteratorPrototype str pos) ∧
      s.intrinsics.stringIteratorPrototype < it ∧ s.obj? nf = some fo ∧
      fo.kind = .builtin "%StringIteratorPrototype%.next"))

/-- A step of the iterator `it`: it changes, and a result object is added. -/
def IterStepped (s s' : State) (it : Loc) : Prop :=
  ∃ o₀ o res, s.obj? it = some o₀ ∧ KindGrows o₀.kind o.kind ∧ s' = Logic.stepped s it o res ∧
    Logic.ObjWF s it o ∧ Logic.ObjWF s' s.objs.size res ∧ ∀ c, res.kind ≠ .closure c

section iter

variable {W : StoreTy} {s : State} {it nf : Loc} {σ : List (String × Ty)} {src : Ty} {v : Value}

theorem OfIter.it_lt (h : OfIter W s it nf σ src v) : it < s.objs.size := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, hit, _⟩ | ⟨_, _, _, _, _, hit, _⟩⟩ := h <;> exact Logic.lt_of_obj? hit

/-- The iteration as the destructuring of an array pattern sees it. -/
theorem OfIter.srcAt (hs : StoreOK W s) (h : OfIter W s it nf σ src v) : ∃ i, SrcAt W s it nf σ src 0 i := by
  obtain ⟨hop, hc, hv, _, _, ⟨l, i, fo, rfl, hne, hit, haip, hfo, hfk, hsrc⟩ |
    ⟨str, pos, fo, rfl, hstr, hit, hsip, hfo, hfk⟩⟩ := h
  · rcases hsrc with ⟨t, ro, rfl⟩ | ⟨ts, ro, rfl⟩
    · obtain ⟨l', he, hview⟩ := hv.arrayView hs
      cases he
      obtain ⟨o, len, w, ho, hk, _⟩ := hview.obj
      exact ⟨i, hop, hc, .inl ⟨l, o, len, w, fo, ho, hk, hne, hit, haip, hfo, hfk,
        .inl ⟨t, ro, rfl, hview, Nat.zero_le _⟩⟩⟩
    · obtain ⟨l', he, hview⟩ := hv.tupleView hs
      cases he
      obtain ⟨l'', o, w, he', ho, hk, hpos⟩ := hv.tupleObj hs
      cases he'
      exact ⟨i, hop, hc, .inl ⟨l, o, ts.length, w, fo, ho, hk, hne, hit, haip, hfo, hfk,
        .inr ⟨ts, ro, rfl, hview, rfl, hpos⟩⟩⟩
  · exact ⟨pos, hop, hc, .inr ⟨str, pos, fo, hstr, hit, hsip, hfo, hfk⟩⟩

/-- Closing the iterator does nothing. -/
theorem OfIter.close (hs : StoreOK W s) (hl : LibraryOK W s) (h : OfIter W s it nf σ src v) (k : Nat) :
    run (iteratorClose (callFunction k) ⟨it, .object nf⟩) s = (.ok ⟨⟩, s) := by
  obtain ⟨i, hsrc⟩ := h.srcAt hs
  exact hsrc.close hl k

/-- Evaluation between steps of the iterator keeps it. -/
theorem OfIter.transfer {W' : StoreTy} {s' : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    (h : OfIter W s it nf σ src v) (hst : Step W s W' s' env sm inits) : OfIter W' s' it nf σ src v := by
  have hp := hst.preserves
  have hitl := h.it_lt
  obtain ⟨hop, _, hv, hW, hnf, hcase⟩ := h
  have keep : ∀ l o, s.obj? l = some o → (∀ d, W.objs l = some d → d.storage = false) → s'.obj? l = some o :=
    fun l o ho hd => (hp.objs l o ho).resolve_left fun ⟨d, hd', hs⟩ => by simp [hd d hd'] at hs
  have hkeepit : ∀ o, s.obj? it = some o → s'.obj? it = some o :=
    fun o ho => keep it o ho fun d h => by rw [hW] at h; cases h
  have hW' : W'.objs it = none := by
    cases h' : W'.objs it with
    | none => rfl
    | some d => exact absurd (hst.newObjs it d h' hW).1 (Nat.not_le.mpr hitl)
  have hnf' : ∀ fo, s.obj? nf = some fo → (∀ d, W'.objs nf = some d → d.storage = false) := by
    intro fo hfo d hd
    cases h0 : W.objs nf with
    | some d₀ =>
      have := hst.ext.1 nf d₀ h0
      rw [hd] at this; cases this
      exact hnf _ h0
    | none => exact absurd (hst.newObjs nf d hd h0).1 (Nat.not_le.mpr (Logic.lt_of_obj? hfo))
  refine ⟨by rw [hp.intrinsics]; exact Nat.lt_of_lt_of_le hop hp.objs_size, hst.ok.cells,
    ValueHasType.mono hst.ext _ hv, hW', ?_, ?_⟩
  · rcases hcase with ⟨_, _, fo, _, _, _, _, hfo, _⟩ | ⟨_, _, fo, _, _, _, _, hfo, _⟩ <;> exact hnf' fo hfo
  · rcases hcase with ⟨l, i, fo, hvl, hne, hit, haip, hfo, hfk, hsrc⟩ | ⟨str, pos, fo, hvs, hstr, hit, hsip, hfo, hfk⟩
    · exact .inl ⟨l, i, fo, hvl, hne, by rw [hp.intrinsics]; exact hkeepit _ hit, by rw [hp.intrinsics]; exact haip,
        keep nf fo hfo hnf, hfk, hsrc⟩
    · exact .inr ⟨str, pos, fo, hvs, hstr, by rw [hp.intrinsics]; exact hkeepit _ hit,
        by rw [hp.intrinsics]; exact hsip, keep nf fo hfo hnf, hfk⟩

theorem StoreOK.objs_size_none (hs : StoreOK W s) : W.objs s.objs.size = none := by
  cases h : W.objs s.objs.size with
  | none => rfl
  | some d =>
    obtain ⟨o, ho, _⟩ := hs.objs _ d h
    exact absurd (Logic.lt_of_obj? ho) (Nat.lt_irrefl _)

/-- GetIterator of a value of an iterable type: a new iterator of the loop. -/
theorem OfIter.start (hs : StoreOK W s) (hl : LibraryOK W s) (hv : ValueHasType W v (src.subst σ)) {u : Ty}
    (hu : src.iterElem = some u) (k : Nat) :
    ∃ nf o, run (getIterator (callFunction (k + 1)) v) s =
        (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
      Logic.ObjWF s s.objs.size o ∧ OfIter W { s with objs := s.objs.push o } s.objs.size nf σ src v := by
  obtain ⟨oo, hoo, _⟩ := hl.objectProto
  have hop := Logic.lt_of_obj? hoo
  have hW0 := hs.objs_size_none
  have hobj : ∀ (o : Obj) l, l < s.objs.size → ({ s with objs := s.objs.push o } : State).obj? l = s.obj? l := by
    intro o l hl; simp [State.obj?, Array.getElem?_push, Nat.ne_of_lt hl]
  have arr : ∀ {l : Loc} {t : Ty}, v = .object l → ArrayView W s l t →
      ((∃ t ro, src = .array t ro) ∨ (∃ ts ro, src = .tuple ts ro)) →
      ∃ nf o, run (getIterator (callFunction (k + 1)) v) s =
          (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
        Logic.ObjWF s s.objs.size o ∧ OfIter W { s with objs := s.objs.push o } s.objs.size nf σ src v := by
    intro l t hvl hview hsrc
    obtain ⟨nf, hrun, ao, w, e, c, fo, hao, hnp, hfo, hfk⟩ := run_getIterator_array hs hl hview k
    obtain ⟨ao', w', e', c', f, fo', hao', hnp', _, _, _, hfs⟩ := hl.arrayNext
    rw [hao] at hao'; cases hao'
    rw [hnp] at hnp'; cases hnp'
    obtain ⟨ol, len, wl, hol, _, _⟩ := hview.obj
    have hll := Logic.lt_of_obj? hol
    have haip := Logic.lt_of_obj? hao
    have hnfl := Logic.lt_of_obj? hfo
    have hwf : Logic.ObjWF s s.objs.size (Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l 0) :=
      ⟨fun p hp => by simp [Logic.arrayIterator] at hp; rw [← hp]; exact haip,
        fun _ h => by simp [Logic.arrayIterator] at h, trivial⟩
    subst hvl
    exact ⟨nf, _, hrun, fun _ h => by simp [Logic.arrayIterator] at h, hwf, Nat.lt_of_lt_of_le hop (by simp),
      hs.cells.pushObj ⟨fun p hp => by simp [Logic.arrayIterator] at hp; rw [← hp]; exact haip,
        fun _ h => by simp [Logic.arrayIterator] at h, trivial⟩, hv, hW0, hfs, .inl ⟨l, 0, fo, rfl, Nat.ne_of_lt hll, by simp, by simpa using haip,
        by rw [hobj _ _ hnfl]; exact hfo, hfk, hsrc⟩⟩
  have strs : ∀ {str : JSString}, v = .string str → (src = .string ∨ ∃ x, src = .lit (.str x)) →
      ∃ nf o, run (getIterator (callFunction (k + 1)) v) s =
          (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
        Logic.ObjWF s s.objs.size o ∧ OfIter W { s with objs := s.objs.push o } s.objs.size nf σ src v := by
    intro str hvs hstr
    subst hvs
    obtain ⟨nf, hrun, so, w, e, c, fo, hso, hnp, hfo, hfk⟩ := run_getIterator_string hs hl str k
    obtain ⟨so', w', e', c', f, fo', hso', hnp', _, _, _, hfs⟩ := hl.stringNext
    rw [hso] at hso'; cases hso'
    rw [hnp] at hnp'; cases hnp'
    have hsip := Logic.lt_of_obj? hso
    have hnfl := Logic.lt_of_obj? hfo
    have hwf : Logic.ObjWF s s.objs.size (stringIterator s.intrinsics.stringIteratorPrototype str 0) :=
      ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip, fun _ h => by simp [stringIterator] at h,
        trivial⟩
    exact ⟨nf, _, hrun, fun _ h => by simp [stringIterator] at h, hwf, Nat.lt_of_lt_of_le hop (by simp),
      hs.cells.pushObj ⟨fun p hp => by simp [stringIterator] at hp; rw [← hp]; exact hsip,
        fun _ h => by simp [stringIterator] at h, trivial⟩, hv, hW0, hfs, .inr ⟨str, 0, fo, rfl, hstr, by simp, by simpa using hsip,
        by rw [hobj _ _ hnfl]; exact hfo, hfk⟩⟩
  cases src with
  | array t ro =>
    obtain ⟨l, rfl, hview⟩ := hv.arrayView hs
    exact arr rfl hview (.inl ⟨t, ro, rfl⟩)
  | tuple ts ro =>
    obtain ⟨l, rfl, hview⟩ := hv.tupleView hs
    exact arr rfl hview (.inr ⟨ts, ro, rfl⟩)
  | string =>
    obtain ⟨x, hx⟩ : ∃ x, v = .string x := by simpa [ValueHasType] using hv
    exact strs hx (.inl rfl)
  | lit l =>
    cases l with
    | str y => exact strs (by simpa [ValueHasType] using hv) (.inr ⟨y, rfl⟩)
    | _ => simp [Ty.iterElem] at hu
  | _ => simp [Ty.iterElem] at hu

/-- A step of the iterator: the next element, of the element type, with the iterator kept; or
none, when it is done. -/
theorem OfIter.step (hs : StoreOK W s) (h : OfIter W s it nf σ src v) {u : Ty} (hu : src.iterElem = some u)
    (k : Nat) :
    (∃ x s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok (some x), s') ∧
      ValueHasType W x (u.subst σ) ∧ x.Valid s' ∧ OfIter W s' it nf σ src v ∧ IterStepped s s' it) ∨
    (∃ s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok none, s') ∧
      IterStepped s s' it) := by
  obtain ⟨hop, hc, hv, hW, hnf, hcase⟩ := h
  have hresWF : ∀ (o' : Obj) (v : Value) (done : Bool), v.Valid s →
      Logic.ObjWF (Logic.stepped s it o' (Logic.iterResult s.intrinsics.objectPrototype v done)) s.objs.size
        (Logic.iterResult s.intrinsics.objectPrototype v done) := by
    intro o' v done hvv
    refine ⟨fun p hp => by cases hp; exact hop, fun kp hkp => ?_, trivial⟩
    simp only [Logic.iterResult, List.mem_cons, List.not_mem_nil, or_false] at hkp
    rcases hkp with rfl | rfl
    · exact Value.Valid.mono (by simp [Logic.stepped]) hvv
    · trivial
  have hresk : ∀ (v : Value) (done : Bool) c, (Logic.iterResult s.intrinsics.objectPrototype v done).kind ≠ .closure c :=
    fun _ _ _ h => by simp [Logic.iterResult] at h
  rcases hcase with ⟨l, i, fo, rfl, hne, hit, haip, hfo, hfk, hsrc⟩ | ⟨str, pos, fo, rfl, hstr, hit, hsip, hfo, hfk⟩
  · have hitl := Logic.lt_of_obj? hit
    have hview : ArrayView W s l (u.subst σ) := by
      rcases hsrc with ⟨t, ro, rfl⟩ | ⟨ts, ro, rfl⟩
      · simp only [Ty.iterElem, Option.some.injEq] at hu
        subst hu
        obtain ⟨l', he, hview⟩ := hv.arrayView hs
        cases he
        exact hview
      · simp only [Ty.iterElem, Option.some.injEq] at hu
        subst hu
        obtain ⟨l', he, hview⟩ := hv.tupleView hs
        cases he
        exact hview
    obtain ⟨o, len, w, ho, hk, _⟩ := hview.obj
    have hiterWF : ∀ g, Logic.ObjWF s it
        { kind := .generator .arrayIterator g, proto := some s.intrinsics.arrayIteratorPrototype } :=
      fun g => ⟨fun p hp => by cases hp; exact haip, fun kp hkp => by simp at hkp, trivial⟩
    rcases run_iterStep_array hc hit hview ho hk hne hfo hfk k with ⟨x, _, hrun, hxv, hxt, _⟩ | ⟨_, hrun, _⟩
    · have hr := IterOnly.stepped (o := Logic.arrayIterator s.intrinsics.arrayIteratorPrototype l (i + 1))
        (res := Logic.iterResult s.intrinsics.objectPrototype x false) hitl
        (fun _ h => by simp [Logic.arrayIterator] at h) (hresk x false)
      have hnfl := Logic.lt_of_obj? hfo
      have hnfit : nf ≠ it := by intro h; rw [h, hit] at hfo; cases hfo; simp [Logic.arrayIterator] at hfk
      refine .inl ⟨x, _, hrun, hxt, Value.Valid.mono (by simp [Logic.stepped]) hxv,
        ⟨Nat.lt_of_lt_of_le hop (by simp [Logic.stepped]), cells_stepped hc (hiterWF _) (hresWF _ x false hxv), hv,
          hW, hnf, .inl ⟨l, i + 1, fo, rfl, hne, by rw [Logic.Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hitl],
            haip, by rw [hr.objs nf hnfl hnfit]; exact hfo, hfk, hsrc⟩⟩,
        _, _, _, hit, .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)), rfl, hiterWF _, hresWF _ x false hxv, hresk x false⟩
    · exact .inr ⟨_, hrun, _, _, _, hit, .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)), rfl, hiterWF _,
        hresWF _ .undefined true trivial, hresk .undefined true⟩
  · have hitl := Logic.lt_of_obj? hit
    have hiterWF : ∀ g, Logic.ObjWF s it
        { kind := .generator .stringIterator g, proto := some s.intrinsics.stringIteratorPrototype } :=
      fun g => ⟨fun p hp => by cases hp; exact hsip, fun kp hkp => by simp at hkp, trivial⟩
    have hu' : u = .string := by rcases hstr with rfl | ⟨x, rfl⟩ <;> simpa [Ty.iterElem, eq_comm] using hu
    subst hu'
    rcases run_iterStep_string hit hfo hfk k with ⟨_, hrun, _⟩ | ⟨_, hrun, _⟩
    · have hnfl := Logic.lt_of_obj? hfo
      have hnfit : nf ≠ it := by intro h; rw [h, hit] at hfo; cases hfo; simp [stringIterator] at hfk
      have hr := IterOnly.stepped (o := stringIterator s.intrinsics.stringIteratorPrototype str
        (pos + Builtins.Iterator.codeUnitCount str pos))
        (res := Logic.iterResult s.intrinsics.objectPrototype
          (.string (str.substring pos (pos + Builtins.Iterator.codeUnitCount str pos))) false) hitl
        (fun _ h => by simp [stringIterator] at h) (hresk _ false)
      refine .inl ⟨_, _, hrun, by simp [ValueHasType], trivial,
        ⟨Nat.lt_of_lt_of_le hop (by simp [Logic.stepped]), cells_stepped hc (hiterWF _) (hresWF _ _ false trivial),
          hv, hW, hnf, .inr ⟨str, _, fo, rfl, hstr, by rw [Logic.Iterating.obj?_stepped hitl]; simp [Nat.ne_of_lt hitl]; rfl,
            hsip, by rw [hr.objs nf hnfl hnfit]; exact hfo, hfk⟩⟩,
        _, _, _, hit, .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)), rfl, hiterWF _, hresWF _ _ false trivial, hresk _ false⟩
    · exact .inr ⟨_, hrun, _, _, _, hit, .inr (.inr (.inl ⟨_, _, _, rfl, rfl⟩)), rfl, hiterWF _,
        hresWF _ .undefined true trivial, hresk .undefined true⟩

/-- With no fuel for the call of `next`, the step runs out of fuel. -/
theorem OfIter.step_zero (h : OfIter W s it nf σ src v) :
    run (iteratorStepValue (callFunction 0) ⟨it, .object nf⟩) s = (.error .outOfFuel, s) := by
  obtain ⟨_, _, _, _, _, ⟨_, _, fo, _, _, _, _, hfo, hfk, _⟩ | ⟨_, _, fo, _, _, _, _, hfo, hfk⟩⟩ := h <;>
    simp [iteratorStepValue, iteratorStep, run_bind, callValue, Logic.run_isCallable_builtin hfo hfk,
      callFunction, run_throw]

theorem OfIter.skip_zero (h : OfIter W s it nf σ src v) :
    run (iteratorStep (callFunction 0) ⟨it, .object nf⟩) s = (.error .outOfFuel, s) := by
  obtain ⟨_, _, _, _, _, ⟨_, _, fo, _, _, _, _, hfo, hfk, _⟩ | ⟨_, _, fo, _, _, _, _, hfo, hfk⟩⟩ := h <;>
    simp [iteratorStep, run_bind, callValue, Logic.run_isCallable_builtin hfo hfk, callFunction, run_throw]

/-- An operation whose outcomes, from a state where the iterator is the loop's, are typed: closing
the iterator when it throws keeps them. -/
theorem Out.closeAbrupt {α : Type} {env : EnvLoc} {sm : Summary} {R : StoreTy → α → State → Prop}
    {x : M α} {s₁ : State} {k : Nat} (h : OfIter W s it nf σ src v) (hl : LibraryOK W s)
    (ho : Out W s env sm [] R (run x s₁)) :
    Out W s env sm [] R (run (closeIfAbrupt (callFunction k) ⟨it, .object nf⟩ x) s₁) := by
  unfold JS.closeIfAbrupt
  rw [Logic.run_tryCatch]
  generalize run x s₁ = o at ho ⊢
  rcases o with ⟨res, s'⟩
  rcases res with e | a
  · cases e with
    | throw v' =>
      obtain ⟨W', hst, hvv⟩ := ho
      obtain ⟨i, hsrc⟩ := (h.transfer hst).srcAt hst.ok
      dsimp only
      rw [hsrc.closeThrow (hl.step hst) k v']
      exact ⟨W', hst, hvv⟩
    | outOfFuel => dsimp only; rw [run_throw]; trivial
    | limit _ => dsimp only; rw [run_throw]; trivial
    | unsupported _ => dsimp only; rw [run_throw]; exact ho
  · exact ho

end iter

/-! ## The iterator of an array pattern -/

/-- The iterator `it` of an array pattern over the value `v` of the source type `src`, with at
least `n` elements, at position `i`: as a loop sees it, which evaluation between steps keeps, and
as the pattern sees it. -/
def PatAt (W : StoreTy) (s : State) (it nf : Loc) (σ : List (String × Ty)) (src : Ty) (v : Value) (n i : Nat) :
    Prop :=
  OfIter W s it nf σ src v ∧ SrcAt W s it nf σ src n i

section pat

variable {W : StoreTy} {s : State} {it nf : Loc} {σ : List (String × Ty)} {src : Ty} {v : Value} {n i : Nat}

theorem Ty.iterElem_of_restElem {t : Ty} (h : t.restElem 0 ≠ none) : ∃ u, t.iterElem = some u := by
  cases t with
  | array => exact ⟨_, rfl⟩
  | tuple => exact ⟨_, rfl⟩
  | string => exact ⟨_, rfl⟩
  | lit l => cases l with
    | str => exact ⟨_, rfl⟩
    | _ => simp [Ty.restElem] at h
  | _ => simp [Ty.restElem] at h

/-- GetIterator of a value of a source type: a new iterator at the start. -/
theorem PatAt.start (hs : StoreOK W s) (hl : LibraryOK W s) (hv : ValueHasType W v (src.subst σ))
    (hr : src.restElem 0 ≠ none)
    (hn : ∀ t ro l o len w, src = .array t ro → v = .object l → s.obj? l = some o → o.kind = .array len w →
      n ≤ len) (k : Nat) :
    ∃ nf o, run (getIterator (callFunction (k + 1)) v) s =
        (.ok ⟨s.objs.size, .object nf⟩, { s with objs := s.objs.push o }) ∧ (∀ c, o.kind ≠ .closure c) ∧
      Logic.ObjWF s s.objs.size o ∧ PatAt W { s with objs := s.objs.push o } s.objs.size nf σ src v n 0 := by
  obtain ⟨nf, o, hrun, hk, hwf, hsrc⟩ := SrcAt.start hs hl hv hr hn k
  obtain ⟨u, hu⟩ := Ty.iterElem_of_restElem hr
  obtain ⟨nf', o', hrun', _, _, hof⟩ := OfIter.start hs hl hv hu k
  rw [hrun] at hrun'
  simp only [Prod.mk.injEq, Except.ok.injEq, IteratorRecord.mk.injEq, Value.object.injEq, true_and,
    State.mk.injEq] at hrun'
  obtain ⟨rfl, hpush⟩ := hrun'
  have : o' = o := by
    have := congrArg (fun a : Array Obj => a[s.objs.size]?) hpush.1
    simpa using this.symm
  subst this
  exact ⟨nf, o', hrun, hk, hwf, hof, hsrc⟩

/-- Evaluation between steps keeps the iterator where it is, the source no shorter. -/
theorem PatAt.after {W' : StoreTy} {s' : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    (h : PatAt W s it nf σ src v n i) (hst : Step W s W' s' env sm inits) : PatAt W' s' it nf σ src v n i := by
  obtain ⟨ho, hsrc⟩ := h
  have ho' := ho.transfer hst
  refine ⟨ho', ?_⟩
  have hp := hst.preserves
  obtain ⟨hop', hc', hv', _, _, hcase'⟩ := ho'
  obtain ⟨_, _, _, hW, hnf, _⟩ := ho
  obtain ⟨_, _, hs⟩ := hsrc
  have keep : ∀ l o, s.obj? l = some o → (∀ d, W.objs l = some d → d.storage = false) → s'.obj? l = some o :=
    fun l o ho hd => (hp.objs l o ho).resolve_left fun ⟨d, hd', hs⟩ => by simp [hd d hd'] at hs
  have keepit : ∀ o, s.obj? it = some o → s'.obj? it = some o :=
    fun o ho => keep it o ho fun d h => by rw [hW] at h; cases h
  refine ⟨hop', hc', ?_⟩
  rcases hs with ⟨l, o, len, w, fo, hol, hk, hne, hit, haip, hfo, hfk, hview⟩ |
      ⟨str, pos, fo, hstr, hit, hsip, hfo, hfk⟩
  · have hit' := keepit _ hit
    have hvl : v = .object l := by
      rcases hcase' with ⟨l', i', _, rfl, _, hit'', _⟩ | ⟨_, _, _, _, _, hit'', _⟩
      · rw [hit', hp.intrinsics] at hit''
        simp [Logic.arrayIterator] at hit''
        rw [hit''.1]
      · rw [hit', hp.intrinsics] at hit''
        simp [Logic.arrayIterator, stringIterator] at hit''
    subst hvl
    obtain ⟨len', w', hk', hlen⟩ := hp.lengths l len w (by simp [hol, hk])
    have hit₂ : s'.obj? it = some (Logic.arrayIterator s'.intrinsics.arrayIteratorPrototype l i) := by
      rw [hp.intrinsics]; exact hit'
    have haip' : s'.intrinsics.arrayIteratorPrototype < it := by rw [hp.intrinsics]; exact haip
    have hfo' := keep nf fo hfo hnf
    rcases hview with ⟨t, ro, rfl, _, hn⟩ | ⟨ts, ro, rfl, _, hlen₀, _⟩
    · obtain ⟨l₂, he, hview'⟩ := hv'.arrayView hst.ok
      cases he
      obtain ⟨o', len₂, w₂, hol', hk₂, _⟩ := hview'.obj
      rw [hol'] at hk'
      simp only [Option.map_some, Option.some.injEq, hk₂, ObjKind.array.injEq] at hk'
      exact .inl ⟨l, o', len₂, w₂, fo, hol', hk₂, hne, hit₂, haip', hfo', hfk,
        .inl ⟨t, ro, rfl, hview', by omega⟩⟩
    · obtain ⟨l₂, he, hview'⟩ := hv'.tupleView hst.ok
      cases he
      obtain ⟨l₃, o', w₂, he, hol', hk₂, hpos⟩ := hv'.tupleObj hst.ok
      cases he
      exact .inl ⟨l, o', ts.length, w₂, fo, hol', hk₂, hne, hit₂, haip', hfo', hfk,
        .inr ⟨ts, ro, rfl, hview', rfl, hpos⟩⟩
  · exact .inr ⟨str, pos, fo, hstr, by rw [hp.intrinsics]; exact keepit _ hit, by rw [hp.intrinsics]; exact hsip,
      keep nf fo hfo hnf, hfk⟩

theorem OfIter.iterElem (h : OfIter W s it nf σ src v) : ∃ u, src.iterElem = some u := by
  obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, hs⟩ | ⟨_, _, _, _, hs, _⟩⟩ := h
  · rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨_, rfl⟩
  · rcases hs with rfl | ⟨_, rfl⟩ <;> exact ⟨_, rfl⟩

/-- A step of the iterator from a base. -/
theorem PatAt.stepBase {W₀ : StoreTy} {s₀ : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    (h : PatAt W s it nf σ src v n i) (hb : Base W₀ s₀ env sm inits it W s) (k : Nat) :
    (∃ x s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok (some x), s') ∧
      ValueHasType W x (elemTy σ src n i) ∧ x.Valid s' ∧ PatAt W s' it nf σ src v n (i + 1) ∧
      Base W₀ s₀ env sm inits it W s' ∧ s'.envs = s.envs ∧ ArraysKept s s' ∧ ClosuresFrom s s') ∨
    (∃ s', run (iteratorStepValue (callFunction (k + 1)) ⟨it, .object nf⟩) s = (.ok none, s') ∧
      (∀ j, i ≤ j → ValueHasType W .undefined (elemTy σ src n j)) ∧ Base W₀ s₀ env sm inits it W s' ∧
      s'.envs = s.envs ∧ ArraysKept s s' ∧ ClosuresFrom s s') := by
  obtain ⟨ho, hsrc⟩ := h
  obtain ⟨u, hu⟩ := ho.iterElem
  rcases hsrc.stepBase hb k with ⟨x, s', hrun, hx, _, hxv, hsrc', hb', he, _, hk⟩ |
      ⟨s', hrun, hu', hb', he, _, hk⟩
  · rcases ho.step hb.step.ok hu k with ⟨x', s'', hrun', _, _, ho', _⟩ | ⟨s'', hrun', _⟩
    · rw [hrun] at hrun'
      simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at hrun'
      obtain ⟨rfl, rfl⟩ := hrun'
      exact .inl ⟨x, s', hrun, hx, hxv, ⟨ho', hsrc'⟩, hb', he, hk⟩
    · rw [hrun] at hrun'; simp at hrun'
  · exact .inr ⟨s', hrun, hu', hb', he, hk⟩

end pat

section envs

variable {s s' : State} (he : s'.envs = s.envs)
include he

theorem env?_of_envs (e : EnvLoc) : s'.env? e = s.env? e := by simp [State.env?, he]

theorem Resolves.of_envs {env l : EnvLoc} {x : String} (h : Resolves s env x l) : Resolves s' env x l := by
  induction h with
  | here hr hx => exact .here (by rw [env?_of_envs he]; exact hr) hx
  | outer hr hx hu ho _ ih => exact .outer (by rw [env?_of_envs he]; exact hr) hx hu ho ih

theorem BindingAt.of_envs {env l : EnvLoc} {x : String} {b : Binding} (h : BindingAt s env x l b) :
    BindingAt s' env x l b := by
  obtain ⟨hr, e, hl, hb⟩ := h
  exact ⟨hr.of_envs he, e, by rw [env?_of_envs he]; exact hl, hb⟩

theorem ThisIs.of_envs {env : EnvLoc} {v : Value} (h : ThisIs s env v) : ThisIs s' env v := by
  induction h with
  | here hr ht hv => exact .here (by rw [env?_of_envs he]; exact hr) ht hv
  | outer hr ht ho _ ih => exact .outer (by rw [env?_of_envs he]; exact hr) ht ho ih

end envs

/-- The facts carry over to a state with the same environment records whose arrays keep their
lengths. -/
theorem FlowOK.of_envs {W : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Ψ : Flow}
    (h : FlowOK W s env Γ σ Ψ) (he : s'.envs = s.envs)
    (ho : ∀ l len w, (s.obj? l).map (·.kind) = some (.array len w) → (s'.obj? l).map (·.kind) = some (.array len w)) :
    FlowOK W s' env Γ σ Ψ := by
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hw hm => h.scope y l bs t (hr.of_envs he.symm) hw hm, h.types,
    fun i a hi => ?_, ?_⟩
  · obtain ⟨l, b, bs, hb, hw, hm, hmut, hval, rest⟩ := h.vars x vt hx
    exact ⟨l, b, bs, hb.of_envs he, hw, hm, hmut, fun v hv => hval v (bindingValue_of_envs he ▸ hv), rest⟩
  · obtain ⟨h1, h2, la, ba, loc, len, w, n, hb, hv, hk, hi', hn⟩ := h.bounds i a hi
    refine ⟨h1, h2, la, ba, loc, len, w, n, hb.of_envs he, bindingValue_of_envs he ▸ hv, ho _ _ _ hk, ?_, hn⟩
    cases i with
    | lit m => exact hi'
    | var y =>
      obtain ⟨l, b, v, hb', hbv, hr⟩ := hi'
      exact ⟨l, b, v, hb'.of_envs he, bindingValue_of_envs he ▸ hbv, hr⟩
  · obtain ⟨v, hv, ht⟩ := h.this
    exact ⟨v, hv.of_envs he, ht⟩

theorem FlowOK.stepped {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Ψ : Flow}
    {it : Loc} {o res : Obj} (h : FlowOK W s env Γ σ Ψ) (hit : it < s.objs.size)
    (hgen : ∀ len w, (s.obj? it).map (·.kind) ≠ some (.array len w)) :
    FlowOK W (Logic.stepped s it o res) env Γ σ Ψ := by
  refine h.of_envs rfl fun l len w hk => ?_
  have hl : l < s.objs.size := by
    cases hs : s.obj? l with
    | none => rw [hs] at hk; cases hk
    | some _ => exact Logic.lt_of_obj? hs
  have hne : l ≠ it := by rintro rfl; exact hgen len w hk
  show ((Logic.stepped s it o res).obj? l).map (·.kind) = _
  rw [Logic.Iterating.obj?_stepped hit]
  simp [Nat.ne_of_lt hl, hne, hk]

theorem run_closeUnlessDone_ok {α : Type} {call : CallFn} {r : IteratorRecord} {d : Bool} {x : M α} {a : α}
    {s s' : State} (h : run x s = (.ok a, s')) : run (closeUnlessDone call r d x) s = (.ok a, s') := by
  cases d <;> simp [closeUnlessDone, closeIfAbrupt, Logic.run_tryCatch, h]

theorem run_closeUnlessDone_fuel {α : Type} {call : CallFn} {r : IteratorRecord} {d : Bool} {x : M α}
    {s s' : State} (h : run x s = (.error .outOfFuel, s')) :
    run (closeUnlessDone call r d x) s = (.error .outOfFuel, s') := by
  cases d <;> simp [closeUnlessDone, closeIfAbrupt, Logic.run_tryCatch, h, run_throw]


/-! ## Outcomes from a base -/

section base

variable {W₀ W : StoreTy} {s₀ s : State} {env : EnvLoc} {sm : Summary} {inits : List String} {it : Loc}

/-- An outcome of destructuring from its start `s₀`. -/
def BOut {α : Type} (W₀ : StoreTy) (s₀ : State) (env : EnvLoc) (sm : Summary) (inits : List String) (it : Loc)
    (R : StoreTy → α → State → Prop) : Except Abort α × State → Prop
  | (.ok a, s') => ∃ W', Base W₀ s₀ env sm inits it W' s' ∧ R W' a s'
  | (.error (.throw v), s') => ∃ W', Base W₀ s₀ env sm inits it W' s' ∧ v.Valid s'
  | (.error .outOfFuel, _) => True
  | (.error (.limit _), _) => True
  | (.error (.unsupported _), _) => False

/-- A summary within another: what it assigns and whether it calls. -/
def Summary.Within (a b : Summary) : Prop := (∀ x ∈ a.assigned, x ∈ b.assigned) ∧ (a.calls = true → b.calls = true)

/-- A typed step from a base keeps it. -/
theorem Base.after {W' : StoreTy} {s' : State} {sm' : Summary} {inits' : List String}
    (hb : Base W₀ s₀ env sm inits it W s) (hst : Step W s W' s' env sm' inits') (hw : sm'.Within sm)
    (hi : ∀ x ∈ inits', x ∈ inits) : Base W₀ s₀ env sm inits it W' s' where
  store := hb.store
  library := hb.library
  henv := hb.henv
  step := (Step.trans hb.store hb.henv hb.step (hst.mono hw.1 hw.2 hi)).mono
    (fun _ h => by simp only [Summary.append_assigned, List.mem_append] at h; exact h.elim id id)
    (fun h => by simp only [Summary.append_calls, Bool.or_eq_true] at h; exact h.elim id id) (fun _ h => h)
  fresh := hb.fresh
  untyped := by
    cases h : W'.objs it with
    | none => rfl
    | some d => exact absurd (hst.newObjs it d h hb.untyped).1 (Nat.not_le.mpr hb.lt)
  lt := Nat.lt_of_lt_of_le hb.lt hst.preserves.objs_size

/-- A typed outcome from a state with a base is one from the base. -/
theorem Base.out {α : Type} {sm' : Summary} {inits' : List String} {R : StoreTy → α → State → Prop}
    {o : Except Abort α × State} (hb : Base W₀ s₀ env sm inits it W s) (h : Out W s env sm' inits' R o)
    (hw : sm'.Within sm) (hi : ∀ x ∈ inits', x ∈ inits) :
    BOut W₀ s₀ env sm inits it (fun W' a s' => Step W s W' s' env sm' inits' ∧ R W' a s') o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v => obtain ⟨W', hst, hv⟩ := h; exact ⟨W', hb.after hst hw hi, hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hR⟩ := h; exact ⟨W', hb.after hst hw hi, hst, hR⟩

theorem BOut.bind {α β : Type} {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop}
    {c : M α} {d : α → M β} (h₁ : BOut W₀ s₀ env sm inits it R₁ (run c s))
    (h₂ : ∀ W₁ a s₁, Base W₀ s₀ env sm inits it W₁ s₁ → R₁ W₁ a s₁ →
      BOut W₀ s₀ env sm inits it R (run (d a) s₁)) :
    BOut W₀ s₀ env sm inits it R (run (c >>= d) s) := by
  rw [run_bind]
  generalize run c s = o at h₁ ⊢
  rcases o with ⟨r, s₁⟩
  rcases r with e | a
  · cases e with
    | throw v => exact h₁
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h₁
  · obtain ⟨W₁, hb, hR⟩ := h₁; exact h₂ W₁ a s₁ hb hR

theorem BOut.mono {α : Type} {R R' : StoreTy → α → State → Prop} {o : Except Abort α × State}
    (h : BOut W₀ s₀ env sm inits it R o) (hR : ∀ W' a s', Base W₀ s₀ env sm inits it W' s' → R W' a s' → R' W' a s') :
    BOut W₀ s₀ env sm inits it R' o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v => exact h
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hb, hr⟩ := h; exact ⟨W', hb, hR W' a s' hb hr⟩

/-- An outcome from a base is a typed outcome from its start. -/
theorem BOut.out {α : Type} {R : StoreTy → α → State → Prop} {o : Except Abort α × State}
    (h : BOut W₀ s₀ env sm inits it R o) : Out W₀ s₀ env sm inits R o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e with
    | throw v => obtain ⟨W', hb, hv⟩ := h; exact ⟨W', hb.step, hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hb, hr⟩ := h; exact ⟨W', hb.step, hr⟩

end base

section close

variable {W₀ : StoreTy} {s₀ : State} {env : EnvLoc} {σ : List (String × Ty)} {sm : Summary}
  {inits : List String} {it nf : Loc} {src : Ty} {v₀ : Value} {n : Nat}

/-- An operation from a state with the iterator not done: closing the iterator when it throws
keeps its outcomes. -/
theorem BOut.closeAbrupt {α : Type} {W : StoreTy} {s : State} {sm' : Summary} {inits' : List String}
    {R : StoreTy → α → State → Prop} {x : M α} {i k : Nat} (hl : LibraryOK W s)
    (hpat : PatAt W s it nf σ src v₀ n i) (ho : Out W s env sm' inits' R (run x s))
    (h : BOut W₀ s₀ env sm inits it (fun W' a s' => Step W s W' s' env sm' inits' ∧ R W' a s') (run x s)) :
    BOut W₀ s₀ env sm inits it (fun W' a s' => Step W s W' s' env sm' inits' ∧ R W' a s')
      (run (closeIfAbrupt (callFunction k) ⟨it, .object nf⟩ x) s) := by
  unfold JS.closeIfAbrupt
  rw [Logic.run_tryCatch]
  generalize run x s = o at ho h ⊢
  rcases o with ⟨res, s'⟩
  rcases res with e | a
  · cases e with
    | throw v' =>
      obtain ⟨W', hst, _⟩ := ho
      dsimp only
      rw [(hpat.after hst).2.closeThrow (hl.step hst) k v']
      exact h
    | outOfFuel => dsimp only; rw [run_throw]; trivial
    | limit _ => dsimp only; rw [run_throw]; trivial
    | unsupported _ => dsimp only; rw [run_throw]; exact h
  · exact h

end close

end JS.Types
