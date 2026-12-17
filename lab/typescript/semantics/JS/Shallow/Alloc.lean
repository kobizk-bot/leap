import JS.Shallow.Effects

/-!
# Objects

Expressions whose values are objects, `SimObj`: array literals with spread elements, slices,
record literals, literals of records, and calls of module functions returning objects. Each
evaluates without writing any existing object or record, to an object holding the shallow
contents that the evaluation allocated, or, for a call that returns one of its arguments, one of
a live variable. Declarations bind such objects to variables; `push` and field assignments
write the objects of variables the body owns.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section pureSyntax

/-- The expressions whose values `evalPure` and `evalP` compute alike. -/
def pureSyntax : Expr → Bool
  | .num _ | .str _ | .bool _ | .null | .undefined | .ident _ => true
  | .member o _ => pureSyntax o
  | .index o k => pureSyntax o && pureSyntax k
  | _ => false

theorem evalPure_eq_evalP {s : State} {env : EnvLoc} :
    (e : Expr) → pureSyntax e = true → evalPure s env e = evalP s env e
  | .num _, _ | .str _, _ | .bool _, _ | .null, _ | .undefined, _ | .ident _, _ => rfl
  | .member o _, h => by
    simp only [evalPure, evalP, evalPure_eq_evalP o (by simpa [pureSyntax] using h)]
  | .index o k, h => by
    simp only [pureSyntax, Bool.and_eq_true] at h
    simp only [evalPure, evalP, evalPure_eq_evalP o h.1, evalPure_eq_evalP k h.2]

end pureSyntax

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

theorem evalPureArgs_one {st : State} {E : EnvLoc} {e : Expr} {v : Value} (hp : pureSyntax e = true)
    (h : evalP st E e = some v) : evalPureArgs st E [.expr e] = some [v] := by
  simp [evalPureArgs, evalPure_eq_evalP e hp, h]

/-- Where an object value comes from: allocated after the state `st`, or, when `weak`, a live
variable's object that the body does not write. -/
def ObjFrom (Δ : Fn ν) (L : ν → Loc) (scs : List (Scope ν)) (s : σ) (st : State) (weak : Bool) (l : Loc) : Prop :=
  st.objs.size ≤ l ∨ (weak = true ∧ ∃ x, Live scs x ∧ (Vars.val s x).isObj = true ∧ x ∉ Δ.writable ∧
    x ∉ Δ.frozenVars ∧ L x = l)

/-- An object-valued expression: it evaluates to an object holding the shallow value, in a later
world that keeps every cell of the state. -/
def SimObj {α : Type} [Shape α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → Option α) (weak : Bool) :
    Prop :=
  ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    Total (evalExpr · E e) ⟨fun v st' => World st' ∧ Extends st st' ∧ st'.host = st.host ∧ ∃ l, v = .object l ∧
      (Shape.toS a).Holds st' l ∧ ObjFrom Δ L scs s st weak l, fun _ _ => False⟩ st

omit [VarNames ν] in
theorem ObjFrom.extend {L : ν → Loc} {s : σ} {st st' : State} {weak : Bool} {l : Loc}
    (h : ObjFrom Δ L scs s st' weak l) (hle : st.objs.size ≤ st'.objs.size) : ObjFrom Δ L scs s st weak l := by
  rcases h with h | h
  · exact .inl (Nat.le_trans hle h)
  · exact .inr h

omit [VarNames ν] in
theorem ObjFrom.var {L : ν → Loc} {s : σ} {st : State} {x : ν} (hx : Live scs x) (ho : (Vars.val s x).isObj = true)
    (hw : x ∉ Δ.writable) (hfv : x ∉ Δ.frozenVars) : ObjFrom Δ L scs s st true (L x) :=
  .inr ⟨rfl, x, hx, ho, hw, hfv, rfl⟩

theorem ObjFrom.realm {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State} {weak : Bool} {l : Loc}
    (hr : RepL Δ L Es scs s st) (h : ObjFrom Δ L scs s st weak l) : Δ.realm.objs.size ≤ l := by
  rcases h with h | ⟨-, x, hx, ho, -, -, rfl⟩
  · exact Nat.le_trans hr.realm.objs_size h
  · exact (hr.objs x hx ho).2.1

theorem SimObj.weaken {α : Type} [Shape α] {e : Expr} {f : σ → Option α} {weak : Bool} (h : SimObj Δ scs e f weak) :
    SimObj Δ scs e f true := by
  intro L E es s st a hr ha
  refine Total.mono (h L E es s st a hr ha) (fun v st' ⟨hw, hx, hh', l, hv, hh, hf⟩ => ⟨hw, hx, hh', l, hv, hh, ?_⟩)
    (fun _ _ h => h)
  rcases hf with hf | ⟨-, hf⟩
  · exact .inl hf
  · exact .inr ⟨rfl, hf⟩

/-- `c ? t : e` with `c` without effects. -/
theorem simObj_cond {α : Type} [Shape α] {c t e : Expr} {fc : σ → Option Bool} {ft fe : σ → Option α} {weak : Bool}
    (hc : SimPure Δ scs c fc) (ht : SimObj Δ scs t ft weak) (he : SimObj Δ scs e fe weak) :
    SimObj Δ scs (.cond c t e) (fun s => (fc s).bind fun b => if b then ft s else fe s) weak := by
  intro L E es s st a hr hm
  simp only [Option.bind_eq_some_iff] at hm
  obtain ⟨b, hb, hm⟩ := hm
  have ec := (hc L E es s st b hr hb).1
  refine evalExpr_cond (Total.of_converges (evalP_converges c ec) ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hm
    simp only [Enc.enc, toBoolean]
    exact he L E es s st a hr hm
  · simp only [↓reduceIte] at hm
    simp only [Enc.enc, toBoolean]
    exact ht L E es s st a hr hm

/-! ## Array literals -/

/-- The elements of an array literal evaluate to the encodings of the shallow array, in a later
world that keeps every cell. -/
def SimElems {α : Type} [Prim α] (Δ : Fn ν) (scs : List (Scope ν)) (elems : List ArrayElem)
    (f : σ → Option (Array α)) : Prop :=
  ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    Total (evalElems · E elems) ⟨fun vals st' => World st' ∧ Extends st st' ∧ st'.host = st.host ∧
      vals = (a.toList.map Enc.enc).map some, fun _ _ => False⟩ st

theorem elems_nil {α : Type} [Prim α] : SimElems (α := α) Δ scs [] (fun (_ : σ) => some #[]) := by
  intro L E es s st a hr ha
  cases ha
  exact evalElems_nil ⟨hr.world, Extends.refl st, rfl, rfl⟩

/-- An element without effects. -/
theorem elems_expr {α : Type} [Prim α] {e : Expr} {fe : σ → Option α} {rest : List ArrayElem}
    {fr : σ → Option (Array α)} (he : SimPure Δ scs e fe) (hr : SimElems Δ scs rest fr) :
    SimElems Δ scs (.expr e :: rest) (fun s => (fe s).bind fun x => (fr s).map fun r => #[x] ++ r) := by
  intro L E es s st a hrep ha
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨x, hx, r, hrr, rfl⟩ := ha
  obtain ⟨ev, -⟩ := he L E es s st x hrep hx
  refine evalElems_expr (Total.of_converges (evalP_converges e ev) ?_)
  refine Total.mono (hr L E es s st r hrep hrr) (fun vals st' ⟨hw, hx', hh', hv⟩ => ⟨hw, hx', hh', ?_⟩) (fun _ _ h => h)
  rw [hv]; simp

/-- A spread element over an array variable. -/
theorem elems_spreadVar {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    {rest : List ArrayElem} {fr : σ → Option (Array α)} (hr : SimElems Δ scs rest fr) :
    SimElems Δ scs (.spread (.ident (VarNames.name sl.var)) :: rest)
      (fun s => (fr s).map fun r => get s ++ r) := by
  intro L E es s st a hrep ha
  simp only [Option.map_eq_some_iff] at ha
  obtain ⟨r, hrr, rfl⟩ := ha
  have hl := hrep.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hrep.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  refine evalElems_spread (Total.of_converges (evalP_converges (.ident _) (v := .object (L sl.var))
    (by simpa [evalP] using hl)) ⟨_, _, rfl, hrep.world, hd, fun st2 hw2 hx2 hh2 => ?_⟩)
  refine Total.mono (hr L E es s st2 r (hrep.extend hw2 hx2 hh2) hrr)
    (fun vals st' ⟨hw, hx', hh', hv⟩ => ⟨hw, hx2.trans hx', hh'.trans hh2, ?_⟩) (fun _ _ h => h)
  rw [hv]; simp

/-- A spread element over an object-valued expression. -/
theorem elems_spreadObj {α : Type} [Prim α] {e : Expr} {fe : σ → Option (Array α)} {weak : Bool}
    (he : SimObj Δ scs e fe weak) {rest : List ArrayElem} {fr : σ → Option (Array α)} (hr : SimElems Δ scs rest fr) :
    SimElems Δ scs (.spread e :: rest) (fun s => (fe s).bind fun x => (fr s).map fun r => x ++ r) := by
  intro L E es s st a hrep ha
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨x, hx, r, hrr, rfl⟩ := ha
  refine evalElems_spread (Total.mono (he L E es s st x hrep hx) (fun v st1 ⟨hw1, hx1, hh1, l, hv, hd, _⟩ =>
    ⟨l, _, hv, hw1, hd, fun st2 hw2 hx2 hh2 => ?_⟩) (fun _ _ h => h))
  refine Total.mono (hr L E es s st2 r ((hrep.extend hw1 hx1 hh1).extend hw2 hx2 hh2) hrr)
    (fun vals st' ⟨hw, hx', hh', hv'⟩ => ⟨hw, (hx1.trans hx2).trans hx', (hh'.trans hh2).trans hh1, ?_⟩) (fun _ _ h => h)
  rw [hv']; simp

/-- An array of at most `2^32 - 1` elements, the arrays JavaScript can allocate. -/
@[inline] def arrayOf {α : Type} (a : Array α) : Option (Array α) := if a.size ≤ 2^32 - 1 then some a else none

/-- An array literal allocates a new array. -/
theorem simObj_array {α : Type} [Prim α] {elems : List ArrayElem} {f : σ → Option (Array α)}
    (h : SimElems Δ scs elems f) :
    SimObj Δ scs (.array elems) (fun s => (f s).bind arrayOf) false := by
  intro L E es s st a hr ha
  obtain ⟨a', ha', hs⟩ := Option.bind_eq_some_iff.1 ha
  unfold arrayOf at hs
  split at hs <;> cases hs
  rename_i hsize
  refine evalExpr_array (Total.mono (h L E es s st a hr ha') (fun vals st1 ⟨hw1, hx1, hh1, hv⟩ => ?_) (fun _ _ h => h))
  subst hv
  refine ⟨by simpa using hsize, ?_⟩
  rw [literalArray_some]
  have hwf : ObjWF { st1 with objs := st1.objs.push (denseArray st1.intrinsics.arrayPrototype (a.toList.map Enc.enc)) }
      st1.objs.size (denseArray st1.intrinsics.arrayPrototype (a.toList.map Enc.enc)) :=
    ObjWF.denseArray hw1.arrayPrototype_lt (by simpa using hsize) fun w hw => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x _
  refine ⟨hw1.pushObj hwf, hx1.trans (Extends.pushObj _), hh1, st1.objs.size, rfl, ?_, .inl hx1.objs_size⟩
  show DenseArray _ _ _
  simp [DenseArray, State.obj?]

/-! ## Slices -/

/-- `a.slice(i)` and `a.slice(i, j)` at nonnegative integers. -/
@[inline] def sliceA {α : Type} (a : Array α) (i : Int) (j : Option Int) : Option (Array α) :=
  if 0 ≤ i ∧ i ≤ 2^53 ∧ (∀ k, j = some k → 0 ≤ k ∧ k ≤ 2^53) then
    some (a.extract i.toNat ((j.getD a.size).toNat)) else none

theorem extract_map {α β : Type} (g : α → β) (a : Array α) (i j : Nat) :
    (a.extract i j).toList.map g = ((a.toList.map g).drop (min i a.size)).take (min j a.size - min i a.size) := by
  rw [Array.toList_extract, List.extract_eq_take_drop, List.map_take, List.map_drop]
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map]
    simp only [List.length_take, List.length_drop, List.length_map, Array.length_toList] at h1
    congr 2; omega

/-- `x.slice(i)` or `x.slice(i, j)` of an array variable, with integer arguments whose values
`evalPure` computes. -/
theorem simObj_slice {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    {ie : Expr} {fi : σ → Option Int} (hi : SimPure Δ scs ie fi) (hpi : pureSyntax ie = true)
    {je : Option Expr} {fj : σ → Option (Option Int)}
    (hj : ∀ L E es s st b, RepL Δ L (E :: es) scs s st → fj s = some b →
      ∃ vs, evalPureArgs st E (je.toList.map .expr) = some vs ∧
        ∀ k, b = some k → vs = [.number (.ofInt k)] ∧ k.natAbs ≤ 2^53)
    (hjn : ∀ s b, fj s = some b → (b = none ↔ je = none)) :
    SimObj Δ scs (.call (.member (.ident (VarNames.name sl.var)) "slice") (.expr ie :: je.toList.map .expr))
      (fun s => (fi s).bind fun i => (fj s).bind fun j => sliceA (get s) i j) false := by
  intro L E es s st a hr ha
  simp only [Option.bind_eq_some_iff, sliceA] at ha
  obtain ⟨i, hiv, j, hjv, ha⟩ := ha
  split at ha <;> cases ha
  rename_i hb
  obtain ⟨hi0, hi53, hj0⟩ := hb
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  obtain ⟨ei, -⟩ := hi L E es s st i hr hiv
  obtain ⟨vs, hvs, hvsk⟩ := hj L E es s st j hr hjv
  have hkey : Number.ofInt i = Number.ofNat i.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hi0]
  have hlen := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hlen
  refine evalExpr_call_slice (a := i.toNat) (vs := .number (.ofNat i.toNat) :: vs)
    (stop := min (j.getD (get s).size).toNat ((get s).toList.map Enc.enc).length) hr.world
    (by simpa [evalPure] using hl) hd
    (by simp only [evalPureArgs, evalPure_eq_evalP ie hpi, ei, Enc.enc, hkey, Option.bind_some, hvs, Option.map_some])
    rfl (by omega) ?_ ?_
  · cases j with
    | none =>
      have : je = none := (hjn s none hjv).1 rfl
      subst this
      simp only [Option.toList, List.map_nil, evalPureArgs, Option.some.injEq] at hvs
      subst hvs
      left; simp [arg]
    | some k =>
      obtain ⟨rfl, hk⟩ := hvsk k rfl
      obtain ⟨hk0, -⟩ := hj0 k rfl
      right
      refine ⟨k.toNat, ?_, by omega, by simp⟩
      simp [arg, Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hk0]
  · have hw' := hr.world.pushObj (o := denseArray st.intrinsics.arrayPrototype
      ((((get s).toList.map Enc.enc).drop (min i.toNat ((get s).toList.map Enc.enc).length)).take
        (min (j.getD (get s).size).toNat ((get s).toList.map Enc.enc).length -
          min i.toNat ((get s).toList.map Enc.enc).length)))
      (ObjWF.denseArray hr.world.arrayPrototype_lt (by simp; omega) fun w hw => by
        obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take hw))
        exact Prim.valid x _)
    refine ⟨hw', Extends.pushObj _, rfl, st.objs.size, rfl, ?_, .inl (Nat.le_refl _)⟩
    show DenseArray _ _ _
    simp only [DenseArray, State.obj?, Array.getElem?_push_size, List.length_map, Array.length_toList]
    rw [extract_map]

/-! ## Record literals -/

/-! ### Later worlds -/

theorem getMemberP_extends {s s' : State} (hx : Extends s s') {b k v : Value} (h : getMemberP s b k = some v) :
    getMemberP s' b k = some v := by
  cases b with
  | object l =>
    simp only [getMemberP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨pk, hpk, hv⟩ := h
    exact ⟨pk, hpk, getPropP_kept hx.kept hv⟩
  | string t => exact h
  | _ => simp [getMemberP] at h

theorem mathBuiltin_of_spec {s : State} {env : EnvLoc} {m : String} {mo f : Loc} {fo : Obj}
    (hm : lookupVar s env "Math" = some (.object mo)) (hf : getPropP s mo (ofString m) = some (.object f))
    (hfo : s.obj? f = some fo) (hk : fo.kind = .builtin ("Math." ++ m)) :
    mathBuiltin s env m = some (mo, f) := by
  simp [mathBuiltin, hm, hf, hfo, hk]

theorem mathBuiltin_extends {s s' : State} (hx : Extends s s') {env : EnvLoc} {m : String} {r : Loc × Loc}
    (h : mathBuiltin s env m = some r) : mathBuiltin s' env m = some r := by
  obtain ⟨mo, f⟩ := r
  obtain ⟨hm, hf, fo, hfo, hk⟩ := mathBuiltin_spec h
  exact mathBuiltin_of_spec (lookupVar_extends hx hm) (getPropP_kept hx.kept hf)
    ((hx.obj _ (lt_of_obj? hfo)).trans hfo) hk

/-- An expression without effects has the same value in a later world that keeps every cell. -/
theorem evalP_extends {s s' : State} (hx : Extends s s') {env : EnvLoc} :
    (e : Expr) → {v : Value} → evalP s env e = some v → evalP s' env e = some v
  | .num _, _, h | .str _, _, h | .bool _, _, h | .null, _, h | .undefined, _, h => h
  | .ident x, _, h => lookupVar_extends hx h
  | .member obj name, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b, hb, hv⟩ := h
    exact ⟨b, evalP_extends hx obj hb, getMemberP_extends hx hv⟩
  | .index obj key, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b, hb, k, hk, hv⟩ := h
    exact ⟨b, evalP_extends hx obj hb, k, evalP_extends hx key hk, getMemberP_extends hx hv⟩
  | .unary op a, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, hx', hv⟩ := h
    exact ⟨x, evalP_extends hx a hx', hv⟩
  | .binary op l r, v, h => by
    simp only [evalP] at h ⊢
    split at h
    · cases h
    · rename_i hop
      simp only [hop, ↓reduceIte, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨x, h1, y, h2, hv⟩ := h
      exact ⟨x, evalP_extends hx l h1, y, evalP_extends hx r h2, hv⟩
  | .logical op l r, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨x, h1, hv⟩ := h
    refine ⟨x, evalP_extends hx l h1, ?_⟩
    cases op
    · by_cases hb : toBoolean x = true
      · simp only [hb, ↓reduceIte] at hv ⊢; exact evalP_extends hx r hv
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv ⊢; exact hv
    · by_cases hb : toBoolean x = true
      · simp only [hb, ↓reduceIte] at hv ⊢; exact hv
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv ⊢; exact evalP_extends hx r hv
    · cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
        first | exact evalP_extends hx r hv | exact hv
  | .cond t c a, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b, hb, hv⟩ := h
    refine ⟨b, evalP_extends hx t hb, ?_⟩
    by_cases hb' : toBoolean b = true
    · simp only [hb', ↓reduceIte] at hv ⊢; exact evalP_extends hx c hv
    · simp only [hb', Bool.false_eq_true, ↓reduceIte] at hv ⊢; exact evalP_extends hx a hv
  | .call c args, v, h => by
    unfold evalP at h ⊢
    split at h
    · simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨r, hb, x, hx', hv⟩ := h
      exact ⟨r, mathBuiltin_extends hx hb, x, evalP_extends hx _ hx', hv⟩
    · simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨r, hb, x, hx', y, hy, hv⟩ := h
      exact ⟨r, mathBuiltin_extends hx hb, x, evalP_extends hx _ hx', y, evalP_extends hx _ hy, hv⟩
    · cases h
  | .this, v, h => by simp only [evalP] at h ⊢; exact thisValueP_envs hx.env h
  | .template _ _, v, h | .array _, v, h | .object _, v, h | .function _, v, h
  | .class _ _, v, h | .assign _ _ _, v, h | .update _ _ _, v, h
  | .superMember _, v, h | .superIndex _, v, h | .optionalChain _ _, v, h
  | .new _ _, v, h | .superCall _, v, h | .seq _ _, v, h | .yield _, v, h | .yieldStar _, v, h
  | .await _, v, h => by simp [evalP] at h
termination_by e => sizeOf e

/-! ### Record literals -/

/-- The data properties of record fields with the given keys and values. -/
def dataFields (keys : List JSString) (vs : List Value) : Fields :=
  (keys.zip vs).map fun (k, v) => (.string k, .data v)

/-- Pure expressions with values `vs`. -/
def SimVals (Δ : Fn ν) (scs : List (Scope ν)) (exprs : List Expr) (f : σ → Option (List Value)) : Prop :=
  ∀ L E es s st vs, RepL Δ L (E :: es) scs s st → f s = some vs →
    exprs.map (evalP st E) = vs.map some ∧ ∀ v ∈ vs, ∀ l, v ≠ .object l

theorem vals_nil : SimVals (σ := σ) Δ scs [] (fun _ => some []) := by
  intro L E es s st vs hr hv; cases hv; exact ⟨rfl, by simp⟩

theorem vals_cons {α : Type} [Slotted α] {e : Expr} {fe : σ → Option α} {rest : List Expr}
    {fr : σ → Option (List Value)} (he : SimPure Δ scs e fe) (hr : SimVals Δ scs rest fr) :
    SimVals Δ scs (e :: rest) (fun s => (fe s).bind fun a => (fr s).map fun vs => Enc.enc a :: vs) := by
  intro L E es s st vs hrep hv
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
  obtain ⟨a, ha, vs', hvs, rfl⟩ := hv
  obtain ⟨h1, h2⟩ := hr L E es s st vs' hrep hvs
  refine ⟨by simp [(he L E es s st a hrep ha).1, h1], ?_⟩
  intro v hv l
  simp only [List.mem_cons] at hv
  rcases hv with rfl | hv
  · rw [← Slotted.enc_toS a l]
    intro e
    have := Slotted.scalar a
    cases h : Slotted.toS a <;> simp_all [SVal.enc, SVal.isObj]
  · exact h2 v hv l

theorem lookup_append_none {α β : Type} [BEq α] {xs ys : List (α × β)} {k : α}
    (h1 : xs.lookup k = none) (h2 : ys.lookup k = none) : (xs ++ ys).lookup k = none := by
  induction xs with
  | nil => exact h2
  | cons p xs ih =>
    cases hb : k == p.1
    · simp only [List.cons_append, List.lookup, hb] at h1 ⊢; exact ih h1
    · simp [List.lookup, hb] at h1

theorem total_recordParts {st₀ : State} {E : EnvLoc} {l : Loc} (hw₀ : World st₀) (hl : st₀.objs.size ≤ l) :
    ∀ (parts : List (JSString × Expr)) (vs : List Value) (done : Fields) (st : State),
      World st → Extends st₀ st → st.obj? l = some (recordObject st.intrinsics.objectPrototype done) →
      (∀ k ∈ parts.map Prod.fst, done.lookup (.string k) = none) → (parts.map Prod.fst).Nodup →
      (∀ k ∈ parts.map Prod.fst, k ≠ ofString "__proto__") →
      (∀ p ∈ parts, (∀ f, p.2 ≠ .function f) ∧ ∀ n c, p.2 ≠ .class n c) →
      (parts.map Prod.snd).map (evalP st₀ E) = vs.map some → (∀ v ∈ vs, ∀ m, v ≠ .object m) →
      Total (fun k => recordParts k E l parts) ⟨fun _ st' => World st' ∧ Extends st₀ st' ∧
        st'.objs.size = st.objs.size ∧ (∀ m, m ≠ l → st'.obj? m = st.obj? m) ∧ st'.intrinsics = st.intrinsics ∧
        st'.obj? l = some (recordObject st.intrinsics.objectPrototype (done ++ dataFields (parts.map Prod.fst) vs)) ∧
        st'.host = st.host, fun _ _ => False⟩ st
  | [], vs, done, st, hw, hx, ho, _, _, _, _, hv, _ => by
    cases vs with
    | nil => exact recordParts_nil ⟨hw, hx, rfl, fun _ _ => rfl, rfl, by simpa [dataFields] using ho, rfl⟩
    | cons => simp at hv
  | (k, e) :: rest, vs, done, st, hw, hx, ho, hfree, hnd, hproto, hfn, hv, hprim => by
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      simp only [List.map_cons, List.cons.injEq] at hv
      obtain ⟨hev, hvs⟩ := hv
      simp only [List.map_cons, List.mem_cons, forall_eq_or_imp, List.nodup_cons] at hfree hnd hproto
      obtain ⟨hfn1, hfn2⟩ := hfn (k, e) (by simp)
      refine recordParts_cons hproto.1 hfn1 hfn2 (Total.of_converges (evalP_converges e (evalP_extends hx e hev)) ?_)
      refine ⟨_, ho, rfl, rfl, rfl, by simpa [recordObject] using hfree.1, ?_⟩
      have hlt := lt_of_obj? ho
      have hvv : v.Valid st := by
        cases v with
        | object m => exact absurd rfl (hprim _ (by simp) m)
        | _ => trivial
      have hwf : ObjWF st l (recordObject st.intrinsics.objectPrototype (done ++ [(.string k, .data v)])) := by
        refine ObjWF.recordObject (by rw [hx.intrinsics]; exact Nat.lt_of_lt_of_le hw₀.objectPrototype_lt hl) fun kp hkp => ?_
        simp only [List.mem_append, List.mem_singleton] at hkp
        rcases hkp with hkp | rfl
        · exact (hw.cells.objs l _ ho).props kp hkp
        · exact hvv
      obtain ⟨hw', hx'⟩ := World.setObj hw₀ hx hw.cells hl hwf
      have ho' : ({ st with objs := st.objs.set! l (recordObject st.intrinsics.objectPrototype
          (done ++ [(.string k, .data v)])) } : State).obj? l = some (recordObject st.intrinsics.objectPrototype
          (done ++ [(.string k, .data v)])) := by simp [hlt]
      have hfree' : ∀ k' ∈ rest.map Prod.fst, (done ++ [(PropertyKey.string k, Property.data v)]).lookup (.string k') = none := by
        intro k' hk'
        refine lookup_append_none (hfree.2 k' hk') ?_
        have hne : k' ≠ k := fun e => hnd.1 (e ▸ hk')
        have hb : (PropertyKey.string k' == PropertyKey.string k) = false :=
          beq_false_of_ne fun e => hne (PropertyKey.string.inj e)
        simp only [List.lookup, hb]
      refine Total.mono (total_recordParts hw₀ hl rest vs _ _ hw' hx' ho' hfree' hnd.2 hproto.2
        (fun p hp => hfn p (by simp [hp])) hvs (fun w hw m => hprim w (by simp [hw]) m))
        (fun _ st'' ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, by simpa using h3, fun m hm => ?_, h5, ?_, h7⟩) (fun _ _ h => h)
      · rw [h4 m hm]; simp [Ne.symm hm]
      · rw [h6]; simp [dataFields]

/-- A record literal with fixed distinct keys and fields without effects allocates a new record. -/
theorem simObj_record {α : Type} [Record α] (keys : List JSString) {exprs : List Expr}
    {F : σ → Option (List Value)} (hF : SimVals Δ scs exprs F) {f : σ → Option α}
    (hf : ∀ s a, f s = some a → ∃ vs, F s = some vs ∧ Record.fields a = dataFields keys vs)
    (hlen : keys.length = exprs.length) (hnd : keys.Nodup) (hproto : ∀ k ∈ keys, k ≠ ofString "__proto__")
    (hfn : ∀ e ∈ exprs, (∀ fn, e ≠ .function fn) ∧ ∀ n c, e ≠ .class n c) :
    SimObj Δ scs (.object ((keys.zip exprs).map fun (key, e) => .init (.lit key) e)) f false := by
  intro L E es s st a hr ha
  obtain ⟨vs, hvs, hfa⟩ := hf s a ha
  obtain ⟨hev, hprim⟩ := hF L E es s st vs hr hvs
  refine evalExpr_record ?_
  have hwf : ObjWF { st with objs := st.objs.push (recordObject st.intrinsics.objectPrototype []) } st.objs.size
      (recordObject st.intrinsics.objectPrototype []) :=
    ObjWF.recordObject hr.world.objectPrototype_lt (by simp)
  have hw1 := hr.world.pushObj hwf
  have hzip1 : (keys.zip exprs).map Prod.fst = keys := by simp [List.map_fst_zip, hlen]
  have hzip2 : (keys.zip exprs).map Prod.snd = exprs := by simp [List.map_snd_zip, hlen]
  refine Total.mono (total_recordParts hr.world (Nat.le_refl _) (keys.zip exprs) vs [] _ hw1 (Extends.pushObj _)
    (by simp) (by simp) (by rw [hzip1]; exact hnd) (by rw [hzip1]; exact hproto)
    (fun p hp => hfn p.2 (by rw [← hzip2]; exact List.mem_map_of_mem hp)) (by rw [hzip2]; exact hev) hprim)
    (fun _ st' ⟨h1, h2, _, _, _, h6, h7⟩ => ⟨h1, h2, h7, st.objs.size, rfl, ?_, .inl (Nat.le_refl _)⟩) (fun _ _ h => h)
  show st'.obj? st.objs.size = some (recordObject st'.intrinsics.objectPrototype (Record.fields a))
  rw [h6, hfa, hzip1, h2.intrinsics]
  simp

/-! ## Declarations and returns of objects -/

section stmts

variable {ρ : Type} [Ret ρ]

theorem SVal.ok_of_obj {v : SVal} (h : v.isObj = true) (hni : ∀ fs, v ≠ .inst fs) : v.Ok := by
  cases v <;> simp_all [SVal.isObj, SVal.Ok]

/-- The locations `L` with `x` at `l`. -/
def updL [DecidableEq ν] (L : ν → Loc) (x : ν) (l : Loc) : ν → Loc := fun y => if y = x then l else L y

/-- `let x = e;` or `const x = e;` for an object variable of the innermost scope. -/
theorem sim_declObj {α : Type} [Shape α] [DecidableEq ν] {kind : DeclKind} (hk : kind ≠ .var) {sc : Scope ν}
    {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false) {e : Expr} {f : σ → Option α} {weak : Bool}
    (he : SimObj Δ (sc :: scs) e f weak) (hweak : weak = true → sl.var ∉ Δ.writable)
    (hpin : sl.var ∉ Δ.pins.map Prod.fst) (hfv : sl.var ∉ Δ.frozenVars)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = Shape.toS a)
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs) (.decl kind [(.ident (VarNames.name sl.var), some e)])
      (SM.step fun s => (f s).map (upd s)) (sc.initSlot sl.var :: scs) A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨a, ha, rfl⟩ := hs'
  have hm : (SM.step (ρ := ρ) fun s => (f s).map (upd s)) s = .ok () (upd s a) := by simp [SM.step, ha]
  rw [hm]
  refine evalStmt_labeled (evalLabeled_decl (evalDecls_cons hk ?_))
  refine Total.mono (evalNamed_expr hf hc (he L E es s st a hr ha)) (fun v st1 ⟨hw1, hx1, hh1, l, hv, hd, hfrom⟩ => ?_)
    (fun _ _ h => h)
  subst hv
  have hr1 := hr.extend hw1 hx1 hh1
  have hobj' : (Vars.val (upd s a) sl.var).isObj = true := by rw [hval]; exact Shape.obj a
  have hL' : ∀ y, y ≠ sl.var → updL L sl.var l y = L y := fun y hy => by simp [updL, hy]
  have hLx : updL L sl.var l sl.var = l := by simp [updL]
  have hst : Δ.s₀.objs.size ≤ st.objs.size := hr.keeps.objs_size
  have hprem : (Vars.val (upd s a) sl.var).isObj = true →
      (Vars.val (upd s a) sl.var).Holds st1 (updL L sl.var l sl.var) ∧
        Δ.realm.objs.size ≤ updL L sl.var l sl.var ∧
        (sl.var ∈ Δ.writable → Δ.s₀.objs.size ≤ updL L sl.var l sl.var ∨
          updL L sl.var l sl.var ∈ Δ.owned) ∧
        (sl.var ∉ Δ.frozenVars → Δ.s₀.objs.size ≤ updL L sl.var l sl.var ∨
          updL L sl.var l sl.var ∈ Δ.pins.map Prod.snd) ∧
        (∀ y, Live (sc :: scs) y → (Vars.val s y).isObj = true → (sl.var ∈ Δ.writable ∨ y ∈ Δ.writable) →
          L y ≠ updL L sl.var l sl.var) ∧
        (sl.var ∈ Δ.writable → ∀ p ∈ Δ.temps, updL L sl.var l sl.var ≠ p.1) ∧
        (∀ r, Δ.recv = some r → L r ≠ updL L sl.var l sl.var) ∧
        (∀ y, LiveR Δ (sc :: scs) y → updL L sl.var l sl.var ∉ (Vars.val s y).fieldLocs st1 (L y)) := by
    intro _
    rw [hLx, hval]
    rcases hfrom with hfr | ⟨hw, z, hz, hoz, hzw, hzfv, rfl⟩
    · refine ⟨hd, by have := hr.realm.objs_size; omega, fun _ => .inl (by omega), fun _ => .inl (by omega), ?_, ?_, ?_, ?_⟩
      · intro y hy hoy _ e
        exact absurd e (Nat.ne_of_lt (Nat.lt_of_lt_of_le ((hr.objs y hy hoy).1.lt hoy) hfr))
      · intro _ p hp e
        exact absurd e.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_of_obj? (hr.temps p hp).1) hfr))
      · intro r hrr e
        have := (hr.recv r hrr).2.2.2.1.lt (isObj_of_inst (hr.recv r hrr).2.1)
        lomega
      · intro y hy hm
        rw [hr.fieldLocs_eq hx1.obj hy] at hm
        have := hr.fieldLocs_lt hy hm
        lomega
    · obtain ⟨-, hrl, -, horig⟩ := hr1.objs z hz hoz
      refine ⟨hd, hrl, fun hx => absurd hx (hweak hw), fun _ => horig hzfv, ?_, fun hx => absurd hx (hweak hw),
        fun r hrr e => (hr1.recv r hrr).2.2.2.2.2.2.1 z hz hoz e.symm, fun y hy hm => ?_⟩
      · intro y hy hoy hwy
        rcases hwy with hwx | hwy
        · exact absurd hwx (hweak hw)
        · exact hr1.distinct y z hy hz hoy hoz (fun e => hzw (e ▸ hwy)) (.inl hwy)
      · exact (hr1.inner y hy _ hm).2.2.1 z (.inl hz) hoz rfl
  have hnest : (Vars.val (upd s a) sl.var).isObj = true →
      NestNew Δ L (sc :: scs) s st1 sl.var (Vars.val (upd s a) sl.var) (updL L sl.var l sl.var) := by
    intro _
    rw [NestNew, hval, Shape.flat, hLx]
    refine ⟨fun y hy hoy hwy hm => ?_, fun m hm => (by cases hm), fun _ => by simp, fun _ _ _ _ hm => (by cases hm)⟩
    rw [show (Vars.val s y).inner st1 (L y) = (Vars.val s y).inner st (L y) from
      SVal.inner_kept (hr.objs y hy hoy).1 hx1.kept] at hm
    rcases hfrom with hfr | ⟨hw, z, hz, hoz, hzw, -, rfl⟩
    · exact absurd (Nat.lt_of_lt_of_le (SVal.inner_lt (hr.objs y hy hoy).1 _ hm) hfr) (Nat.lt_irrefl _)
    · have hyw : y ∈ Δ.writable := hwy.resolve_left (hweak hw)
      have hyz : z ≠ y := fun e => hzw (e ▸ hyw)
      exact ((hr.nest y hy).1 _ hm).2.2 z hz hoz hyz (.inl hyw) |>.1 rfl
  obtain ⟨r, hrE, hlk, hr'⟩ := hr1.declareAt (L' := updL L sl.var l) hsl hun (hother s a) (hrand s a) hL'
    (by rw [hLx, SVal.enc_obj hobj']; exact hd.lt (Shape.obj a))
    (SVal.ok_of_obj hobj' (by rw [hval]; exact Shape.noInst a)) (fun fs h => by rw [hval] at h; exact absurd h (Shape.noInst a fs))
    hprem hnest
    (fun _ => frozenNew_flat hfv (by rw [hval]; exact Shape.noFrozen a _ _) (by rw [hval]; exact Shape.flat a _ _)
      (by rw [hval]; exact Shape.noInst a)
      fun hwx y hy m hm => by
        rw [hLx]
        rcases hfrom with hfr | ⟨hw, -⟩
        · have hm' : FrozenAt Δ L s st y m := by
            unfold FrozenAt at hm ⊢
            rwa [(hr.deps_eq hx1.obj hx1.intrinsics hy).2.1] at hm
          exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (hr.frozenAt_lt hy hm') hfr)
        · exact absurd hwx (hweak hw)) (.inl hpin)
  rw [SVal.enc_obj hobj', hLx] at hr'
  exact bindPattern_ident hrE hlk (evalDecls_nil ⟨_, hr'⟩)

/-- `return e` with `e` an object-valued expression. -/
theorem sim_returnObj {α : Type} [Shape α] {e : Expr} {f : σ → Option α} {weak : Bool}
    (he : SimObj Δ scs e f weak) :
    Sim Δ scs (.return (some e)) (SM.ret (ρ := α) f) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ hns
  simp only [SM.ret] at hns ⊢
  cases hf : f s with
  | none => simp [hf] at hns
  | some a =>
    simp only
    refine evalStmt_labeled (evalLabeled_return (Total.mono (he L E es s st a hr hf)
      (fun v st' ⟨hw, hx, hh, l, hv, hd, hfrom⟩ => ⟨L, scs, rfl, hr.extend hw hx hh, l, hv, hd, ?_⟩) (fun _ _ h => h.elim)))
    rcases hfrom with hfr | ⟨-, z, hz, hoz, -, hzfv, rfl⟩
    · exact .inl (Nat.le_trans hr.keeps.objs_size hfr)
    · exact (hr.objs z hz hoz).2.2.2 hzfv

end stmts

/-! ## Writes -/

section writes

variable {ρ : Type}

/-- `a.push(v)` inside the array capacity. -/
@[inline] def pushA {α : Type} (a : Array α) (v : α) : Option (Array α) :=
  if a.size < 2^32 - 1 then some (a.push v) else none

/-- `x.push(e)` for an array variable `x` the body writes, with `e` without effects. -/
theorem eff_push {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hwr : sl.var ∈ Δ.writable)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    {e : Expr} {fe : σ → Option α} (he : SimPure Δ scs e fe) (hpe : pureSyntax e = true)
    (set : σ → Array α → σ) (hval : ∀ s a, Vars.val (set s a) sl.var = .arr (a.toList.map Enc.enc))
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) :
    SimEff (ρ := ρ) Δ scs (.call (.member (.ident (VarNames.name sl.var)) "push") [.expr e])
      (SM.step fun s => (fe s).bind fun v => (pushA (get s) v).map (set s)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs'
  obtain ⟨v, hv, a', ha', rfl⟩ := hs'
  unfold pushA at ha'
  split at ha' <;> cases ha'
  rename_i hsize
  obtain ⟨ev, -⟩ := he L E es s st v hr hv
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  have hr' := hr.writeArr ⟨sl, hsl, rfl, hinit⟩ hwr (hget s)
    (vs' := ((get s).push v).toList.map Enc.enc) (by simp; omega)
    (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid x st)
    (hval s _) (hother s _) (hrand s _)
  refine evalExpr_call_push hr.world (by simpa [evalPure] using hl) hd
    (by rw [evalPure_eq_evalP e hpe]; exact ev) (by simpa using hsize) ⟨set s ((get s).push v), ?_, L, ?_⟩
  · simp [SM.step, hv, pushA, hsize]
  · simpa [RepL.arrayWrite] using hr'

/-- `x.k = e` for a record variable `x` the body writes, with `e` without effects, in a function
without arrays of records. -/
theorem eff_field {α β : Type} [Record α] [Enc β] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hwr : sl.var ∈ Δ.writable)
    (get : σ → α) (hget : ∀ s, Vars.val s sl.var = .record (Record.fields (get s)))
    (key : String) {e : Expr} {fe : σ → Option β} (he : SimPure Δ scs e fe) (hpe : pureSyntax e = true)
    (hprim : ∀ (b : β) l, Enc.enc b ≠ Value.object l)
    (setF : α → β → α)
    (hlook : ∀ r : α, ∃ old, (Record.fields r).lookup (.string (ofString key)) = some (.data old))
    (hrep : ∀ (r : α) (b : β), replaceData (Record.fields r) (.string (ofString key)) (Enc.enc b) = Record.fields (setF r b))
    (set : σ → α → σ) (hval : ∀ s a, Vars.val (set s a) sl.var = .record (Record.fields a))
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s)
    (hnorecs : ∀ (s : σ) y rs, Vars.val s y ≠ .records rs) :
    SimEff (ρ := ρ) Δ scs (.assign none (.member (.ident (VarNames.name sl.var)) key) e)
      (SM.step fun s => (fe s).map fun b => set s (setF (get s) b)) := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨b, hb, rfl⟩ := hs'
  obtain ⟨ev, -⟩ := he L E es s st b hr hb
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : st.obj? (L sl.var) = some (recordObject st.intrinsics.objectPrototype (Record.fields (get s))) :=
    hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  obtain ⟨old, hold⟩ := hlook (get s)
  have hwf : ObjWF st (L sl.var) (recordObject st.intrinsics.objectPrototype (Record.fields (setF (get s) b))) := by
    refine ObjWF.recordObject ((hr.world.cells.objs _ _ hd).proto _ rfl) ?_
    intro kp hkp
    rw [← hrep] at hkp
    simp only [replaceData, List.mem_map] at hkp
    obtain ⟨⟨k', p'⟩, hm, rfl⟩ := hkp
    split
    · cases h : (Enc.enc b : Value) with
      | object m => exact absurd h (hprim b m)
      | _ => simp [Property.Valid, Value.Valid]
    · exact (hr.world.cells.objs _ _ hd).props _ hm
  have hr' := hr.writeObj ⟨sl, hsl, rfl, hinit⟩ hwr (by rw [hget]; rfl) hwf (by simp [protoOf, hd, recordObject])
    (s' := set s (setF (get s) b))
    (by rw [hval]; rfl) (by rw [hval]; simp [SVal.Holds, lt_of_obj? hd]) (by rw [hval]; trivial)
    (by rw [hget]; intro _ e; cases e) (by rw [hval]; intro _ e; cases e) (hother s _) (hrand s _)
    (fun y _ rs hrs => absurd hrs (hnorecs s y rs)) (fun _ _ => by rw [hget]; rfl) (fun _ _ => by rw [hval]; rfl)
    (fun _ hm => by rw [hval] at hm; cases hm)
  refine evalExpr_assign_record (encode := Record.fields) (x := get s) (y := setF (get s) b)
    (by simpa [evalPure] using hl) (by rw [evalPure_eq_evalP e hpe]; exact ev) hd hold (hrep _ _) ⟨_, ?_, L, hr'⟩
  simp [SM.step, hb]

end writes

/-! ## Reads of records -/

section reads

/-- `x.k` of a record variable. -/
theorem pure_field {α β : Type} [Record α] [Enc β] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → α) (hget : ∀ s, Vars.val s sl.var = .record (Record.fields (get s)))
    (key : String) (g : α → β)
    (hg : ∀ r, (Record.fields r).lookup (.string (ofString key)) = some (.data (Enc.enc (g r))))
    (hok : ∀ r, Enc.ok (g r)) :
    SimPure Δ scs (.member (.ident (VarNames.name sl.var)) key) (fun s => some (g (get s))) := by
  intro L E es s st c hr hc
  cases hc
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : st.obj? (L sl.var) = some (recordObject st.intrinsics.objectPrototype (Record.fields (get s))) :=
    hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  refine ⟨?_, hok _⟩
  simp only [evalP, hl, Option.bind_some]
  exact RecordValues.getMemberP (encode := Record.fields) hd (hg _)

/-- `a[k].f` of an array of records. -/
theorem pure_elemField {α β : Type} [Record α] [Enc β] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .records ((get s).toList.map Record.fields))
    {ke : Expr} {fk : σ → Option Int} (hk : SimPure Δ scs ke fk)
    (key : String) (g : α → β)
    (hg : ∀ r, (Record.fields r).lookup (.string (ofString key)) = some (.data (Enc.enc (g r))))
    (hok : ∀ r, Enc.ok (g r)) :
    SimPure Δ scs (.member (.index (.ident (VarNames.name sl.var)) ke) key)
      (fun s => (fk s).bind fun k => (idx (get s) k).map g) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨k, hkv, r, hr', rfl⟩ := hc
  obtain ⟨ek, -⟩ := hk L E es s st k hr hkv
  simp only [idx] at hr'
  split at hr' <;> cases hr'
  rename_i hb
  refine ⟨?_, hok _⟩
  have hl := hr.read_obj hsl hinit (hget s) rfl
  obtain ⟨refs, hdr, hn, hf⟩ : (SVal.records ((get s).toList.map Record.fields)).Holds st (L sl.var) :=
    hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  have hsize := hdr.length_le hr.world
  simp only [List.length_map] at hsize hn
  have hkn : k.toNat < refs.length := by rw [hn]; simpa using hb.2
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  have hmem : (refs[k.toNat], Record.fields (get s)[k.toNat]) ∈ refs.zip ((get s).toList.map Record.fields) := by
    rw [List.mem_iff_getElem]
    refine ⟨k.toNat, by simp [hn]; omega, ?_⟩
    simp
  have hobj := hf _ hmem
  have hi := hdr.getMemberP_index (by simpa using hsize) (i := k.toNat) (by simpa using hkn)
  simp only [List.getElem_map] at hi
  simp only [evalP, hl, Option.bind_some, ek, Enc.enc, hkey, hi]
  exact RecordValues.getMemberP (encode := Record.fields) hobj (hg _)

/-- `a.length` of an array of records. -/
theorem pure_lengthRecords {α : Type} [Record α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .records ((get s).toList.map Record.fields)) :
    SimPure Δ scs (.member (.ident (VarNames.name sl.var)) "length") (fun s => some (len (get s))) := by
  intro L E es s st c hr hc
  cases hc
  have hl := hr.read_obj hsl hinit (hget s) rfl
  obtain ⟨refs, hdr, hn, -⟩ : (SVal.records ((get s).toList.map Record.fields)).Holds st (L sl.var) :=
    hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  have hsize := hdr.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize hn
  refine ⟨?_, by show ((get s).size : Int).natAbs ≤ 2^53; omega⟩
  simp only [evalP, hl, Option.bind_some, hdr.getMemberP_length, Enc.enc, len, List.length_map, hn]
  rfl

end reads

/-! ## Literals of records -/

/-- Elements of an array literal that are record variables: the references to their records. -/
def SimRefs {α : Type} [Record α] (Δ : Fn ν) (scs : List (Scope ν)) (elems : List ArrayElem)
    (f : σ → Option (Array α)) : Prop :=
  ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    Total (evalElems · E elems) ⟨fun vals st' => st' = st ∧ ∃ refs : List Loc,
      vals = refs.map (some ∘ .object) ∧ refs.length = a.size ∧
      ∀ p ∈ refs.zip (a.toList.map Record.fields), st.obj? p.1 = some (recordObject st.intrinsics.objectPrototype p.2),
      fun _ _ => False⟩ st

theorem refs_nil {α : Type} [Record α] : SimRefs (α := α) Δ scs [] (fun (_ : σ) => some #[]) := by
  intro L E es s st a hr ha
  cases ha
  exact evalElems_nil ⟨rfl, [], rfl, rfl, by simp⟩

theorem refs_var {α : Type} [Record α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → α) (hget : ∀ s, Vars.val s sl.var = .record (Record.fields (get s)))
    {rest : List ArrayElem} {fr : σ → Option (Array α)} (hr : SimRefs Δ scs rest fr) :
    SimRefs Δ scs (.expr (.ident (VarNames.name sl.var)) :: rest) (fun s => (fr s).map fun r => #[get s] ++ r) := by
  intro L E es s st a hrep ha
  simp only [Option.map_eq_some_iff] at ha
  obtain ⟨r, hrr, rfl⟩ := ha
  have hl := hrep.read_obj hsl hinit (hget s) rfl
  have hd : st.obj? (L sl.var) = some (recordObject st.intrinsics.objectPrototype (Record.fields (get s))) :=
    hrep.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  refine evalElems_expr (Total.of_converges (evalP_converges (.ident _) (v := .object (L sl.var))
    (by simpa [evalP] using hl)) ?_)
  refine Total.mono (hr L E es s st r hrep hrr) (fun vals st' ⟨he, refs, hv, hn, hf⟩ => ⟨he, L sl.var :: refs, ?_, ?_, ?_⟩)
    (fun _ _ h => h)
  · rw [hv]; rfl
  · simp [hn, Nat.add_comm]
  · intro p hp
    have hl' : ((#[get s] ++ r).toList.map Record.fields) = Record.fields (get s) :: r.toList.map Record.fields := by
      simp
    rw [hl', List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hd
    · exact hf p (by simpa using hp)

/-- An array literal of record variables allocates an array of references to their records. -/
theorem simObj_records {α : Type} [Record α] {elems : List ArrayElem} {f : σ → Option (Array α)}
    (h : SimRefs Δ scs elems f) :
    SimObj Δ scs (.array elems) (fun s => (f s).bind arrayOf) false := by
  intro L E es s st a hr ha
  obtain ⟨a', ha', hs⟩ := Option.bind_eq_some_iff.1 ha
  unfold arrayOf at hs
  split at hs <;> cases hs
  rename_i hsize
  refine evalExpr_array (Total.mono (h L E es s st a hr ha') (fun vals st1 ⟨he, refs, hv, hn, hf⟩ => ?_) (fun _ _ h => h))
  subst st1 hv
  refine ⟨by simp [hn]; exact hsize, ?_⟩
  have hvals : refs.map (some ∘ Value.object) = (refs.map Value.object).map some := by simp
  rw [hvals, literalArray_some]
  have hwf : ObjWF { st with objs := st.objs.push (denseArray st.intrinsics.arrayPrototype (refs.map .object)) }
      st.objs.size (denseArray st.intrinsics.arrayPrototype (refs.map .object)) :=
    ObjWF.denseArray hr.world.arrayPrototype_lt (by simp [hn]; exact hsize) fun w hw => by
      obtain ⟨r, hrm, rfl⟩ := List.mem_map.1 hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrm
      have := hf (refs[i], (a.toList.map Record.fields)[i]'(by simp; omega))
        (List.mem_iff_getElem.2 ⟨i, by simp [hn]; omega, by simp⟩)
      exact Nat.lt_of_lt_of_le (lt_of_obj? this) (by simp)
  refine ⟨hr.world.pushObj hwf, Extends.pushObj _, rfl, st.objs.size, rfl, ⟨refs, ?_, by simp [hn], fun p hp => ?_⟩,
    .inl (Nat.le_refl _)⟩
  · simp [DenseArray, State.obj?]
  · have := hf p hp
    have hlt := lt_of_obj? this
    simpa [State.obj?, Array.getElem?_push, Nat.ne_of_lt hlt] using this

/-! ## Calls returning objects -/

theorem KeepsBut.extends_nil {s s' : State} (h : KeepsBut s s' []) : Extends s s' :=
  ⟨h.objs_size, h.envs_size, fun l hl => h.obj l hl (by simp), h.env, h.intrinsics, h.globalEnv⟩

/-- A call of a function bound to `g` whose result is an object. -/
theorem simObj_call {α : Type} [Shape α] {g : String} {args : List ArrayElem} {f : σ → Option α} {weak : Bool}
    (h : ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
      ∃ fv, lookupValue st E g = some fv ∧ ArgsK E st args fun vs st1 => Callable st1 fv ∧
        Total (callFunction · fv .undefined vs) ⟨fun v st' => World st' ∧ Extends st1 st' ∧ st'.host = st1.host ∧
          ∃ l, v = .object l ∧ (Shape.toS a).Holds st' l ∧ ObjFrom Δ L scs s st weak l, fun _ _ => False⟩ st1) :
    SimObj Δ scs (.call (.ident g) args) f weak := by
  intro L E es s st a hr ha
  obtain ⟨fv, hl, hargs⟩ := h L E es s st a hr ha
  refine evalExpr_call_ident hl (hargs.mono fun vs st1 _ hx1 hh1 ⟨hc, ht⟩ => ⟨hc, ?_⟩).evalArgs
  exact Total.mono ht (fun v st' ⟨hw, hx, hh, l, hv, hd, hf⟩ => ⟨hw, hx1.trans hx, hh.trans hh1, l, hv, hd, hf⟩)
    (fun _ _ h => h)

omit [VarNames ν] in
/-- The caller's view of a call that writes no object and returns an object: allocated by the
call, or one of the objects `ps` passed to it. -/
theorem callPost_obj {α : Type} [Shape α] {st st1 realm st' : State} {ps : List Loc} {a : α} {v : Value}
    {L : ν → Loc} {s : σ} {weak : Bool} {sh : List Loc}
    (h : (CallPost st1 realm [] sh (fun v st' => Ret.rel (self := Ret.object) st1 ps a v st') False st1.host).ok v st')
    (hx : st.objs.size ≤ st1.objs.size) (hps : ∀ p ∈ ps, ObjFrom Δ L scs s st weak p) :
    World st' ∧ Extends st1 st' ∧ st'.host = st1.host ∧ ∃ l, v = .object l ∧ (Shape.toS a).Holds st' l ∧
      ObjFrom Δ L scs s st weak l := by
  obtain ⟨⟨l, hv, hd, hl⟩, hw, -, hk, -, hh⟩ := h
  refine ⟨hw, KeepsBut.extends_nil (by simpa [ownedLocs] using hk), hh, l, hv, hd, ?_⟩
  rcases hl with hl | hl
  · exact .inl (Nat.le_trans hx hl)
  · exact hps l hl

/-- The caller's view of a call that writes no object and returns a scalar. -/
theorem callPost_scalar {ρ : Type} [Enc ρ] {st1 realm st' : State} {r : ρ} {v : Value}
    {host : HostState} {sh : List Loc} (h : (CallPost st1 realm [] sh (fun v _ => v = Enc.enc r ∧ Enc.ok r) False host).ok v st') :
    v = Enc.enc r ∧ Enc.ok r ∧ World st' ∧ Extends st1 st' ∧ st'.host = host := by
  obtain ⟨⟨hv, ho⟩, hw, -, hk, -, hh⟩ := h
  exact ⟨hv, ho, hw, KeepsBut.extends_nil (by simpa [ownedLocs] using hk), hh⟩

end JS.Shallow
