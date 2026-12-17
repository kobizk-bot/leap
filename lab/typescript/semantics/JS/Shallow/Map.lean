import JS.Shallow.Closure
import JS.Shallow.Construct

/-!
# Arrays of arrays by `map`

`new Array(n).fill(v).map(() => new Array(m).fill(w))` allocates an array of `n` new arrays, each
of `m` copies of `w`: `map` calls the arrow function once per element, and each call evaluates
the arrow's body in a new function environment record that binds nothing, in front of the
environment the arrow was created in (`callFunction_arrowFunction`).
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)
open Builtins.Array Builtins.Object

/-! ## Expressions in an environment record that binds nothing -/

/-- `evalP` reads the environment only by `lookupVar`. -/
theorem evalP_congr_env {s : State} {env env' : EnvLoc} (h : ∀ x, lookupVar s env x = lookupVar s env' x)
    (ht : thisValueP s env = thisValueP s env') (e : Expr) : evalP s env e = evalP s env' e := by
  induction e using evalP.induct <;> simp_all [evalP, mathBuiltin]

/-- In a state whose record at `f` binds nothing and has the outer environment `env`, names
resolve from `f` as from `env`. -/
theorem lookupVar_empty {s : State} {f env : EnvLoc} {r : EnvRec} (hr : s.env? f = some r) (hv : r.vars = [])
    (hu : r.unmodelled = []) (ho : r.outer = some env) (hlt : env < f) (x : String) :
    lookupVar s f x = lookupVar s env x := by
  unfold lookupVar
  rw [lookupBinding_outer hr (by simp [hv]) (by simp [hu]) ho hlt]

/-- In a state whose record at `f` binds no `this` and has the outer environment `env`, `this`
resolves from `f` as from `env`. -/
theorem thisValueP_empty {s : State} {f env : EnvLoc} {r : EnvRec} (hr : s.env? f = some r)
    (ht : r.thisBinding = none) (ho : r.outer = some env) (hlt : env < f) :
    thisValueP s f = thisValueP s env := by
  unfold thisValueP
  rw [thisBindingP_eq]
  simp [hr, ht, ho, hlt]

/-! ## `map` -/

/-- A `for` loop over consecutive numbers whose iterations converge, each keeping an invariant
indexed by the number of iterations done and yielding the loop state `b`. -/
theorem converges_forIn_inv {β : Type} (body : Nat → Nat → β → M (ForInStep β)) (b : β)
    (Inv : Nat → State → Prop) (m a : Nat)
    (hstep : ∀ i, i < m → ∀ st, Inv i st → ∃ st', Converges (fun k => body k (a + i) b) st (.ok (.yield b), st') ∧
      Inv (i + 1) st') :
    ∀ st, Inv 0 st → ∃ st', Converges (fun k => forIn (List.range' a m) b (body k)) st (.ok b, st') ∧ Inv m st' := by
  induction m generalizing a Inv with
  | zero => intro st h; exact ⟨st, Converges.of_forall fun _ => rfl, h⟩
  | succ m ih =>
    intro st h0
    obtain ⟨st1, hc1, h1⟩ := hstep 0 (by omega) st h0
    obtain ⟨st2, hc2, h2⟩ := ih (Inv := fun i st => Inv (i + 1) st) (a := a + 1) (fun i hi st h => by
      obtain ⟨st', hc, h'⟩ := hstep (i + 1) (by omega) st h
      exact ⟨st', by rw [show a + 1 + i = a + (i + 1) by omega]; exact hc, h'⟩) st1 h1
    refine ⟨st2, ?_, h2⟩
    simp only [List.range'_succ, List.forIn_cons]
    exact hc1.bind_ok (d := fun k r => match r with
      | .done b => pure b
      | .yield b => forIn (List.range' (a + 1) m) b (body k)) hc2

/-- `a.map(f)` on a dense array `a` at `o` of `vals` whose callback calls converge, with an
invariant over the calls: a new array of the mapped values, at the next location, after the
last call. -/
theorem converges_map {s : State} (hw : World s) {o : Loc} {vals : List Value} (hd : DenseArray s o vals)
    {cb : Value} (hcb : Callable s cb) (Inv : Nat → State → Prop) (mapped : Nat → Value)
    (h0 : Inv 0 { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype vals.length []) })
    (hinv : ∀ i st, Inv i st → DenseArray st o vals ∧ Callable st cb ∧
      st.obj? s.objs.size = some (arrayPrefix st.intrinsics.arrayPrototype vals.length ((List.range i).map mapped)))
    (hstep : ∀ i (hi : i < vals.length), ∀ st, Inv i st →
      ∃ st', Converges (fun k => callFunction k cb .undefined [vals[i], Builtins.Array.num i, .object o]) st
        (.ok (mapped i), st') ∧
        st'.obj? s.objs.size = st.obj? s.objs.size ∧ st'.intrinsics = st.intrinsics ∧
        Inv (i + 1) { st' with
          objs := (st'.objs.set! s.objs.size (arrayPrefix st.intrinsics.arrayPrototype vals.length
            ((List.range (i + 1)).map mapped))) }) :
    ∃ st', Converges (fun k => iterate "map" (callFunction k) (.object o) [cb]) s (.ok (.object s.objs.size), st') ∧
      Inv vals.length st' := by
  have hn := hd.length_le hw
  have hf1 : ("map" == "find") = false := by decide
  have hf2 : ("map" == "findIndex") = false := by decide
  have hf3 : ("map" == "findLast") = false := by decide
  have hf4 : ("map" == "findLastIndex") = false := by decide
  have hsp : ∀ k, run (speciesCreate (callFunction (k + 1)) o vals.length) s = (.ok s.objs.size,
      { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype vals.length []) }) :=
    fun k => run_speciesCreate hw hd hn
  simp only [iterate]
  simp (config := {decide := true}) only [↓reduceIte, List.contains, List.elem, hf1, hf2, hf3, hf4]
  let body : Nat → Nat → Option Value × Nat → M (ForInStep (Option Value × Nat)) := fun k i sb => do
      let h ← hasIndex o i
      if (false || h) = true then do
          let value ← getIndex (callFunction (k + 1)) o i
          let m ← callValue (callFunction (k + 1)) cb .undefined [value, Builtins.Array.num i, Value.object o]
          createIndex (callFunction (k + 1)) s.objs.size i m
          pure (ForInStep.yield (none, sb.snd))
        else pure (ForInStep.yield (none, sb.snd))
  have hbody : ∀ i, i < vals.length → ∀ st, Inv i st → ∃ st', Converges (fun k => body k (0 + i) (none, 0)) st
      (.ok (.yield (none, 0)), st') ∧ Inv (i + 1) st' := by
    intro i hi st hIi
    obtain ⟨hdi, hci, hRi⟩ := hinv i st hIi
    obtain ⟨st1, ⟨k₁, hk₁⟩, hR1, hint1, hI1⟩ := hstep i hi st hIi
    refine ⟨_, ⟨k₁, fun k hk => ?_⟩, hI1⟩
    have hhas : run (hasIndex o i) st = (.ok true, st) := by
      have hf := findPropertyP_own hdi (arrayPrefix_ownProperty_index (p := st.intrinsics.arrayPrototype)
        (n := vals.length) hn hi)
      simpa [hasIndex] using run_hasProperty hdi (by simp [denseArray, arrayPrefix]) hf
    have hget : run (getIndex (callFunction (k + 1)) o i) st = (.ok vals[i], st) :=
      run_getProp (hdi.getPropP_index hn hi)
    have hcv : run (callValue (callFunction (k + 1)) cb .undefined [vals[i], Builtins.Array.num i, .object o]) st =
        (.ok (mapped i), st1) := by
      simp only [callValue, run_bind, run_isCallable hci]
      simpa using hk₁ (k + 1) (by omega)
    have hR1' : st1.obj? s.objs.size = some (arrayPrefix st1.intrinsics.arrayPrototype vals.length
        ((List.range i).map mapped)) := by rw [hR1, hRi, hint1]
    have hci := run_createDataProperty_next (call := callFunction (k + 1)) (v := mapped i) hR1'
      (by simp; omega)
    simp only [List.length_map, List.length_range, show max vals.length (i + 1) = vals.length by omega] at hci
    simp only [body, Nat.zero_add, run_bind, hhas, Bool.false_or, ↓reduceIte, hget, hcv, createIndex,
      createDataPropertyOrThrow]
    simp [hci, hint1, List.range_succ]
  obtain ⟨st', hc, hI⟩ := converges_forIn_inv body (none, 0) Inv vals.length 0 hbody _ h0
  refine ⟨st', ?_, hI⟩
  obtain ⟨k₀, hk⟩ := hc
  refine Converges.of_succ ⟨k₀, fun k hk' => ?_⟩
  obtain ⟨l, ol, rfl, hol, hkind⟩ := hcb
  have hcall : run (isCallable (.object l)) s = (.ok true, s) := run_isCallable ⟨l, ol, rfl, hol, hkind⟩
  simp only [toObject, pure_bind, arg, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil]
  rw [run_bind_ok (run_lengthOfArrayLike hd hn), run_bind_ok hcall]
  simp only [↓reduceIte]
  rw [run_bind_ok (hsp k), Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  have hk2 := hk k hk'
  simp only [body] at hk2
  rw [run_bind_ok hk2]
  rfl

/-! ## Arrays of arrays -/

/-- `n` arrays of `m` copies of `w`, for integers `n` and `m` that are array lengths; stuck
otherwise. -/
@[inline] def fill2 {α : Type} (n m : Int) (w : α) : Option (Array (Array α)) :=
  if 0 ≤ n ∧ n < 2^32 ∧ 0 ≤ m ∧ m < 2^32 then some (Array.replicate n.toNat (Array.replicate m.toNat w)) else none

section nest

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- An expression that allocates an array of arrays: it evaluates without writing any existing
object or record to a new array holding the shallow value, whose arrays inside are new and
distinct. -/
def SimNest {α : Type} [Nested α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → Option (Array α)) : Prop :=
  ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    Total (evalExpr · E e) ⟨fun v st' => World st' ∧ Extends st st' ∧ st'.host = st.host ∧ ∃ l, v = .object l ∧
      Nested.ArrAt st' l a ∧ st.objs.size ≤ l ∧ (∀ m ∈ Nested.innerAt st' l a, st.objs.size ≤ m) ∧
      (l :: Nested.innerAt st' l a).Nodup, fun _ _ => False⟩ st

/-- The body of the arrow function `() => new Array(m).fill(w)`. -/
def rowBody (isNew : Bool) (eM eW : Expr) : List Stmt :=
  [.return (some (.call (.member (arrayCtorExpr isNew eM) "fill") [.expr eW]))]

/-- The arrow function `() => new Array(m).fill(w)`. -/
def rowFn (isNew : Bool) (eM eW : Expr) : Function := .mk none [] none (rowBody isNew eM eW) .arrow

theorem arrowFunction_row (isNew : Bool) (eM eW : Expr) (E : EnvLoc) :
    ArrowFunction { code := .function (rowFn isNew eM eW), env := E, kind := .arrow, homeObject := none } []
      (rowBody isNew eM eW) :=
  ⟨rfl, ⟨none, rfl⟩, by simp [rowBody, varNames, varNames.stmt], by simp [rowBody, functionDecls],
    by simp [rowBody, lexicalNames], by simp [rowBody, lexicalNames]⟩

/-- `new Array(n).fill(v).map(() => new Array(m).fill(w))`, also with `Array(…)`: `n` new arrays of
`m` copies of `w`. -/
theorem simNest_fillMap {α α₀ : Type} [Prim α] [Enc α₀] {ao : Loc} (hA : ArrayEnv Δ.s₀ Δ.menv Δ.realm ao)
    (hn : "Array" ∉ names scs) (isNew isNewRow : Bool) {eN eV eM eW : Expr} {fN fM : σ → Option Int}
    {fV : σ → Option α₀} {fW : σ → Option α} (hN : SimPure Δ scs eN fN) (hV : SimPure Δ scs eV fV)
    (hprim : ∀ (a : α₀) l, Enc.enc a ≠ .object l) (hM : SimPure Δ scs eM fM) (hW : SimPure Δ scs eW fW) :
    SimNest Δ scs (.call (.member (.call (.member (arrayCtorExpr isNew eN) "fill") [.expr eV]) "map")
        [.expr (.function (rowFn isNewRow eM eW))])
      (fun s => (fN s).bind fun n => (fV s).bind fun _ => (fM s).bind fun m => (fW s).bind fun w => fill2 n m w) := by
  intro L E es s st a hr ha
  simp only [Option.bind_eq_some_iff] at ha
  obtain ⟨n, hnv, v0, hv0, m, hmv, w, hwv, ha⟩ := ha
  simp only [fill2] at ha
  split at ha
  case isFalse => cases ha
  cases ha
  rename_i hb
  obtain ⟨hn0, hn1, hm0, hm1⟩ := hb
  obtain ⟨evN, -⟩ := hN L E es s st n hr hnv
  obtain ⟨hA', hR⟩ := hr.arrayRealm hA hn
  have hkeyN : (Enc.enc n : Value) = .number (.ofNat n.toNat) := by
    simp [Enc.enc, Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hn0]
  have hkeyM : (Enc.enc m : Value) = .number (.ofNat m.toNat) := by
    simp [Enc.enc, Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hm0]
  obtain ⟨ap, hap, -, -, hmap⟩ := hR.2
  have hpl : st.intrinsics.arrayPrototype < st.objs.size := lt_of_obj? hap
  have hw := hr.world
  have hE : E < st.envs.size := hr.chain.lt
  -- `new Array(n).fill(v)`
  have hr1 := hr.extend (hw.pushObj (ObjWF.arrayPrefix (n := n.toNat) (vals := []) hpl (by omega) (by simp)))
    (Extends.pushObj (s := st) (arrayPrefix st.intrinsics.arrayPrototype n.toNat [])) rfl
  obtain ⟨evV, -⟩ := hV L E es s _ v0 hr1 hv0
  have hvv : ∀ t : State, (Enc.enc v0 : Value).Valid t := fun t => by
    cases h : (Enc.enc v0 : Value) with
    | object l => exact absurd h (hprim v0 l)
    | _ => trivial
  have hconvX := converges_fill hr.realmWorld hr.realm hw (isNew := isNew) hA' hR (by rw [evN, hkeyN])
    (show n.toNat < 2^32 by omega) evV (hvv st)
  obtain ⟨hw0, hx0⟩ := fill_world hw (show n.toNat < 2^32 by omega) (hvv st) hpl
  generalize hs0 : ({ st with objs := st.objs.push (arrayPrefix st.intrinsics.arrayPrototype n.toNat
    (List.replicate n.toNat (Enc.enc v0))) } : State) = s0 at hconvX hw0 hx0
  have hd0 : DenseArray s0 st.objs.size (List.replicate n.toNat (Enc.enc v0)) := by
    rw [← hs0]; simp [DenseArray, denseArray, State.obj?]
  have hint0 : s0.intrinsics = st.intrinsics := hx0.intrinsics
  -- `.map`
  have hap0 : s0.obj? s0.intrinsics.arrayPrototype = some ap := by
    rw [hint0, hx0.obj _ (lt_of_obj? hap)]; exact hap
  have hn' : (List.replicate n.toNat (Enc.enc v0)).length ≤ 2^32 - 1 := by simp; omega
  obtain ⟨f, fo, hf, hfo, hk⟩ := PrefixArray.getPropP_method (n := (List.replicate n.toNat (Enc.enc v0)).length) hw0
    hd0 hn' (key := .string (ofString "map")) (by decide) (by decide) hap0 (hmap.extend hx0.kept)
  refine evalExpr_call_member_conv hconvX hf ?_
  -- the arrow function
  have hw1 := World.pushArrow (f := rowFn isNewRow eM eW) hw0 (Nat.lt_of_lt_of_le hE hx0.envs_size)
  have hx1 : Extends s0 { s0 with objs := s0.objs.push (arrowFunctionObj (rowFn isNewRow eM eW) E s0.intrinsics.functionPrototype) } :=
    Extends.pushObj _
  generalize hs1 : ({ s0 with objs := s0.objs.push (arrowFunctionObj (rowFn isNewRow eM eW) E s0.intrinsics.functionPrototype) } : State) = s1 at hw1 hx1
  have hlc : s1.obj? s0.objs.size = some (arrowFunctionObj (rowFn isNewRow eM eW) E s0.intrinsics.functionPrototype) := by
    rw [← hs1]; simp
  have harg : Converges (evalArgs · E [.expr (.function (rowFn isNewRow eM eW))]) s0 (.ok [.object s0.objs.size], s1) := by
    rw [← hs1]
    exact Converges.of_total_ok (evalArgs_total (evalElems_expr (evalExpr_arrow (evalElems_nil ⟨rfl, rfl⟩))))
  have hfo1 : s1.obj? f = some fo := (hx1.obj f (lt_of_obj? hfo)).trans hfo
  refine Total.of_converges harg ⟨⟨f, fo, rfl, hfo1, .inr ⟨_, hk⟩⟩, ?_⟩
  refine callFunction_builtin hfo1 hk findBuiltin_array_map ?_
  show Total (fun k => iterate "map" (callFunction k) (.object st.objs.size) [.object s0.objs.size]) _ s1
  have hd1 : DenseArray s1 st.objs.size (List.replicate n.toNat (Enc.enc v0)) := DenseArray.kept hx1.kept hd0
  have hcb1 : Callable s1 (.object s0.objs.size) := ⟨_, _, rfl, hlc, .inl ⟨_, rfl⟩⟩
  have hint1 : s1.intrinsics = st.intrinsics := hx1.intrinsics.trans hint0
  have hR1 : s1.objs.size = s0.objs.size + 1 := by rw [← hs1]; simp
  have hs0sz : s0.objs.size = st.objs.size + 1 := by rw [← hs0]; simp
  have hxs1 : Extends st s1 := hx0.trans hx1
  have hs1h : s1.host = st.host := by rw [← hs1, ← hs0]
  let R := s1.objs.size
  let vals := List.replicate n.toNat (Enc.enc v0)
  let mapped : Nat → Value := fun j => .object (R + 1 + j)
  let row : Obj := arrayPrefix st.intrinsics.arrayPrototype m.toNat (List.replicate m.toNat (Enc.enc w))
  let Inv : Nat → State → Prop := fun i t => World t ∧ Extends s1 t ∧ t.host = s1.host ∧ t.objs.size = R + 1 + i ∧
    (∀ j < i, t.obj? (R + 1 + j) = some row) ∧
    t.obj? R = some (arrayPrefix t.intrinsics.arrayPrototype vals.length ((List.range i).map mapped))
  have hpl1 : s1.intrinsics.arrayPrototype < s1.objs.size := by
    rw [hint1]; exact Nat.lt_of_lt_of_le hpl hxs1.objs_size
  have h0 : Inv 0 { s1 with objs := s1.objs.push (arrayPrefix s1.intrinsics.arrayPrototype vals.length []) } :=
    ⟨hw1.pushObj (ObjWF.arrayPrefix hpl1 (by simp [vals]; omega) (by simp)), Extends.pushObj _, rfl, by simp [R],
      fun j hj => by omega, by simp [R]⟩
  have hinv : ∀ i t, Inv i t → DenseArray t st.objs.size vals ∧ Callable t (.object s0.objs.size) ∧
      t.obj? s1.objs.size = some (arrayPrefix t.intrinsics.arrayPrototype vals.length ((List.range i).map mapped)) := by
    rintro i t ⟨-, hxt, -, -, -, hRt⟩
    obtain ⟨l, o, hl, ho, hko⟩ := hcb1
    exact ⟨DenseArray.kept hxt.kept hd1, ⟨l, o, hl, (hxt.obj l (lt_of_obj? ho)).trans ho, hko⟩, hRt⟩
  have hstep : ∀ i (hi : i < vals.length), ∀ t, Inv i t →
      ∃ t', Converges (fun k => callFunction k (.object s0.objs.size) .undefined [vals[i], Builtins.Array.num i,
          .object st.objs.size]) t (.ok (mapped i), t') ∧
        t'.obj? s1.objs.size = t.obj? s1.objs.size ∧ t'.intrinsics = t.intrinsics ∧
        Inv (i + 1) { t' with
          objs := (t'.objs.set! s1.objs.size (arrayPrefix t.intrinsics.arrayPrototype vals.length
            ((List.range (i + 1)).map mapped))) } := by
    rintro i hi t ⟨hwt, hxt, hht, hsz, hrows, hRt⟩
    have hxst : Extends st t := hxs1.trans hxt
    have hintt : t.intrinsics = st.intrinsics := hxst.intrinsics
    have hEt : E < t.envs.size := Nat.lt_of_lt_of_le hE hxst.envs_size
    have hwf_env : EnvWF t t.envs.size ({ outer := some E } : EnvRec) :=
      ⟨fun o ho => by simp at ho; subst ho; exact hEt, by simp, by simp⟩
    have hwt1 := hwt.pushEnv hwf_env
    have hxt1 : Extends t { t with envs := t.envs.push ({ outer := some E } : EnvRec) } := Extends.pushEnv _
    generalize ht1 : ({ t with envs := t.envs.push ({ outer := some E } : EnvRec) } : State) = t1 at hwt1 hxt1
    have hrT1 := hr.extend hwt1 (hxst.trans hxt1) (by rw [← ht1]; exact hht.trans hs1h)
    have hlook1 : t1.env? t.envs.size = some ({ outer := some E } : EnvRec) := by rw [← ht1]; simp
    have hempty1 : ∀ x, lookupVar t1 t.envs.size x = lookupVar t1 E x :=
      lookupVar_empty hlook1 rfl rfl rfl hEt
    obtain ⟨hA1, hRr1⟩ := hrT1.arrayRealm hA hn
    obtain ⟨evM, -⟩ := hM L E es s t1 m hrT1 hmv
    have hpl1' : t1.intrinsics.arrayPrototype < t1.objs.size := by
      obtain ⟨ap1, hap1, -⟩ := hRr1.2; exact lt_of_obj? hap1
    have hwt2 := hwt1.pushObj (ObjWF.arrayPrefix (n := m.toNat) (vals := []) hpl1' (by omega) (by simp))
    have hrT2 := hrT1.extend hwt2 (Extends.pushObj (s := t1) (arrayPrefix t1.intrinsics.arrayPrototype m.toNat [])) rfl
    obtain ⟨evW, -⟩ := hW L E es s _ w hrT2 hwv
    have hlook2 : ({ t1 with objs := t1.objs.push (arrayPrefix t1.intrinsics.arrayPrototype m.toNat []) } : State).env?
        t.envs.size = some ({ outer := some E } : EnvRec) := hlook1
    have hconvR := converges_fill hr.realmWorld (hr.realm.trans (hxst.trans hxt1)) hwt1 (isNew := isNewRow)
      (env := t.envs.size) (eN := eM) (eV := eW) (by rw [hempty1]; exact hA1) hRr1
      (by rw [evalP_congr_env hempty1 (thisValueP_empty hlook1 rfl rfl hEt), evM, hkeyM]) (by omega)
      (by rw [evalP_congr_env (lookupVar_empty hlook2 rfl rfl rfl hEt) (thisValueP_empty hlook2 rfl rfl hEt), evW]) (Prim.valid w _)
    have hlct : t.obj? s0.objs.size = some (arrowFunctionObj (rowFn isNewRow eM eW) E s0.intrinsics.functionPrototype) :=
      (hxt.obj _ (lt_of_obj? hlc)).trans hlc
    have hcall := Converges.of_total_ok (callFunction_arrowFunction (thisV := .undefined)
      (args := [vals[i], Builtins.Array.num i, .object st.objs.size]) hlct rfl (arrowFunction_row isNewRow eM eW E)
      (by
        simp only [arrowEnvRec, paramBindings, rowBody, lexicalNames, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.map_nil]
        rw [ht1]
        exact evalStmts_cons (evalStmt_labeled (evalLabeled_return (Total.of_converges hconvR ⟨rfl, rfl⟩)))))
    have ht1sz : t1.objs.size = t.objs.size := by rw [← ht1]
    have ht1int : t1.intrinsics = t.intrinsics := by rw [← ht1]
    refine ⟨_, by rw [show mapped i = .object t.objs.size by simp [mapped, hsz], ← ht1sz]; exact hcall, ?_, ?_, ?_⟩
    · have hlt : s1.objs.size < t1.objs.size := by rw [ht1sz, hsz]; simp [R]; omega
      simp [Nat.ne_of_lt hlt, show t1.obj? s1.objs.size = t.obj? s1.objs.size by rw [← ht1]; rfl]
    · simp [ht1int]
    · have hwt3 := hwt1.pushObj (ObjWF.arrayPrefix (n := m.toNat) (vals := List.replicate m.toNat (Enc.enc w)) hpl1'
        (by omega) (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact Prim.valid w _))
      have hxt3 := Extends.pushObj (s := t1) (arrayPrefix t1.intrinsics.arrayPrototype m.toNat
        (List.replicate m.toNat (Enc.enc w)))
      generalize ht3 : ({ t1 with objs := t1.objs.push (arrayPrefix t1.intrinsics.arrayPrototype m.toNat
        (List.replicate m.toNat (Enc.enc w))) } : State) = t3 at hwt3 hxt3
      have ht3sz : t3.objs.size = R + 1 + i + 1 := by rw [← ht3]; simp [ht1sz, hsz]
      have ht3int : t3.intrinsics = st.intrinsics := by rw [← ht3]; simp [ht1int, hintt]
      have hRlt : s1.objs.size < t3.objs.size := by rw [ht3sz]; simp [R]; omega
      have hwfR : ObjWF t3 s1.objs.size (arrayPrefix t.intrinsics.arrayPrototype vals.length
          ((List.range (i + 1)).map mapped)) := by
        refine ObjWF.arrayPrefix (by rw [hintt]; exact Nat.lt_of_lt_of_le hpl hxs1.objs_size) (by simp [vals]; omega)
          fun x hx => ?_
        simp only [List.mem_map, List.mem_range] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        show R + 1 + j < t3.objs.size
        rw [ht3sz]; omega
      obtain ⟨hwF, hxF⟩ := World.setObj hr.realmWorld (hr.realm.trans ((hxst.trans hxt1).trans hxt3)) hwt3.cells
        (Nat.le_trans hr.realm.objs_size hxs1.objs_size) hwfR
      refine ⟨hwF, ((hxt.trans hxt1).trans hxt3).setObj (Nat.le_refl _) _, by rw [← ht3, ← ht1]; exact hht,
        by simp; omega, fun j hj => ?_, ?_⟩
      · have hne : s1.objs.size ≠ R + 1 + j := by show s1.objs.size ≠ s1.objs.size + 1 + j; omega
        simp only [obj?_setObj, hne, ↓reduceIte]
        by_cases hji : j = i
        · subst hji
          have : t3.obj? t1.objs.size = some (arrayPrefix t1.intrinsics.arrayPrototype m.toNat
              (List.replicate m.toNat (Enc.enc w))) := by rw [← ht3, obj?_pushObj]; simp
          rw [show R + 1 + j = t1.objs.size by rw [ht1sz, hsz], this, ht1int, hintt]
        · have hj' : j < i := by omega
          have h3 : t3.obj? (R + 1 + j) = t1.obj? (R + 1 + j) := by
            rw [← ht3]; simp [show R + 1 + j ≠ t1.objs.size by rw [ht1sz, hsz]; omega]
          rw [h3, show t1.obj? (R + 1 + j) = t.obj? (R + 1 + j) by rw [← ht1]; rfl]
          exact hrows j hj'
      · show ({ t3 with objs := t3.objs.set! s1.objs.size _ } : State).obj? s1.objs.size = _
        rw [obj?_setObj]
        simp [hRlt, ht3int, hintt]
  obtain ⟨stF, hcF, hIF⟩ := converges_map hw1 hd1 hcb1 Inv mapped h0 hinv hstep
  obtain ⟨hwF, hxF, hhF, hszF, hrowsF, hRF⟩ := hIF
  refine Total.of_converges hcF ⟨hwF, hxs1.trans hxF, hhF.trans hs1h, s1.objs.size, rfl, ?_⟩
  let refs : List Loc := (List.range n.toNat).map (fun j => R + 1 + j)
  have hlenv : vals.length = n.toNat := by simp [vals]
  have hdR : DenseArray stF s1.objs.size (refs.map .object) := by
    simp only [DenseArray]
    rw [hRF, hxF.intrinsics, hint1]
    simp [denseArray, refs, mapped, hlenv, List.map_map, Function.comp_def]
  have hrowsD : ∀ k (h : k < refs.length) (h' : k < (Array.replicate n.toNat (Array.replicate m.toNat w)).size),
      DenseArray stF refs[k] ((Array.replicate n.toNat (Array.replicate m.toNat w))[k].toList.map Enc.enc) := by
    intro k h h'
    simp only [refs, List.getElem_map, List.getElem_range, Array.getElem_replicate, Array.toList_replicate,
      List.map_replicate, DenseArray]
    rw [hrowsF k (by rw [hlenv]; simp [refs] at h; omega), hxF.intrinsics, hint1]
    simp [row, denseArray]
  have hinner : Nested.innerAt stF s1.objs.size (Array.replicate n.toNat (Array.replicate m.toNat w)) = refs := by
    simp only [Nested.innerAt, DenseArray.elemsAt hdR]
    exact Nested.flatMap_rows stF refs _ (by simp [refs])
  refine ⟨Nested.arrAt_of_rows hdR (by simp [refs]) hrowsD, hxs1.objs_size, ?_, ?_⟩
  · rw [hinner]
    intro x hx
    simp only [refs, List.mem_map, List.mem_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    have := hxs1.objs_size
    show st.objs.size ≤ s1.objs.size + 1 + j; omega
  · rw [hinner]
    refine List.nodup_cons.2 ⟨fun hm => ?_, ?_⟩
    · simp only [refs, List.mem_map, List.mem_range] at hm
      obtain ⟨j, -, hj⟩ := hm
      exact absurd hj (by show s1.objs.size + 1 + j ≠ s1.objs.size; omega)
    · exact List.Pairwise.map _ (fun a b h e => h (by simpa using e)) List.nodup_range

omit [VarNames ν] in
theorem updL_self [DecidableEq ν] (L : ν → Loc) (x : ν) (l : Loc) : updL L x l x = l := by simp [updL]

/-- `let x = e;` or `const x = e;` for a variable of the innermost scope holding an array of
arrays that `e` allocates. -/
theorem sim_declNest {ρ α : Type} [Ret ρ] [Nested α] [DecidableEq ν] {kind : DeclKind} (hk : kind ≠ .var)
    {sc : Scope ν} {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false) {e : Expr} {f : σ → Option (Array α)}
    (he : SimNest Δ (sc :: scs) e f) (hpin : sl.var ∉ Δ.pins.map Prod.fst) (hfv : sl.var ∉ Δ.frozenVars)
    (hfz : ∀ (a : Array α) st l, Nested.frozenAt st l a = [])
    (upd : σ → Array α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = .nest (Nest.of a))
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
  refine Total.mono (evalNamed_expr hf hc (he L E es s st a hr ha))
    (fun v st1 ⟨hw1, hx1, hh1, l, hv, hd, hfr, hinr, hnd⟩ => ?_) (fun _ _ h => h)
  subst hv
  have hr1 := hr.extend hw1 hx1 hh1
  have hobj' : (Vars.val (upd s a) sl.var).isObj = true := by rw [hval]; rfl
  have hL' : ∀ y, y ≠ sl.var → updL L sl.var l y = L y := fun y hy => by simp [updL, hy]
  have hLx := updL_self L sl.var l
  have hst : Δ.s₀.objs.size ≤ st.objs.size := hr.keeps.objs_size
  have hold : ∀ y, Live (sc :: scs) y → (Vars.val s y).isObj = true →
      L y < st.objs.size ∧ ∀ m ∈ (Vars.val s y).inner st1 (L y), m < st.objs.size := by
    intro y hy hoy
    refine ⟨(hr.objs y hy hoy).1.lt hoy, fun m hm => ?_⟩
    rw [SVal.inner_kept (hr.objs y hy hoy).1 hx1.kept] at hm
    exact SVal.inner_lt (hr.objs y hy hoy).1 m hm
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
    refine ⟨hd, by have := hr.realm.objs_size; omega, fun _ => .inl (by omega), fun _ => .inl (by omega), ?_, ?_, ?_, ?_⟩
    · intro y hy hoy _ e
      exact absurd e (Nat.ne_of_lt (Nat.lt_of_lt_of_le (hold y hy hoy).1 hfr))
    · intro _ p hp e
      exact absurd e.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_of_obj? (hr.temps p hp).1) hfr))
    · intro r hrr e
      have := (hr.recv r hrr).2.2.2.1.lt (isObj_of_inst (hr.recv r hrr).2.1)
      lomega
    · intro y hy hm
      rw [hr.fieldLocs_eq hx1.obj hy] at hm
      have := hr.fieldLocs_lt hy hm
      lomega
  have hnest : (Vars.val (upd s a) sl.var).isObj = true →
      NestNew Δ L (sc :: scs) s st1 sl.var (Vars.val (upd s a) sl.var) (updL L sl.var l sl.var) := by
    intro _
    rw [NestNew, hval, hLx]
    refine ⟨fun y hy hoy _ hm => ?_, fun m hm => ?_, fun _ => hnd, fun y hy m hm hm' => ?_⟩
    rotate_left 2
    · rw [hr.fieldLocs_eq hx1.obj hy] at hm
      have := hr.fieldLocs_lt hy hm
      have := hinr m hm'
      lomega
    · exact absurd ((hold y hy hoy).2 l hm) (Nat.not_lt.2 hfr)
    · have hm' := hinr m hm
      refine ⟨by have := hr.realm.objs_size; omega, fun _ => ⟨by omega, fun p hp e => ?_⟩, fun y hy hoy _ => ?_⟩
      · exact absurd e (Nat.ne_of_gt (Nat.lt_of_lt_of_le (lt_of_obj? (hr.temps p hp).1) hm'))
      · exact ⟨Nat.ne_of_lt (Nat.lt_of_lt_of_le (hold y hy hoy).1 hm'),
          fun hin => absurd ((hold y hy hoy).2 m hin) (Nat.not_lt.2 hm')⟩
  obtain ⟨r, hrE, hlk, hr'⟩ := hr1.declareAt (L' := updL L sl.var l) hsl hun (hother s a) (hrand s a) hL'
    (by
      rw [hLx, SVal.enc_obj hobj']
      obtain ⟨_, h⟩ := Nested.arrAt_dense hd l (List.mem_cons_self ..)
      exact lt_of_obj? h)
    (by rw [hval]; trivial) (fun fs h => by rw [hval] at h; cases h) hprem hnest
    (fun _ => ⟨fun m hm => by
        rcases hm with ⟨hm, -⟩ | hm
        · exact absurd hm hfv
        · rw [hval] at hm; simp [SVal.frozen, Nest.of, hfz] at hm,
      fun _ y hy m hm => by
        have hm' : FrozenAt Δ L s st y m := by
          unfold FrozenAt at hm ⊢
          rwa [(hr.deps_eq hx1.obj hx1.intrinsics hy).2.1] at hm
        have hlt := hr.frozenAt_lt hy hm'
        rw [hLx, hval]
        exact ⟨fun e => absurd (e ▸ hfr) (Nat.not_le.2 hlt), fun hin => absurd (hinr m hin) (Nat.not_le.2 hlt),
          by simp [SVal.fieldLocs]⟩⟩)
    (.inl hpin)
  rw [SVal.enc_obj hobj', hLx] at hr'
  exact bindPattern_ident hrE hlk (evalDecls_nil ⟨_, hr'⟩)

end nest

end JS.Shallow
