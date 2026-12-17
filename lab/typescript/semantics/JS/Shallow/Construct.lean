import JS.Shallow.Nested
import JS.Shallow.Math
import JS.Shallow.Alloc

/-!
# Array construction

`Array(n)` and `new Array(n)` allocate an array of length `n` without elements, through the
realm's `Array` constructor, which the global `Array` names; `.fill(v)` on it puts `v` at each
index. `ArrayEnv`: from the closure's environment, `Array` names the constructor, and the realm's
`Array.prototype` has the built-ins `fill` and `map`. The global `Infinity` is a constant of the
global environment (`InfinityEnv`).
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)
open Builtins.Array Builtins.Object

/-! ## Arrays with a prefix of elements -/

/-- The object at `l` is an array of length `n` whose first elements are `vals`, with the realm's
`Array.prototype`. -/
def PrefixArray (s : State) (l : Loc) (n : Nat) (vals : List Value) : Prop :=
  s.obj? l = some (arrayPrefix s.intrinsics.arrayPrototype n vals)

theorem ObjWF.arrayPrefix {s : State} {p l n : Nat} {vals : List Value} (hp : p < l) (hn : n ≤ 2^32 - 1)
    (hv : ∀ v ∈ vals, v.Valid s) : ObjWF s l (JS.Logic.arrayPrefix p n vals) :=
  ⟨fun q hq => by simp [JS.Logic.arrayPrefix] at hq; subst hq; exact hp, denseProps_valid hv, hn⟩

section prefixArrays

variable {s : State} {l : Loc} {n : Nat} {vals : List Value} {call : CallFn}

theorem PrefixArray.findPropertyP_next (hw : World s) (h : PrefixArray s l n vals)
    (hs : vals.length < 2^32 - 1) : findPropertyP s l (.ofNat vals.length) = some none := by
  rw [findPropertyP_proto h (arrayPrefix_ownProperty_beyond (by omega) (Nat.le_refl _) hs) rfl rfl
    (hw.proto_lt h rfl)]
  exact findPropertyP_arrayPrototype_index hw hs

/-- [[Set]] of the next index of an array with a prefix of elements, inside its length. -/
theorem run_objSet_next (hw : World s) (h : PrefixArray s l n vals) {v : Value} (hs : vals.length < n)
    (hn : n ≤ 2^32 - 1) :
    run (objSet call l (.ofNat vals.length) v (.object l)) s =
      (.ok true, { s with objs := s.objs.set! l (arrayPrefix s.intrinsics.arrayPrototype n (vals ++ [v])) }) := by
  have hs' : vals.length < 2^32 - 1 := by omega
  have hown := arrayPrefix_ownProperty_beyond (p := s.intrinsics.arrayPrototype) (n := n) (vals := vals)
    (by omega) (Nat.le_refl _) hs'
  have hc := run_createDataProperty_next (call := call) (v := v) h hs'
  have hmax : max n (vals.length + 1) = n := by omega
  rw [hmax] at hc
  simp only [Array.set!_eq_setIfInBounds] at hc ⊢
  simp [objSet, setWithOwnDescriptor, run_bind, run_getObj h, run_findProperty (h.findPropertyP_next hw hs'),
    run_getOwnProperty h (by rfl), hown, hc]

theorem PrefixArray.getPropP_length (h : PrefixArray s l n vals) :
    getPropP s l (.string lengthKey) = some (.number (.ofNat n)) := by
  rw [getPropP, findPropertyP_own h arrayPrefix_ownProperty_length]; rfl

theorem run_lengthOfArrayLike_prefix (h : PrefixArray s l n vals) (hn : n ≤ 2^32 - 1) :
    run (lengthOfArrayLike call l) s = (.ok n, s) := by
  simp [lengthOfArrayLike, run_bind, run_getProp h.getPropP_length, run_toLength_ofNat (show n ≤ 2^53 - 1 by omega)]

theorem run_relativeIndex_undefined {len : Nat} : run (relativeIndex call .undefined len) s = (.ok 0, s) := by
  simp [relativeIndex, integer, toNumber]
  rfl

/-- `a.fill(v)` on an array of length `n` without elements puts `v` at each index. -/
theorem run_fill {realm : State} (hrw : World realm) (hx : Extends realm s) (hl : realm.objs.size ≤ l)
    (hw : World s) (h : PrefixArray s l n []) (hn : n ≤ 2^32 - 1) {v : Value} (hv : v.Valid s) :
    run (fill call (.object l) [v]) s =
      (.ok (.object l), { s with objs := s.objs.set! l (arrayPrefix s.intrinsics.arrayPrototype n (List.replicate n v)) }) := by
  let st : Nat → State := fun k => { s with objs := s.objs.set! l (arrayPrefix s.intrinsics.arrayPrototype n (List.replicate k v)) }
  have hlt := lt_of_obj? h
  have hst : ∀ k, k ≤ n → World (st k) ∧ PrefixArray (st k) l n (List.replicate k v) := by
    intro k hk
    have hwf : ObjWF s l (arrayPrefix s.intrinsics.arrayPrototype n (List.replicate k v)) :=
      ObjWF.arrayPrefix (hw.proto_lt h rfl) hn (fun w hw' => by rw [List.eq_of_mem_replicate hw']; exact hv)
    refine ⟨(World.setObj hrw hx hw.cells hl hwf).1, ?_⟩
    simp [PrefixArray, st, hlt]
  have h0 : st 0 = s := by
    simp only [st, List.replicate_zero]
    have := setIfInBounds_self (a := s.objs) (i := l) h
    simp only [Array.set!_eq_setIfInBounds, this]
  have hstep : ∀ i, i < n → run ((fun i (_ : PUnit.{1}) => do
      putIndex call l i v
      pure (ForInStep.yield PUnit.unit) : Nat → PUnit → M (ForInStep PUnit)) (0 + i) ⟨⟩) (st i) =
      (.ok (.yield ⟨⟩), st (i + 1)) := by
    intro i hi
    obtain ⟨hwi, hpi⟩ := hst i (by omega)
    have := run_objSet_next (call := call) (v := v) hwi hpi (by simpa using hi) hn
    simp only [List.length_replicate] at this
    simp only [Nat.zero_add, putIndex, Builtins.Object.set, run_bind, this]
    simp [st, List.replicate_succ']
  have hloop := run_forIn_range' (fun i (_ : PUnit.{1}) => do
      putIndex call l i v
      pure (ForInStep.yield PUnit.unit) : Nat → PUnit → M (ForInStep PUnit)) n 0 st hstep
  rw [h0] at hloop
  simp only [fill, toObject, pure_bind]
  rw [run_bind_ok (run_lengthOfArrayLike_prefix h hn)]
  simp only [arg, List.getD, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none, BEq.rfl, ↓reduceIte,
    List.getElem?_cons_zero, Option.getD_some]
  rw [run_bind_ok run_relativeIndex_undefined]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [run_bind_ok hloop]
  rfl

/-- [[Set]] of an array's `length` to a length at least its own. -/
theorem run_objSet_length_grow {p m : Nat} (ho : s.obj? l = some (arrayPrefix p m vals)) (hmn : m ≤ n)
    (hn : n < 2^32) :
    run (objSet call l (.string lengthKey) (.number (.ofNat n)) (.object l)) s =
      (.ok true, { s with objs := s.objs.set! l (arrayPrefix p n vals) }) := by
  have hu := Number.toUint32Nat_ofNat hn
  have he := Number.equal_ofNat (a := n) (b := n) (by omega) (by omega)
  have hf := findPropertyP_own ho (arrayPrefix_ownProperty_length (p := p) (n := m) (vals := vals))
  simp [objSet, setWithOwnDescriptor, run_bind, run_findProperty hf, getOwnProperty?,
    run_getObj ho, arrayPrefix_ownProperty_length, defineOwnProperty, arraySetLength, hu, he,
    validateAndApply, Descriptor.isAccessor, Descriptor.isData, setObj, run_map, Id.run, toNumber, hmn]
  simp [arrayPrefix]

/-- `Array(n)` with the prototype `proto`: an array of length `n` without elements. -/
theorem run_create_length {proto : Loc} (hn : n < 2^32) :
    run (Builtins.Array.create proto call [.number (.ofNat n)]) s =
      (.ok (.object s.objs.size), { s with objs := s.objs.push (arrayPrefix proto n []) }) := by
  have hu := Number.toUint32Nat_ofNat hn
  have he := Number.equal_ofNat (a := n) (b := n) (by omega) (by omega)
  have ho : ({ s with objs := s.objs.push (arrayPrefix proto 0 []) } : State).obj? s.objs.size =
      some (arrayPrefix proto 0 []) := by simp
  have hg := run_objSet_length_grow (call := call) (n := n) ho (Nat.zero_le _) hn
  simp only [Array.set!_eq_setIfInBounds, push_setIfInBounds] at hg
  simp [Builtins.Array.create, arrayCreateWith, run_bind, run_allocObj, hu, he, setLength,
    Builtins.Object.set, show ¬ (0 : Nat) > 4294967295 by omega]
  rw [show ({ kind := ObjKind.array 0 true, proto := some proto } : Obj) = arrayPrefix proto 0 [] from rfl, hg]
  simp

theorem PrefixArray.getPropP_method (hw : World s) (h : PrefixArray s l n vals)
    (hs : vals.length ≤ 2^32 - 1) {key : PropertyKey} {name : String} (hkey : key.isArrayIndex? = none)
    (hlen : key ≠ .string lengthKey) {ap : Obj} (hap : s.obj? s.intrinsics.arrayPrototype = some ap)
    (hm : HasBuiltinMethod s ap key name) :
    ∃ f fo, getPropP s l key = some (.object f) ∧ s.obj? f = some fo ∧ fo.kind = .builtin name := by
  obtain ⟨f, w, e, c, fo, hp, hf, hk⟩ := hm
  refine ⟨f, fo, ?_, hf, hk⟩
  rw [getPropP, findPropertyP_proto h (arrayPrefix_ownProperty_other hs hkey hlen) rfl rfl (hw.proto_lt h rfl),
    findPropertyP_own hap hp]; rfl

end prefixArrays

/-! ## The realm's `Array` and the global `Infinity` -/

/-- An object that is not a module namespace object. -/
def NotNamespace (o : Obj) : Prop := (match o.kind with | .moduleNamespace .. => false | _ => true) = true

/-- The object `ao` is the realm's `Array` constructor, whose `prototype` is `Array.prototype`,
which has the built-ins `fill` and `map`. -/
def ArrayRealm (s : State) (ao : Loc) : Prop :=
  (∃ o w e c, s.obj? ao = some o ∧ o.kind = .builtin "Array" ∧
    o.ownProperty? (ofString "prototype") = some (.data (.object s.intrinsics.arrayPrototype) w e c)) ∧
  ∃ ap, s.obj? s.intrinsics.arrayPrototype = some ap ∧ NotNamespace ap ∧
    HasBuiltinMethod s ap (ofString "fill") "Array.prototype.fill" ∧
    HasBuiltinMethod s ap (ofString "map") "Array.prototype.map"

/-- From the closure's environment `menv` of `s₀`, `Array` names `ao`, the realm's constructor. -/
def ArrayEnv (s₀ : State) (menv : EnvLoc) (realm : State) (ao : Loc) : Prop :=
  lookupVar s₀ menv "Array" = some (.object ao) ∧ ArrayRealm realm ao

/-- From the closure's environment `menv` of `s`, `Infinity` is the Number `+∞`. -/
def InfinityEnv (s : State) (menv : EnvLoc) : Prop :=
  lookupVar s menv "Infinity" = some (.number .posInf)

/-- From the closure's environment, `NaN` is the canonical Number NaN. -/
def NaNEnv (s : State) (menv : EnvLoc) : Prop :=
  lookupVar s menv "NaN" = some (.number .nan)

theorem ArrayRealm.kept {s s' : State} {ao : Loc} (h : ArrayRealm s ao) (hx : Kept s s') : ArrayRealm s' ao := by
  obtain ⟨⟨o, w, e, c, ho, hk, hp⟩, ap, hap, hns, hf, hm⟩ := h
  refine ⟨⟨o, w, e, c, (hx.obj ao (lt_of_obj? ho)).trans ho, hk, by rw [hx.intrinsics]; exact hp⟩, ap, ?_, hns,
    hf.extend hx, hm.extend hx⟩
  rw [hx.intrinsics]; exact (hx.obj _ (lt_of_obj? hap)).trans hap

theorem lookupVar_keepsBut {s s' : State} {owned : List Loc} {menv : EnvLoc} {x : String} {v : Value}
    (h : lookupVar s menv x = some v) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size) :
    lookupVar s' menv x = some v := by
  unfold lookupVar at h ⊢
  rw [lookupBinding_envs_eq hk.env hm]
  exact h

theorem ArrayEnv.keepsBut {s s' realm : State} {menv : EnvLoc} {ao : Loc} {owned : List Loc}
    (h : ArrayEnv s menv realm ao) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size) :
    ArrayEnv s' menv realm ao :=
  ⟨lookupVar_keepsBut h.1 hk hm, h.2⟩

theorem InfinityEnv.keepsBut {s s' : State} {menv : EnvLoc} {owned : List Loc}
    (h : InfinityEnv s menv) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size) : InfinityEnv s' menv :=
  lookupVar_keepsBut h hk hm

theorem NaNEnv.keepsBut {s s' : State} {menv : EnvLoc} {owned : List Loc}
    (h : NaNEnv s menv) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size) : NaNEnv s' menv :=
  lookupVar_keepsBut h hk hm

theorem lookupValue_of_lookupVar {s : State} {env : EnvLoc} {x : String} {v : Value}
    (h : lookupVar s env x = some v) : lookupValue s env x = some v := by
  unfold lookupVar at h; unfold lookupValue
  cases hb : lookupBinding s env x with
  | none => simp [hb] at h
  | some p => simp only [hb, Option.bind_some] at h; simp [h]

section rep

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- A global of the closure's environment that no scope binds. -/
theorem RepL.lookupGlobal {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State}
    (h : RepL Δ L (E :: es) scs s st) {x : String} {v : Value} (hl : lookupVar Δ.s₀ Δ.menv x = some v)
    (hn : x ∉ names scs) (ha : x ≠ "arguments") : lookupVar st E x = some v := by
  unfold lookupVar at hl ⊢
  rw [h.chain.lookupBinding_outer h.menv_lt_fenv hn ha, lookupBinding_envs_eq h.keeps.env h.menv]
  exact hl

/-- `Infinity`. -/
theorem pure_infinity (hI : InfinityEnv Δ.s₀ Δ.menv) (hn : "Infinity" ∉ names scs) :
    SimPure Δ scs (.ident "Infinity") (fun (_ : σ) => some Number.posInf) := by
  intro L E es s st c hr hc
  cases hc
  exact ⟨by simpa [evalP, Enc.enc] using hr.lookupGlobal hI hn (by decide), trivial⟩

/-- Reading the numeric global `NaN`. -/
theorem pure_nan (hN : NaNEnv Δ.s₀ Δ.menv) (hn : "NaN" ∉ names scs) :
    SimPure Δ scs (.ident "NaN") (fun (_ : σ) => some Number.nan) := by
  intro L E es s st c hr hc
  cases hc
  exact ⟨by simpa [evalP, Enc.enc] using hr.lookupGlobal hN hn (by decide), trivial⟩

end rep

/-! ## Evaluating `Array(n)`, `new Array(n)` and `.fill(v)` -/

set_option maxRecDepth 100000 in
/-- The built-in `Array` is the first of `Array`'s built-ins. -/
theorem findBuiltin_Array : ∃ b, findBuiltin "Array" = some b ∧ Builtins.Array.builtins.head? = some b :=
  ⟨_, rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem findBuiltin_fill :
    findBuiltin "Array.prototype.fill" = some { name := "Array.prototype.fill", call := fun _ => fill } := rfl

/-- `Array(n)` or `new Array(n)`. -/
def arrayCtorExpr (isNew : Bool) (e : Expr) : Expr :=
  if isNew then .new (.ident "Array") [.expr e] else .call (.ident "Array") [.expr e]

section eval

variable {s : State} {env : EnvLoc}

theorem total_call_tail' {c : Nat → M (List Value)} {g : Nat → List Value → M Value}
    {f : Value} {Q : Post Value}
    (h : Total c ⟨fun argv s1 => Callable s1 f ∧ Total (fun k => g k argv) Q s1, Q.throw⟩ s) :
    Total (fun k => c k >>= fun argv =>
      (do unless ← isCallable f do JS.throwError .type "Value is not a function"
          g k argv)) Q s := by
  apply Total.bind
  refine Total.mono h (fun argv s1 ⟨hc, ht⟩ => ?_) (fun _ _ h => h)
  refine Total.bind_run (fun _ => run_isCallable hc) ?_
  simpa using ht

/-- A call of a method found as a data property of the object an expression evaluates to, in the
state after that evaluation. -/
theorem evalExpr_call_member_conv {obj : Expr} {name : String} {args : List ArrayElem} {l : Loc}
    {f : Value} {s1 : State} {Q : Post Value} (hobj : Converges (evalExpr · env obj) s (.ok (.object l), s1))
    (hf : getPropP s1 l (ofString name) = some f)
    (h : Total (evalArgs · env args) (Q.call f (.object l)) s1) :
    Total (evalExpr · env (.call (.member obj name) args)) Q s := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]
  apply Total.bind
  refine ⟨_, hobj, ?_⟩
  show Total _ Q s1
  conv => enter [1, k]; simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_toPropertyKey (key := .string (ofString name)) rfl) ?_
  refine Total.bind_run (fun _ => run_getPropOf hf) ?_
  exact total_call_tail' (Total.mono h.succ (fun _ _ ⟨hc, ht⟩ => ⟨hc, ht.succ⟩) (fun _ _ h => h))

theorem Converges.of_total_ok {α : Type} {c : Nat → M α} {a : α} {s' : State}
    (h : Total c ⟨fun a' s'' => a' = a ∧ s'' = s', fun _ _ => False⟩ s) : Converges c s (.ok a, s') := by
  obtain ⟨⟨r, s''⟩, hc, hq⟩ := h
  rcases r with e | a'
  · cases e <;> cases hq
  · obtain ⟨rfl, rfl⟩ := hq; exact hc

theorem converges_arrayCtor {isNew : Bool} {eN : Expr} {n : Nat} {ao : Loc}
    (hA : lookupVar s env "Array" = some (.object ao)) (hR : ArrayRealm s ao)
    (hN : evalP s env eN = some (.number (.ofNat n))) (hn : n < 2^32) :
    Converges (evalExpr · env (arrayCtorExpr isNew eN)) s
      (.ok (.object s.objs.size), { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n []) }) := by
  obtain ⟨⟨o, w, e, c, ho, hk, hp⟩, ap, hap, hns, -⟩ := hR
  have hargs := converges_args₁ (evalP_converges eN hN)
  have hrun : ∀ (call : CallFn) (proto : Loc), proto = s.intrinsics.arrayPrototype →
      run (create proto call [.number (.ofNat n)]) s =
        (.ok (.object s.objs.size), { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n []) }) := by
    rintro call proto rfl; exact run_create_length hn
  obtain ⟨b, hb, hb'⟩ := findBuiltin_Array
  simp only [Builtins.Array.builtins, List.head?_cons, List.cons_append, Option.some.injEq] at hb'
  subst hb'
  cases isNew with
  | false =>
    refine Converges.of_total_ok (evalExpr_call_ident (lookupValue_of_lookupVar hA) ?_)
    refine Total.of_converges hargs ⟨⟨ao, o, rfl, ho, .inr ⟨_, hk⟩⟩, ?_⟩
    refine callFunction_builtin ho hk hb ?_
    refine Total.of_forall (o := (.ok _, _)) (fun k => ?_) ⟨rfl, rfl⟩
    simp [intrinsics, run_bind, hrun]
  | true =>
    have hp' : getPropP s ao (ofString "prototype") = some (.object s.intrinsics.arrayPrototype) := by
      rw [getPropP, findPropertyP_own ho hp]; rfl
    refine Converges.of_total_ok ?_
    apply Total.of_succ
    conv => enter [1, k]; simp only [arrayCtorExpr, ↓reduceIte, evalExpr]
    apply Total.bind
    refine Total.of_converges (evalP_converges (.ident "Array") (by simpa [evalP] using hA)) ?_
    apply Total.bind
    refine Total.of_converges hargs ?_
    apply Total.of_succ
    refine Total.of_forall (o := (.ok _, _)) (fun k => ?_) ⟨rfl, rfl⟩
    have hcp : run (checkPrototype s.intrinsics.arrayPrototype) s = (.ok (), s) := by
      simp only [NotNamespace] at hns
      simp only [checkPrototype, run_bind, run_getObj hap]
      cases hka : ap.kind <;> simp_all
    simp [isConstructor, run_bind, run_getObj ho, hk, hb, construct, intrinsics, getPrototypeFromConstructor,
      run_getProp hp', hcp, hrun]

end eval

/-- `Array(n).fill(v)` or `new Array(n).fill(v)` in any environment: a new array of `n` copies of
`v`, which `eV` evaluates to once the array is allocated. -/
theorem converges_fill {s realm : State} {env : EnvLoc} (hrw : World realm) (hx : Extends realm s)
    (hw : World s) {isNew : Bool} {eN eV : Expr} {n : Nat} {v : Value} {ao : Loc}
    (hA : lookupVar s env "Array" = some (.object ao)) (hR : ArrayRealm s ao)
    (hN : evalP s env eN = some (.number (.ofNat n))) (hn : n < 2^32)
    (hV : evalP { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n []) } env eV = some v)
    (hv : v.Valid s) :
    Converges (evalExpr · env (.call (.member (arrayCtorExpr isNew eN) "fill") [.expr eV])) s
      (.ok (.object s.objs.size), { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n (List.replicate n v)) }) := by
  have hconv := converges_arrayCtor (isNew := isNew) hA hR hN hn
  have hpl : s.intrinsics.arrayPrototype < s.objs.size := by
    obtain ⟨ap, hap, -⟩ := hR.2; exact lt_of_obj? hap
  have hwf1 : ObjWF { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n []) }
      s.objs.size (arrayPrefix s.intrinsics.arrayPrototype n []) :=
    ObjWF.arrayPrefix hpl (by omega) (by simp)
  have hw1 := hw.pushObj hwf1
  have hx1 : Extends s { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n []) } :=
    Extends.pushObj _
  have hp1 : PrefixArray { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n []) }
      s.objs.size n [] := by simp [PrefixArray]
  obtain ⟨ap, hap, -, hfill, -⟩ := hR.2
  have hap1 : ({ s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n []) } : State).obj?
      s.intrinsics.arrayPrototype = some ap := by
    rw [hx1.obj _ (lt_of_obj? hap)]; exact hap
  obtain ⟨f, fo, hf, hfo, hk⟩ := hp1.getPropP_method hw1 (by simp) (key := .string (ofString "fill"))
    (by decide) (by decide) hap1 (hfill.extend hx1.kept)
  refine Converges.of_total_ok (evalExpr_call_member_conv hconv hf ?_)
  refine Total.of_converges (converges_args₁ (evalP_converges eV hV)) ⟨⟨f, fo, rfl, hfo, .inr ⟨_, hk⟩⟩, ?_⟩
  refine callFunction_builtin hfo hk findBuiltin_fill ?_
  refine Total.of_forall (o := (.ok _, _)) (fun _ => run_fill hrw (hx.trans hx1)
    (Nat.le_trans hx.objs_size (Nat.le_refl _)) hw1 hp1 (by omega) (hv.mono hx1.objs_size)) ?_
  refine ⟨rfl, ?_⟩
  simp [Array.set!_eq_setIfInBounds, push_setIfInBounds]

/-- The state after `Array(n).fill(v)` is a world that extends the state before it. -/
theorem fill_world {s : State} (hw : World s) {n : Nat}
    {v : Value} (hn : n < 2^32) (hv : v.Valid s) (hpl : s.intrinsics.arrayPrototype < s.objs.size) :
    World { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n (List.replicate n v)) } ∧
      Extends s { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype n (List.replicate n v)) } := by
  refine ⟨hw.pushObj (ObjWF.arrayPrefix hpl (by omega) fun w hw' => ?_), Extends.pushObj _⟩
  rw [List.eq_of_mem_replicate hw']; exact hv.mono (by simp)

/-- `n` copies of `v` for an integer `n` that is an array length, stuck otherwise. -/
@[inline] def fillA {α : Type} (n : Int) (v : α) : Option (Array α) :=
  if 0 ≤ n ∧ n < 2^32 then some (Array.replicate n.toNat v) else none

section fill

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

theorem RepL.arrayRealm {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State} {ao : Loc}
    (h : RepL Δ L (E :: es) scs s st) (hA : ArrayEnv Δ.s₀ Δ.menv Δ.realm ao) (hn : "Array" ∉ names scs) :
    lookupVar st E "Array" = some (.object ao) ∧ ArrayRealm st ao :=
  ⟨h.lookupGlobal hA.1 hn (by decide), hA.2.kept h.realm.kept⟩

/-- `Array(n).fill(v)` or `new Array(n).fill(v)`: a new array of `n` copies of `v`. -/
theorem simObj_fill {α : Type} [Prim α] {ao : Loc} (hA : ArrayEnv Δ.s₀ Δ.menv Δ.realm ao)
    (hn : "Array" ∉ names scs) (isNew : Bool) {eN eV : Expr} {fN : σ → Option Int} {fV : σ → Option α}
    (hN : SimPure Δ scs eN fN) (hV : SimPure Δ scs eV fV) :
    SimObj Δ scs (.call (.member (arrayCtorExpr isNew eN) "fill") [.expr eV])
      (fun s => (fN s).bind fun n => (fV s).bind fun v => fillA n v) false := by
  intro L E es s st a hr ha
  simp only [Option.bind_eq_some_iff] at ha
  obtain ⟨n, hnv, v, hvv, ha⟩ := ha
  simp only [fillA] at ha
  split at ha
  case isFalse => cases ha
  cases ha
  rename_i hb
  obtain ⟨evN, -⟩ := hN L E es s st n hr hnv
  obtain ⟨hA', hR⟩ := hr.arrayRealm hA hn
  have hkey : (Enc.enc n : Value) = .number (.ofNat n.toNat) := by
    simp [Enc.enc, Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  have hpl : st.intrinsics.arrayPrototype < st.objs.size := by
    obtain ⟨ap, hap, -⟩ := hR.2; exact lt_of_obj? hap
  have hr1 := hr.extend (hr.world.pushObj (ObjWF.arrayPrefix (n := n.toNat) (vals := []) hpl (by omega) (by simp)))
    (Extends.pushObj (s := st) (arrayPrefix st.intrinsics.arrayPrototype n.toNat [])) rfl
  obtain ⟨evV, -⟩ := hV L E es s _ v hr1 hvv
  refine Total.of_converges (converges_fill hr.realmWorld hr.realm hr.world (isNew := isNew) hA' hR (by rw [evN, hkey])
    (show n.toNat < 2^32 by omega) evV (Prim.valid v _)) ?_
  obtain ⟨hw2, hx2⟩ := fill_world hr.world (show n.toNat < 2^32 by omega) (Prim.valid v st) hpl
  refine ⟨hw2, hx2, rfl, st.objs.size, rfl, ?_, .inl (Nat.le_refl _)⟩
  show DenseArray _ _ _
  simp [DenseArray, denseArray, Array.toList_replicate, List.map_replicate]

end fill

end JS.Shallow
