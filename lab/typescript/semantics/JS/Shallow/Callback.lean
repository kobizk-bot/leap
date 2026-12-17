import JS.Shallow.Alloc
import JS.Shallow.Str
import JS.Shallow.Destructure
import JS.Shallow.ForOf
import JS.Shallow.Hoare

/-!
# Callbacks and the array methods that call them

`Callback s₀ owned l m`: the closure at `l` implements the total model `m : α → β` from every
world that keeps the state `s₀` except the objects `owned`. Called with any receiver and
arguments whose prefix encodes the tuple `a` (`Args`: primitives by their encodings, arrays of
primitives by objects holding them), it returns the encoding of `m a` and extends the state it
was called in. A function's callback parameter is linked under this hypothesis, and an arrow
function passed as an argument is certified to satisfy it from the simulation of its body.

`ElemCallback`, `ReduceCallback` and `StepCallback` are the calls `Array.prototype` methods make:
the element, its index and the array, with the accumulator for `reduce`, and with an invariant on
the world for `forEach`, whose callback may have effects. `Callback.elem1`, `elem2`, `elem3`,
`reduce2` and `reduce3` derive the first two from a `Callback` with one to three parameters.

The models of the methods read the index: `filterI`, `mapI`, `someI`, `everyI`, `findI`,
`findIndexI`, `reduceI` and `stepUpTo`; `includesA` and `indexOfA` compare elements by
SameValueZero and strict equality. `total_filter`, `total_map`, `total_some`, `total_every`,
`total_find`, `total_findIndex`, `total_reduce`, `total_forEach`, `total_includes` and
`total_indexOf` link each to the built-in's deep semantics (`JS.Builtins.Array`), with the
callback calls in the order of the specification: one per index, ascending, stopping at the first
selected element for `some`, `every`, `find` and `findIndex`.
-/

namespace JS.Shallow

open JS.Logic

theorem Total.forIn_range' {β : Type} (f : Nat → Nat → β → M (ForInStep β)) {Q : Post β}
    (I : Nat → β → State → Prop) :
    ∀ (n a : Nat) (b : β) (s : State), I 0 b s →
      (∀ i b s, i < n → I i b s → Total (fun k => f k (a + i) b)
        ⟨fun r s' => match r with | .yield b' => I (i + 1) b' s' | .done b' => Q.ok b' s', Q.throw⟩ s) →
      (∀ b s, I n b s → Q.ok b s) →
      Total (fun k => forIn (List.range' a n) b (f k)) Q s := by
  intro n
  induction n generalizing I with
  | zero => intro a b s h0 _ hend; exact Total.pure (hend b s h0)
  | succ n ih =>
    intro a b s h0 hstep hend
    simp only [List.range'_succ, List.forIn_cons]
    refine Total.bind (Total.mono (hstep 0 b s (by omega) h0) (fun r s' hr => ?_) (fun _ _ h => h))
    cases r with
    | done b' => exact Total.pure hr
    | yield b' =>
      exact ih (fun i b s => I (i + 1) b s) (a + 1) b' s' hr
        (fun i b s hi hI => by rw [show a + 1 + i = a + (i + 1) by omega]; exact hstep (i + 1) b s (by omega) hI)
        hend

theorem Total.succ {α : Type} {c : Nat → M α} {Q : Post α} {s : State} (h : Total c Q s) :
    Total (fun k => c (k + 1)) Q s := by
  obtain ⟨o, hc, hq⟩ := h
  exact ⟨o, hc.succ, hq⟩

theorem KeepsBut.trans_nil {s s' s'' : State} {owned : List Loc} (h : KeepsBut s s' owned)
    (h' : KeepsBut s' s'' []) : KeepsBut s s'' owned :=
  h.trans ⟨h'.objs_size, h'.envs_size, fun l hl _ => h'.obj l hl (by simp), h'.env, h'.intrinsics, h'.globalEnv, h'.proto⟩

theorem KeepsBut.nil_owned {s s' : State} {owned : List Loc} (h : KeepsBut s s' []) : KeepsBut s s' owned :=
  ⟨h.objs_size, h.envs_size, fun l hl _ => h.obj l hl (by simp), h.env, h.intrinsics, h.globalEnv, h.proto⟩

/-- A later world that keeps every cell of the state and its host. -/
structure ExtendsH (s s' : State) : Prop extends Extends s s' where
  host : s'.host = s.host

theorem ExtendsH.refl (s : State) : ExtendsH s s := ⟨Extends.refl s, rfl⟩

theorem ExtendsH.trans {s s' s'' : State} (h : ExtendsH s s') (h' : ExtendsH s' s'') : ExtendsH s s'' :=
  ⟨h.toExtends.trans h'.toExtends, h'.host.trans h.host⟩

theorem ExtendsH.pushObj {s : State} (o : Obj) : ExtendsH s { s with objs := s.objs.push o } :=
  ⟨Extends.pushObj o, rfl⟩

theorem ExtendsH.pushEnv {s : State} (r : EnvRec) : ExtendsH s { s with envs := s.envs.push r } :=
  ⟨Extends.pushEnv r, rfl⟩

theorem RepL.extendH {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {Es : List EnvLoc}
    {scs : List (Scope ν)} {s : σ} {st st' : State} (h : RepL Δ L Es scs s st) (hw : World st')
    (hx : ExtendsH st st') : RepL Δ L Es scs s st' :=
  h.extend hw hx.toExtends hx.host

/-! ## Callbacks -/

/-- An argument of a callback: a primitive is its encoding, an array of primitives an object
holding its elements. -/
class Arg (α : Type) where
  rel : State → α → Value → Prop
  kept : ∀ {st st' : State} {a : α} {v : Value}, Kept st st' → rel st a v → rel st' a v

instance (priority := low) {α : Type} [Prim α] : Arg α :=
  ⟨fun _ a v => v = Enc.enc a, fun _ h => h⟩

instance {α : Type} [Prim α] : Arg (Array α) :=
  ⟨fun st a v => ∃ l, v = .object l ∧ DenseArray st l (a.toList.map Enc.enc),
   fun hk ⟨l, hv, hd⟩ => ⟨l, hv, hd.kept hk⟩⟩

/-- The arguments of a callback, a tuple of its parameters' values: a prefix of the argument list
encodes them. -/
class Args (α : Type) where
  rel : State → α → List Value → Prop

instance (priority := low) {α : Type} [Arg α] : Args α :=
  ⟨fun st a vs => ∃ v rest, vs = v :: rest ∧ Arg.rel st a v⟩

instance {α β : Type} [Arg α] [Args β] : Args (α × β) :=
  ⟨fun st p vs => ∃ v rest, vs = v :: rest ∧ Arg.rel st p.1 v ∧ Args.rel st p.2 rest⟩

/-- The closure at `l` implements the callback model `m` from every world that keeps the state
`s₀` except the objects `owned`: called with arguments that encode `a` and any receiver, it
returns the encoding of `m a` and keeps every cell. -/
structure Callback {α β : Type} [Args α] [Prim β] (s₀ : State) (owned : List Loc) (l : Loc) (m : α → β) :
    Prop where
  closure : ∃ o c, s₀.obj? l = some o ∧ o.kind = .closure c
  not_owned : l ∉ owned
  call : ∀ s, World s → KeepsBut s₀ s owned → ∀ a vs thisV, Args.rel s a vs → thisV.Valid s →
    (∀ v ∈ vs, v.Valid s) →
    Total (callFunction · (.object l) thisV vs)
      ⟨fun v s' => v = Enc.enc (m a) ∧ World s' ∧ ExtendsH s s', fun _ _ => False⟩ s

section callback

variable {α β : Type} [Args α] [Prim β] {s₀ s : State} {owned : List Loc} {l : Loc} {m : α → β}

theorem Callback.closure_at (h : Callback s₀ owned l m) (hk : KeepsBut s₀ s owned) :
    ∃ o c, s.obj? l = some o ∧ o.kind = .closure c := by
  obtain ⟨o, c, ho, hc⟩ := h.closure
  exact ⟨o, c, (hk.obj l (lt_of_obj? ho) h.not_owned).trans ho, hc⟩

/-- A callback of a state is one of every later state that keeps it. -/
theorem Callback.later (h : Callback s₀ owned l m) (hk : KeepsBut s₀ s owned) : Callback s owned l m :=
  ⟨h.closure_at hk, h.not_owned, fun s' hw hk' => h.call s' hw (hk.trans hk')⟩

/-- A callback is one for fewer owned objects. -/
theorem Callback.nil (h : Callback s₀ owned l m) : Callback s₀ [] l m :=
  ⟨h.closure, by simp, fun s' hw hk => h.call s' hw hk.nil_owned⟩

end callback

/-- The calls of an array method of the array `xs` at `a`: the callback at `l` called with the
element at `k`, `k` and the array returns the encoding of `f xs[k] k`. -/
def ElemCallback {α β : Type} [Prim α] [Prim β] (s₀ : State) (l a : Loc) (xs : Array α)
    (f : α → Nat → β) : Prop :=
  (∃ o c, s₀.obj? l = some o ∧ o.kind = .closure c) ∧
  ∀ s, World s → KeepsBut s₀ s [] → DenseArray s a (xs.toList.map Enc.enc) → ∀ k (hk : k < xs.size) thisV,
    thisV.Valid s →
    Total (callFunction · (.object l) thisV [Enc.enc xs[k], .number (.ofNat k), .object a])
      ⟨fun v s' => v = Enc.enc (f xs[k] k) ∧ World s' ∧ ExtendsH s s', fun _ _ => False⟩ s

section elem

variable {α β : Type} [Prim α] [Prim β] {s₀ : State} {l a : Loc} {xs : Array α}

theorem Callback.elem1 {m : α → β} (h : Callback s₀ [] l m) : ElemCallback s₀ l a xs fun x _ => m x :=
  ⟨h.closure, fun s hw hk hd k hk' thisV hv => h.call s hw hk _ _ thisV ⟨_, _, rfl, rfl⟩ hv (by
    intro v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact Prim.valid _ _
    · trivial
    · exact hd.lt)⟩

theorem Callback.elem2 {m : α × Number → β} (h : Callback s₀ [] l m) :
    ElemCallback s₀ l a xs fun x k => m (x, .ofNat k) :=
  ⟨h.closure, fun s hw hk hd k hk' thisV hv => h.call s hw hk _ _ thisV
    ⟨_, _, rfl, rfl, _, _, rfl, rfl⟩ hv (by
    intro v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact Prim.valid _ _
    · trivial
    · exact hd.lt)⟩

theorem Callback.elem3 {m : α × Number × Array α → β} (h : Callback s₀ [] l m) :
    ElemCallback s₀ l a xs fun x k => m (x, .ofNat k, xs) :=
  ⟨h.closure, fun s hw hk hd k hk' thisV hv => h.call s hw hk _ _ thisV
    ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, a, rfl, hd⟩ hv (by
    intro v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact Prim.valid _ _
    · trivial
    · exact hd.lt)⟩

end elem

/-! ## Array methods with callbacks -/

section methods

variable {α β : Type} [Prim α] [Prim β]

/-- The call of the callback on the element at `i` of a dense array, as `Array.prototype` methods
make it: the element, the index and the array. -/
theorem total_elemCall {γ : Type} {s₀ st : State} {l cl : Loc} {xs : Array α} {f : α → Nat → β}
    (hcb : ElemCallback s₀ cl l xs f) (hw : World st) (hx : ExtendsH s₀ st)
    (hd : DenseArray st l (xs.toList.map Enc.enc)) {i : Nat} (hi : i < xs.size) {thisV : Value}
    (hthis : thisV.Valid st) {g : Nat → Value → Value → M γ} {Q : Post γ}
    (hg : ∀ st', World st' → ExtendsH st st' → Total (fun k => g k (Enc.enc xs[i]) (Enc.enc (f xs[i] i))) Q st') :
    Total (fun k => Builtins.Array.getIndex (callFunction (k + 1)) l i >>= fun value =>
      callValue (callFunction (k + 1)) (.object cl) thisV [value, Builtins.Array.num i, .object l] >>=
        fun mapped => g k value mapped) Q st := by
  have hlen := hd.length_le hw
  have hil : i < (xs.toList.map Enc.enc).length := by simpa using hi
  obtain ⟨o, c, ho, hc⟩ := hcb.1
  have ho' : st.obj? cl = some o := (hx.obj cl (lt_of_obj? ho)).trans ho
  refine Total.bind_run (fun _ => run_getProp (hd.getPropP_index hlen hil)) ?_
  have hval : (xs.toList.map Enc.enc)[i] = Enc.enc xs[i] := by simp
  simp only [hval, Builtins.Array.num, callValue, bind_assoc]
  refine Total.bind_run (fun _ => run_isCallable_closure ho' hc) ?_
  simp only [↓reduceIte]
  refine Total.bind (Total.succ (Total.mono (hcb.2 st hw (KeepsBut.of_extends hx.toExtends) hd i hi thisV hthis)
    (fun v st' hv => ?_) (fun _ _ h => h.elim)))
  obtain ⟨rfl, hw', hx'⟩ := hv
  exact hg st' hw' hx'

/-- `hasIndex` of an index of a dense array. -/
theorem run_hasIndex_dense {st : State} {l : Loc} {vals : List Value} (hw : World st) (hd : DenseArray st l vals)
    {i : Nat} (hi : i < vals.length) : run (Builtins.Array.hasIndex l i) st = (.ok true, st) := by
  have hfind : findPropertyP st l (.ofNat i) = some (some (.data vals[i])) :=
    findPropertyP_own hd (arrayPrefix_ownProperty_index (hd.length_le hw) hi)
  simpa [Builtins.Array.hasIndex] using run_hasProperty hd (by simp [denseArray, arrayPrefix]) hfind

/-- Defining the next index of an array the call allocated after `s₀`, of length `n`, keeps a world. -/
theorem createIndex_next {s₀ st : State} {R n : Nat} {vals : List Value} {v : Value}
    (hw₀ : World s₀) (hx : ExtendsH s₀ st) (hw : World st) (hR : st.obj? R = some (arrayPrefix st.intrinsics.arrayPrototype n vals))
    (hRge : s₀.objs.size ≤ R) (hlen : vals.length < 2^32 - 1) (hvals : ∀ w ∈ vals, w.Valid st) (hv : v.Valid st) (k : Nat) :
    let st' : State := { st with objs := st.objs.set! R (arrayPrefix st.intrinsics.arrayPrototype (max n (vals.length + 1)) (vals ++ [v])) }
    run (Builtins.Array.createIndex (callFunction k) R vals.length v) st = (.ok (), st') ∧ World st' ∧ ExtendsH s₀ st' := by
  intro st'
  have hrun := run_createDataProperty_next (call := callFunction k) (v := v) hR hlen
  refine ⟨by simp [Builtins.Array.createIndex, createDataPropertyOrThrow, run_bind, hrun, st'], ?_⟩
  have hwf : ObjWF st R (arrayPrefix st.intrinsics.arrayPrototype (max n (vals.length + 1)) (vals ++ [v])) := by
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · simp [arrayPrefix] at hq; subst hq; rw [hx.intrinsics]; exact Nat.lt_of_lt_of_le hw₀.arrayPrototype_lt hRge
    · exact denseProps_valid (fun w hw' => by
        simp only [List.mem_append, List.mem_singleton] at hw'
        rcases hw' with hw' | rfl
        · exact hvals w hw'
        · exact hv)
    · show max n (vals.length + 1) ≤ 2^32 - 1
      have := (hw.cells.objs R _ hR).kind
      simp only [KindWF, arrayPrefix] at this
      omega
  obtain ⟨hw', hx'⟩ := World.setObj hw₀ hx.toExtends hw.cells hRge hwf
  exact ⟨hw', hx', hx.host⟩

/-! ### Models -/

/-- The elements of `xs` before `i` that `f` selects, in order. -/
def filterUpTo (xs : Array α) (f : α → Nat → Bool) : Nat → Array α
  | 0 => #[]
  | i + 1 => if h : i < xs.size then (if f xs[i] i then (filterUpTo xs f i).push xs[i] else filterUpTo xs f i)
      else filterUpTo xs f i

/-- `xs.filter(f)`, with a callback that may read the index. -/
def filterI (xs : Array α) (f : α → Nat → Bool) : Array α := filterUpTo xs f xs.size

/-- The images of the elements of `xs` before `i`. -/
def mapUpTo (xs : Array α) (f : α → Nat → β) : Nat → Array β
  | 0 => #[]
  | i + 1 => if h : i < xs.size then (mapUpTo xs f i).push (f xs[i] i) else mapUpTo xs f i

/-- `xs.map(f)`, with a callback that may read the index. -/
def mapI (xs : Array α) (f : α → Nat → β) : Array β := mapUpTo xs f xs.size

/-- The first index before `i` whose element `f` selects. -/
def findIdxUpTo (xs : Array α) (f : α → Nat → Bool) : Nat → Option Nat
  | 0 => none
  | i + 1 => match findIdxUpTo xs f i with
    | some k => some k
    | none => if h : i < xs.size then (if f xs[i] i then some i else none) else none

/-- The first index whose element `f` selects. -/
def findIdxI (xs : Array α) (f : α → Nat → Bool) : Option Nat := findIdxUpTo xs f xs.size

/-- `xs.findIndex(f)`: the first index whose element `f` selects, or `-1`. -/
def findIndexI (xs : Array α) (f : α → Nat → Bool) : Int := ((findIdxI xs f).map Int.ofNat).getD (-1)

/-- `xs.find(f)`: the first element `f` selects. -/
def findI (xs : Array α) (f : α → Nat → Bool) : Option α := (findIdxI xs f).bind fun k => xs[k]?

/-- `xs.some(f)`. -/
def someI (xs : Array α) (f : α → Nat → Bool) : Bool := (findIdxI xs f).isSome

/-- `xs.every(f)`. -/
def everyI (xs : Array α) (f : α → Nat → Bool) : Bool := (findIdxI xs fun x k => !f x k).isNone

omit [Prim α] in
theorem filterUpTo_size_le (xs : Array α) (f : α → Nat → Bool) : ∀ i, (filterUpTo xs f i).size ≤ i
  | 0 => by simp [filterUpTo]
  | i + 1 => by
    have := filterUpTo_size_le xs f i
    simp only [filterUpTo]
    split
    · split <;> simp <;> omega
    · omega

omit [Prim α] [Prim β] in
theorem mapUpTo_size (xs : Array α) (f : α → Nat → β) : ∀ i, i ≤ xs.size → (mapUpTo xs f i).size = i
  | 0, _ => by simp [mapUpTo]
  | i + 1, h => by simp [mapUpTo, show i < xs.size by omega, mapUpTo_size xs f i (by omega)]

omit [Prim α] in
theorem findIdxUpTo_some {xs : Array α} {f : α → Nat → Bool} {i k : Nat} (h : findIdxUpTo xs f i = some k) :
    ∀ j, i ≤ j → findIdxUpTo xs f j = some k := by
  intro j hj
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact h
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · simp [findIdxUpTo, ih (by omega)]
    · obtain rfl : i = j + 1 := by omega
      exact h

/-! ### Links to the built-ins -/

set_option maxHeartbeats 1000000 in
theorem total_filter {s : State} {l cl : Loc} {xs : Array α} {f : α → Nat → Bool}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) (hcb : ElemCallback s cl l xs f)
    (rest : List Value) (hthis : (arg rest 0).Valid s) :
    Total (fun k => Builtins.Array.iterate "filter" (callFunction k) (.object l) (.object cl :: rest))
      ⟨fun v s' => v = .object s.objs.size ∧ DenseArray s' s.objs.size ((filterI xs f).toList.map Enc.enc) ∧
        World s' ∧ ExtendsH s s', fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  obtain ⟨o, c, ho, hc⟩ := hcb.1
  have hfind : (["find", "findIndex", "findLast", "findLastIndex"].contains "filter") = false := by decide
  apply Total.of_succ
  simp (config := { decide := true }) only [Builtins.Array.iterate, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, pure_bind, Bool.false_or, hfind]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  refine Total.bind_run (fun _ => run_isCallable_closure ho hc) ?_
  simp only [↓reduceIte, List.length_map, Array.length_toList]
  refine Total.bind_step (fun k => run_speciesCreate hw hd (count := 0) (by omega)) ?_
  let R := s.objs.size
  let s1 : State := { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype 0 []) }
  have hw1 : World s1 := hw.pushObj (ObjWF.denseArray (vals := []) hw.arrayPrototype_lt (by simp) (by simp))
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let I : Nat → Option Value × Nat → State → Prop := fun i b st =>
    b = (none, (filterUpTo xs f i).size) ∧ World st ∧ ExtendsH s st ∧
      DenseArray st R ((filterUpTo xs f i).toList.map Enc.enc)
  refine Total.forIn_range' _ I xs.size 0 (none, 0) s1
    ⟨rfl, hw1, ExtendsH.pushObj _, by simp [DenseArray, s1, R, filterUpTo, denseArray, State.obj?]⟩ ?_ ?_
  · intro i b st hi ⟨hb, hwst, hxst, hR⟩
    subst hb
    simp only [Nat.zero_add]
    have hdst : DenseArray st l (xs.toList.map Enc.enc) := hd.kept hxst.kept
    refine Total.bind_run (fun _ => run_hasIndex_dense hwst hdst (by simpa using hi)) ?_
    simp only [↓reduceIte]
    refine total_elemCall hcb hwst hxst hdst hi (by simpa [arg] using hthis.mono hxst.objs_size) fun st' hw' hx' => ?_
    have hR' := hR.kept hx'.kept
    have hsucc : filterUpTo xs f (i + 1) = if f xs[i] i then (filterUpTo xs f i).push xs[i] else filterUpTo xs f i := by
      simp [filterUpTo, hi]
    cases hfi : f xs[i] i
    · simp only [Enc.enc, toBoolean, Bool.false_eq_true, ↓reduceIte]
      exact Total.pure ⟨by rw [hsucc, hfi]; rfl, hw', hxst.trans hx', by rw [hsucc, hfi]; exact hR'⟩
    · simp only [Enc.enc, toBoolean, ↓reduceIte]
      have hsz := filterUpTo_size_le xs f i
      have hc := createIndex_next (v := Enc.enc xs[i]) hw (hxst.trans hx') hw' hR' (Nat.le_refl _)
        (by simp; omega) (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid _ _)
        (Prim.valid _ _)
      simp only [List.length_map, Array.length_toList] at hc
      refine Total.bind_step (fun k => (hc (k + 1)).1) (Total.pure ⟨by simp [hsucc, hfi], (hc 0).2.1, (hc 0).2.2, ?_⟩)
      simp only [DenseArray, obj?_setObj, lt_of_obj? hR', ↓reduceIte, hsucc, hfi]
      simp [denseArray, (hxst.trans hx').intrinsics]
  · intro b st ⟨hb, hwst, hxst, hR⟩
    subst hb
    exact Total.pure ⟨rfl, hR, hwst, hxst⟩

set_option maxHeartbeats 1000000 in
theorem total_map {s : State} {l cl : Loc} {xs : Array α} {f : α → Nat → β}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) (hcb : ElemCallback s cl l xs f)
    (rest : List Value) (hthis : (arg rest 0).Valid s) :
    Total (fun k => Builtins.Array.iterate "map" (callFunction k) (.object l) (.object cl :: rest))
      ⟨fun v s' => v = .object s.objs.size ∧ DenseArray s' s.objs.size ((mapI xs f).toList.map Enc.enc) ∧
        World s' ∧ ExtendsH s s', fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  obtain ⟨o, c, ho, hc⟩ := hcb.1
  have hfind : (["find", "findIndex", "findLast", "findLastIndex"].contains "map") = false := by decide
  apply Total.of_succ
  simp (config := { decide := true }) only [Builtins.Array.iterate, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, pure_bind, Bool.false_or, hfind]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  refine Total.bind_run (fun _ => run_isCallable_closure ho hc) ?_
  simp only [↓reduceIte, List.length_map, Array.length_toList]
  refine Total.bind_step (fun k => run_speciesCreate hw hd (count := xs.size) (by omega)) ?_
  let R := s.objs.size
  let s1 : State := { s with objs := s.objs.push (arrayPrefix s.intrinsics.arrayPrototype xs.size []) }
  have hw1 : World s1 := hw.pushObj ⟨fun q hq => by simp [arrayPrefix] at hq; subst hq; exact hw.arrayPrototype_lt,
    by simp [arrayPrefix, denseProps], hn⟩
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let I : Nat → Option Value × Nat → State → Prop := fun i b st =>
    b = (none, 0) ∧ World st ∧ ExtendsH s st ∧
      st.obj? R = some (arrayPrefix st.intrinsics.arrayPrototype xs.size ((mapUpTo xs f i).toList.map Enc.enc))
  refine Total.forIn_range' _ I xs.size 0 (none, 0) s1
    ⟨rfl, hw1, ExtendsH.pushObj _, by simp [s1, R, mapUpTo, State.obj?]⟩ ?_ ?_
  · intro i b st hi ⟨hb, hwst, hxst, hR⟩
    subst hb
    simp only [Nat.zero_add]
    have hdst : DenseArray st l (xs.toList.map Enc.enc) := hd.kept hxst.kept
    refine Total.bind_run (fun _ => run_hasIndex_dense hwst hdst (by simpa using hi)) ?_
    simp only [↓reduceIte]
    refine total_elemCall hcb hwst hxst hdst hi (by simpa [arg] using hthis.mono hxst.objs_size) fun st' hw' hx' => ?_
    have hR' : st'.obj? R = some (arrayPrefix st'.intrinsics.arrayPrototype xs.size ((mapUpTo xs f i).toList.map Enc.enc)) := by
      rw [hx'.obj R (lt_of_obj? hR), hR, hx'.intrinsics]
    have hsz := mapUpTo_size xs f i (by omega)
    have hc := createIndex_next (v := Enc.enc (f xs[i] i)) hw (hxst.trans hx') hw' hR' (Nat.le_refl _)
      (by simp; omega)
      (fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw; exact Prim.valid _ _) (Prim.valid _ _)
    simp only [List.length_map, Array.length_toList, hsz] at hc
    refine Total.bind_step (fun k => (hc (k + 1)).1) (Total.pure ⟨rfl, (hc 0).2.1, (hc 0).2.2, ?_⟩)
    simp only [obj?_setObj, lt_of_obj? hR', ↓reduceIte, Option.some.injEq]
    simp [mapUpTo, hi, show max xs.size (i + 1) = xs.size by omega]
  · intro b st ⟨hb, hwst, hxst, hR⟩
    subst hb
    refine Total.pure ⟨rfl, ?_, hwst, hxst⟩
    have hsz := mapUpTo_size xs f xs.size (Nat.le_refl _)
    simp only [DenseArray, denseArray, mapI, List.length_map, Array.length_toList, hsz]
    exact hR

set_option maxHeartbeats 1000000 in
theorem total_some {s : State} {l cl : Loc} {xs : Array α} {f : α → Nat → Bool}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) (hcb : ElemCallback s cl l xs f)
    (rest : List Value) (hthis : (arg rest 0).Valid s) :
    Total (fun k => Builtins.Array.iterate "some" (callFunction k) (.object l) (.object cl :: rest))
      ⟨fun v s' => v = Enc.enc (someI xs f) ∧ World s' ∧ ExtendsH s s', fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  obtain ⟨o, c, ho, hc⟩ := hcb.1
  have hfind : (["find", "findIndex", "findLast", "findLastIndex"].contains "some") = false := by decide
  apply Total.of_succ
  simp (config := { decide := true }) only [Builtins.Array.iterate, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_or, hfind,
    Bool.false_and]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  refine Total.bind_run (fun _ => run_isCallable_closure ho hc) ?_
  simp only [↓reduceIte, List.length_map, Array.length_toList]
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let I : Nat → Option Value × Nat → State → Prop := fun i b st =>
    b = (none, 0) ∧ World st ∧ ExtendsH s st ∧ findIdxUpTo xs f i = none
  refine Total.forIn_range' _ I xs.size 0 (none, 0) s ⟨rfl, hw, ExtendsH.refl s, rfl⟩ ?_ ?_
  · intro i b st hi ⟨hb, hwst, hxst, hR⟩
    subst hb
    simp only [Nat.zero_add]
    have hdst : DenseArray st l (xs.toList.map Enc.enc) := hd.kept hxst.kept
    refine Total.bind_run (fun _ => run_hasIndex_dense hwst hdst (by simpa using hi)) ?_
    simp only [↓reduceIte]
    refine total_elemCall hcb hwst hxst hdst hi (by simpa [arg] using hthis.mono hxst.objs_size) fun st' hw' hx' => ?_
    have hsucc : findIdxUpTo xs f (i + 1) = if f xs[i] i then some i else none := by
      simp [findIdxUpTo, hR, hi]
    cases hfi : f xs[i] i
    · simp only [Enc.enc, toBoolean]
      exact Total.pure ⟨rfl, hw', hxst.trans hx', by rw [hsucc, hfi]; rfl⟩
    · simp only [Enc.enc, toBoolean]
      refine Total.pure (Total.pure ⟨?_, hw', hxst.trans hx'⟩)
      have := findIdxUpTo_some (k := i) (by rw [hsucc, hfi]; rfl) xs.size (by omega)
      simp [someI, findIdxI, this]
  · intro b st ⟨hb, hwst, hxst, hR⟩
    subst hb
    exact Total.pure ⟨by simp [someI, findIdxI, hR, Enc.enc], hwst, hxst⟩

set_option maxHeartbeats 1000000 in
theorem total_every {s : State} {l cl : Loc} {xs : Array α} {f : α → Nat → Bool}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) (hcb : ElemCallback s cl l xs f)
    (rest : List Value) (hthis : (arg rest 0).Valid s) :
    Total (fun k => Builtins.Array.iterate "every" (callFunction k) (.object l) (.object cl :: rest))
      ⟨fun v s' => v = Enc.enc (everyI xs f) ∧ World s' ∧ ExtendsH s s', fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  obtain ⟨o, c, ho, hc⟩ := hcb.1
  have hfind : (["find", "findIndex", "findLast", "findLastIndex"].contains "every") = false := by decide
  apply Total.of_succ
  simp (config := { decide := true }) only [Builtins.Array.iterate, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_or, hfind,
    Bool.false_and]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  refine Total.bind_run (fun _ => run_isCallable_closure ho hc) ?_
  simp only [↓reduceIte, List.length_map, Array.length_toList]
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let I : Nat → Option Value × Nat → State → Prop := fun i b st =>
    b = (none, 0) ∧ World st ∧ ExtendsH s st ∧ findIdxUpTo xs (fun x k => !f x k) i = none
  refine Total.forIn_range' _ I xs.size 0 (none, 0) s ⟨rfl, hw, ExtendsH.refl s, rfl⟩ ?_ ?_
  · intro i b st hi ⟨hb, hwst, hxst, hR⟩
    subst hb
    simp only [Nat.zero_add]
    have hdst : DenseArray st l (xs.toList.map Enc.enc) := hd.kept hxst.kept
    refine Total.bind_run (fun _ => run_hasIndex_dense hwst hdst (by simpa using hi)) ?_
    simp only [↓reduceIte]
    refine total_elemCall hcb hwst hxst hdst hi (by simpa [arg] using hthis.mono hxst.objs_size) fun st' hw' hx' => ?_
    have hsucc : findIdxUpTo xs (fun x k => !f x k) (i + 1) = if !f xs[i] i then some i else none := by
      simp [findIdxUpTo, hR, hi]
    cases hfi : f xs[i] i
    · simp only [Enc.enc, toBoolean, Bool.not_false, Bool.and_true]
      refine Total.pure (Total.pure ⟨?_, hw', hxst.trans hx'⟩)
      have := findIdxUpTo_some (k := i) (by rw [hsucc, hfi]; rfl) xs.size (by omega)
      simp [everyI, findIdxI, this]
    · simp only [Enc.enc, toBoolean, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact Total.pure ⟨rfl, hw', hxst.trans hx', by rw [hsucc, hfi]; rfl⟩
  · intro b st ⟨hb, hwst, hxst, hR⟩
    subst hb
    exact Total.pure ⟨by simp [everyI, findIdxI, hR, Enc.enc], hwst, hxst⟩

set_option maxHeartbeats 1000000 in
theorem total_find {s : State} {l cl : Loc} {xs : Array α} {f : α → Nat → Bool}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) (hcb : ElemCallback s cl l xs f)
    (rest : List Value) (hthis : (arg rest 0).Valid s) :
    Total (fun k => Builtins.Array.iterate "find" (callFunction k) (.object l) (.object cl :: rest))
      ⟨fun v s' => v = Enc.enc (findI xs f) ∧ World s' ∧ ExtendsH s s', fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  obtain ⟨o, c, ho, hc⟩ := hcb.1
  have hfind : (["find", "findIndex", "findLast", "findLastIndex"].contains "find") = true := by decide
  apply Total.of_succ
  simp (config := { decide := true }) only [Builtins.Array.iterate, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, pure_bind, hfind,
    Bool.true_and]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  refine Total.bind_run (fun _ => run_isCallable_closure ho hc) ?_
  simp only [↓reduceIte, List.length_map, Array.length_toList]
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let I : Nat → Option Value × Nat → State → Prop := fun i b st =>
    b = (none, 0) ∧ World st ∧ ExtendsH s st ∧ findIdxUpTo xs f i = none
  refine Total.forIn_range' _ I xs.size 0 (none, 0) s ⟨rfl, hw, ExtendsH.refl s, rfl⟩ ?_ ?_
  · intro i b st hi ⟨hb, hwst, hxst, hR⟩
    subst hb
    simp only [Nat.zero_add]
    have hdst : DenseArray st l (xs.toList.map Enc.enc) := hd.kept hxst.kept
    refine Total.bind_run (fun _ => run_hasIndex_dense hwst hdst (by simpa using hi)) ?_
    try simp only [↓reduceIte]
    refine total_elemCall hcb hwst hxst hdst hi (by simpa [arg] using hthis.mono hxst.objs_size) fun st' hw' hx' => ?_
    have hsucc : findIdxUpTo xs f (i + 1) = if f xs[i] i then some i else none := by
      simp [findIdxUpTo, hR, hi]
    cases hfi : f xs[i] i
    · simp only [Enc.enc, toBoolean, Bool.false_eq_true, ↓reduceIte]
      exact Total.pure ⟨rfl, hw', hxst.trans hx', by rw [hsucc, hfi]; rfl⟩
    · simp only [Enc.enc, toBoolean, ↓reduceIte]
      refine Total.pure (Total.pure ⟨?_, hw', hxst.trans hx'⟩)
      have := findIdxUpTo_some (k := i) (by rw [hsucc, hfi]; rfl) xs.size (by omega)
      simp [findI, findIdxI, this, Array.getElem?_eq_getElem hi]
  · intro b st ⟨hb, hwst, hxst, hR⟩
    subst hb
    exact Total.pure ⟨by simp [findI, findIdxI, hR, Enc.enc], hwst, hxst⟩

set_option maxHeartbeats 1000000 in
theorem total_findIndex {s : State} {l cl : Loc} {xs : Array α} {f : α → Nat → Bool}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) (hcb : ElemCallback s cl l xs f)
    (rest : List Value) (hthis : (arg rest 0).Valid s) :
    Total (fun k => Builtins.Array.iterate "findIndex" (callFunction k) (.object l) (.object cl :: rest))
      ⟨fun v s' => v = Enc.enc (findIndexI xs f) ∧ World s' ∧ ExtendsH s s', fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  obtain ⟨o, c, ho, hc⟩ := hcb.1
  have hfind : (["findIndex", "findIndex", "findLast", "findLastIndex"].contains "findIndex") = true := by decide
  apply Total.of_succ
  simp (config := { decide := true }) only [Builtins.Array.iterate, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, pure_bind]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  refine Total.bind_run (fun _ => run_isCallable_closure ho hc) ?_
  simp only [↓reduceIte, List.length_map, Array.length_toList]
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let I : Nat → Option Value × Nat → State → Prop := fun i b st =>
    b = (none, 0) ∧ World st ∧ ExtendsH s st ∧ findIdxUpTo xs f i = none
  refine Total.forIn_range' _ I xs.size 0 (none, 0) s ⟨rfl, hw, ExtendsH.refl s, rfl⟩ ?_ ?_
  · intro i b st hi ⟨hb, hwst, hxst, hR⟩
    subst hb
    simp only [Nat.zero_add]
    have hdst : DenseArray st l (xs.toList.map Enc.enc) := hd.kept hxst.kept
    refine Total.bind_run (fun _ => run_hasIndex_dense hwst hdst (by simpa using hi)) ?_
    try simp only [↓reduceIte]
    refine total_elemCall hcb hwst hxst hdst hi (by simpa [arg] using hthis.mono hxst.objs_size) fun st' hw' hx' => ?_
    have hsucc : findIdxUpTo xs f (i + 1) = if f xs[i] i then some i else none := by
      simp [findIdxUpTo, hR, hi]
    cases hfi : f xs[i] i
    · simp only [Enc.enc, toBoolean]
      exact Total.pure ⟨rfl, hw', hxst.trans hx', by rw [hsucc, hfi]; rfl⟩
    · simp only [Enc.enc, toBoolean]
      refine Total.pure (Total.pure ⟨?_, hw', hxst.trans hx'⟩)
      have := findIdxUpTo_some (k := i) (by rw [hsucc, hfi]; rfl) xs.size (by omega)
      simp [findIndexI, findIdxI, this, Builtins.Array.num, Number.ofNat_eq_ofInt]
  · intro b st ⟨hb, hwst, hxst, hR⟩
    subst hb
    exact Total.pure ⟨by simp [findIndexI, findIdxI, hR, Enc.enc], hwst, hxst⟩

/-! ### `reduce` -/

/-- The calls `reduce` makes of the callback at `l` on the array `xs` at `a`: with an accumulator,
the element at `k`, `k` and the array, it returns the encoding of `g acc xs[k] k`. -/
def ReduceCallback (s₀ : State) (l a : Loc) (xs : Array α) (g : β → α → Nat → β) : Prop :=
  (∃ o c, s₀.obj? l = some o ∧ o.kind = .closure c) ∧
  ∀ s, World s → KeepsBut s₀ s [] → DenseArray s a (xs.toList.map Enc.enc) → ∀ (acc : β) k (hk : k < xs.size),
    Total (callFunction · (.object l) .undefined [Enc.enc acc, Enc.enc xs[k], .number (.ofNat k), .object a])
      ⟨fun v s' => v = Enc.enc (g acc xs[k] k) ∧ World s' ∧ ExtendsH s s', fun _ _ => False⟩ s

theorem Callback.reduce2 {s₀ : State} {l a : Loc} {xs : Array α} {m : β × α → β} (h : Callback s₀ [] l m) :
    ReduceCallback s₀ l a xs fun acc x _ => m (acc, x) :=
  ⟨h.closure, fun s hw hk hd acc k hk' => h.call s hw hk _ _ .undefined
    ⟨_, _, rfl, rfl, _, _, rfl, rfl⟩ trivial (by
    intro v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl | rfl
    · exact Prim.valid _ _
    · exact Prim.valid _ _
    · trivial
    · exact hd.lt)⟩

theorem Callback.reduce3 {s₀ : State} {l a : Loc} {xs : Array α} {m : β × α × Number → β} (h : Callback s₀ [] l m) :
    ReduceCallback s₀ l a xs fun acc x k => m (acc, x, .ofNat k) :=
  ⟨h.closure, fun s hw hk hd acc k hk' => h.call s hw hk _ _ .undefined
    ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl⟩ trivial (by
    intro v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl | rfl | rfl
    · exact Prim.valid _ _
    · exact Prim.valid _ _
    · trivial
    · exact hd.lt)⟩

/-- The accumulator after the elements of `xs` before `i`. -/
def foldUpTo (xs : Array α) (g : β → α → Nat → β) (init : β) : Nat → β
  | 0 => init
  | i + 1 => if h : i < xs.size then g (foldUpTo xs g init i) xs[i] i else foldUpTo xs g init i

/-- `xs.reduce(g, init)`, with a callback that may read the index. -/
def reduceI (xs : Array α) (g : β → α → Nat → β) (init : β) : β := foldUpTo xs g init xs.size

set_option maxHeartbeats 1000000 in
theorem total_reduce {s : State} {l cl : Loc} {xs : Array α} {g : β → α → Nat → β} {init : β}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) (hcb : ReduceCallback s cl l xs g)
    (rest : List Value) :
    Total (fun k => Builtins.Array.reduce false (callFunction k) (.object l) (.object cl :: Enc.enc init :: rest))
      ⟨fun v s' => v = Enc.enc (reduceI xs g init) ∧ World s' ∧ ExtendsH s s', fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  obtain ⟨o, c, ho, hc⟩ := hcb.1
  simp (config := { decide := true }) only [Builtins.Array.reduce, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, ↓reduceIte, pure_bind, List.length_cons]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  refine Total.bind_run (fun _ => run_isCallable_closure ho hc) ?_
  simp only [↓reduceIte, List.length_map, Array.length_toList, show rest.length + 1 + 1 ≥ 2 by omega,
    decide_true]
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let I : Nat → Bool × Value → State → Prop := fun i b st =>
    b = (true, Enc.enc (foldUpTo xs g init i)) ∧ World st ∧ ExtendsH s st
  refine Total.forIn_range' _ I xs.size 0 _ s ⟨rfl, hw, ExtendsH.refl s⟩ ?_ ?_
  · intro i b st hi ⟨hb, hwst, hxst⟩
    subst hb
    simp only [Nat.zero_add]
    have hdst : DenseArray st l (xs.toList.map Enc.enc) := hd.kept hxst.kept
    have hlen := hdst.length_le hwst
    have hil : i < (xs.toList.map Enc.enc).length := by simpa using hi
    refine Total.bind_run (fun _ => run_hasIndex_dense hwst hdst hil) ?_
    simp only [↓reduceIte]
    refine Total.bind_run (fun _ => run_getProp (hdst.getPropP_index hlen hil)) ?_
    have hval : (xs.toList.map Enc.enc)[i] = Enc.enc xs[i] := by simp
    simp only [hval, Builtins.Array.num]
    refine Total.bind (Total.mono (hcb.2 st hwst (KeepsBut.of_extends hxst.toExtends) hdst _ i hi)
      (fun v st' hv => ?_) (fun _ _ h => h.elim))
    obtain ⟨rfl, hw', hx'⟩ := hv
    exact Total.pure ⟨by simp [foldUpTo, hi], hw', hxst.trans hx'⟩
  · intro b st ⟨hb, hwst, hxst⟩
    subst hb
    exact Total.pure ⟨rfl, hwst, hxst⟩

/-! ### `forEach` -/

/-- A callback with effects, specified by an invariant `P` on a shallow value and a world: called
on the element at `k`, from a world satisfying `P b`, it returns in one satisfying
`P (step b xs[k] k)`. -/
def StepCallback {γ : Type} (P : γ → State → Prop) (l a : Loc) (xs : Array α) (step : γ → α → Nat → γ) :
    Prop :=
  (∀ b s, P b s → World s ∧ DenseArray s a (xs.toList.map Enc.enc) ∧
    ∃ o c, s.obj? l = some o ∧ o.kind = .closure c) ∧
  ∀ b s k (hk : k < xs.size) thisV, P b s → thisV.Valid s →
    Total (callFunction · (.object l) thisV [Enc.enc xs[k], .number (.ofNat k), .object a])
      ⟨fun _ s' => P (step b xs[k] k) s', fun _ _ => False⟩ s

/-- The shallow value after the elements of `xs` before `i`. -/
def stepUpTo {γ : Type} (xs : Array α) (step : γ → α → Nat → γ) (b : γ) : Nat → γ
  | 0 => b
  | i + 1 => if h : i < xs.size then step (stepUpTo xs step b i) xs[i] i else stepUpTo xs step b i

set_option maxHeartbeats 1000000 in
theorem total_forEach {γ : Type} {s : State} {l cl : Loc} {rest : List Value} {xs : Array α} {P : γ → State → Prop}
    {step : γ → α → Nat → γ} {b : γ} (hcb : StepCallback P cl l xs step) (hP : P b s)
    (hthis : ∀ b s, P b s → (arg rest 0).Valid s) :
    Total (fun k => Builtins.Array.iterate "forEach" (callFunction k) (.object l) (.object cl :: rest))
      ⟨fun v s' => v = .undefined ∧ P (stepUpTo xs step b xs.size) s', fun _ _ => False⟩ s := by
  obtain ⟨hw, hd, o, c, ho, hc⟩ := hcb.1 b s hP
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  have hfind : (["find", "findIndex", "findLast", "findLastIndex"].contains "forEach") = false := by decide
  apply Total.of_succ
  simp (config := { decide := true }) only [Builtins.Array.iterate, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.false_or, hfind,
    Bool.false_and]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  refine Total.bind_run (fun _ => run_isCallable_closure ho hc) ?_
  simp only [↓reduceIte, List.length_map, Array.length_toList]
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let I : Nat → Option Value × Nat → State → Prop := fun i r st => r = (none, 0) ∧ P (stepUpTo xs step b i) st
  refine Total.forIn_range' _ I xs.size 0 (none, 0) s ⟨rfl, hP⟩ ?_ ?_
  · intro i r st hi ⟨hr, hPst⟩
    subst hr
    simp only [Nat.zero_add]
    obtain ⟨hwst, hdst, o', c', ho', hc'⟩ := hcb.1 _ st hPst
    have hlen := hdst.length_le hwst
    have hil : i < (xs.toList.map Enc.enc).length := by simpa using hi
    refine Total.bind_run (fun _ => run_hasIndex_dense hwst hdst hil) ?_
    simp only [↓reduceIte]
    refine Total.bind_run (fun _ => run_getProp (hdst.getPropP_index hlen hil)) ?_
    have hval : (xs.toList.map Enc.enc)[i] = Enc.enc xs[i] := by simp
    simp only [hval, Builtins.Array.num, callValue, bind_assoc]
    refine Total.bind_run (fun _ => run_isCallable_closure ho' hc') ?_
    simp only [↓reduceIte]
    refine Total.bind (Total.succ (Total.mono (hcb.2 _ st i hi _ hPst (by simpa [arg] using hthis _ st hPst))
      (fun v st' hv => ?_) (fun _ _ h => h.elim)))
    exact Total.pure ⟨rfl, by simpa [stepUpTo, hi] using hv⟩
  · intro r st ⟨hr, hPst⟩
    subst hr
    exact Total.pure ⟨rfl, hPst⟩

/-! ### `includes` and `indexOf` -/

/-- SameValueZero (§7.2.11) on the values of array elements, as `includes` compares them. -/
def sameValueZeroV : Value → Value → Bool
  | .number a, .number b => a.sameValueZero b
  | a, b => a == b

/-- `xs.includes(v)`. -/
def includesA (xs : Array α) (v : α) : Bool := xs.any fun x => sameValueZeroV (Enc.enc x) (Enc.enc v)

/-- `xs.indexOf(v)`: the first index of an element strictly equal to `v`, or `-1`. -/
def indexOfA (xs : Array α) (v : α) : Int := findIndexI xs fun x _ => isStrictlyEqual (Enc.enc x) (Enc.enc v)

theorem nan_toIntegerOrInfinity_isZero : Number.nan.toIntegerOrInfinity.isZero = true := by decide +kernel

theorem run_integer_undefined {call : CallFn} {b : Nat} {s : State} :
    run (Builtins.Array.integer call .undefined b) s = (.ok 0, s) := by
  simp [Builtins.Array.integer, toNumber, nan_toIntegerOrInfinity_isZero]

omit [Prim α] in
theorem any_take_succ (xs : Array α) (p : α → Bool) {i : Nat} (hi : i < xs.size) :
    (xs.toList.take (i + 1)).any p = ((xs.toList.take i).any p || p xs[i]) := by
  rw [List.take_add_one, List.any_append]
  simp [Array.getElem?_eq_getElem hi]

set_option maxHeartbeats 1000000 in
theorem total_includes {s : State} {l : Loc} {xs : Array α} {v : α}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) :
    Total (fun k => Builtins.Array.search "includes" (callFunction k) (.object l) [Enc.enc v])
      ⟨fun r s' => r = Enc.enc (includesA xs v) ∧ s' = s, fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  have hm1 : ("includes" == "lastIndexOf") = false := by decide
  have hm2 : ("includes" == "includes") = true := by decide
  simp (config := { decide := true }) only [Builtins.Array.search, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, ↓reduceIte, pure_bind]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  simp only [List.length_map, Array.length_toList]
  by_cases h0 : xs.size = 0
  · have : xs = #[] := Array.eq_empty_of_size_eq_zero h0
    subst this
    exact Total.pure ⟨by simp [includesA, Enc.enc], rfl⟩
  simp only [h0, beq_iff_eq, ↓reduceIte]
  refine Total.bind_run (fun _ => run_integer_undefined) ?_
  simp only [hm1, hm2, Int.ofNat_eq_natCast, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true,
    ↓reduceIte, show ¬ ((0 : Int) ≥ (xs.size : Int)) by omega, decide_false, show ¬ ((0 : Int) < 0) by omega,
    Int.toNat_zero, Nat.zero_min, Nat.sub_zero, Nat.zero_add]
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let p : α → Bool := fun x => sameValueZeroV (Enc.enc x) (Enc.enc v)
  let I : Nat → Option Value × Unit → State → Prop := fun i r st =>
    r = (none, ()) ∧ st = s ∧ (xs.toList.take i).any p = false
  refine Total.forIn_range' _ I xs.size 0 (none, ()) s ⟨rfl, rfl, by simp⟩ ?_ ?_
  · intro i r st hi ⟨hr, hst, hany⟩
    subst hr hst
    simp only [Nat.zero_add]
    have hil : i < (xs.toList.map Enc.enc).length := by simpa using hi
    refine Total.bind_run (fun _ => run_hasIndex_dense hw hd hil) ?_
    simp only [Bool.true_or, ↓reduceIte]
    refine Total.bind_run (fun _ => run_getProp (hd.getPropP_index (by simpa using hn) hil)) ?_
    have hval : (xs.toList.map Enc.enc)[i] = Enc.enc xs[i] := by simp
    simp only [hval]
    have hstep := any_take_succ xs p hi
    show Total (fun _ => if p xs[i] = true then _ else _) _ _
    cases hp : p xs[i]
    · exact Total.pure ⟨rfl, rfl, by simp [hstep, hany, hp]⟩
    · refine Total.pure (Total.pure ⟨?_, rfl⟩)
      simp only [includesA, Enc.enc]
      congr 1
      exact (Array.any_eq_true.2 ⟨i, hi, hp⟩).symm
  · intro r st ⟨hr, hst, hany⟩
    subst hr hst
    refine Total.pure ⟨?_, rfl⟩
    simp only [includesA, Enc.enc]
    rw [← Array.any_toList, ← List.take_length (l := xs.toList), Array.length_toList]
    exact congrArg _ hany.symm

set_option maxHeartbeats 1000000 in
theorem total_indexOf {s : State} {l : Loc} {xs : Array α} {v : α}
    (hw : World s) (hd : DenseArray s l (xs.toList.map Enc.enc)) :
    Total (fun k => Builtins.Array.search "indexOf" (callFunction k) (.object l) [Enc.enc v])
      ⟨fun r s' => r = Enc.enc (indexOfA xs v) ∧ s' = s, fun _ _ => False⟩ s := by
  have hn := hd.length_le hw
  simp only [List.length_map, Array.length_toList] at hn
  have hm1 : ("indexOf" == "lastIndexOf") = false := by decide
  have hm2 : ("indexOf" == "includes") = false := by decide
  simp (config := { decide := true }) only [Builtins.Array.search, Builtins.Object.toObject, arg,
    List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, ↓reduceIte, pure_bind]
  refine Total.bind_run (fun _ => run_lengthOfArrayLike hd (by simpa using hn)) ?_
  simp only [List.length_map, Array.length_toList]
  by_cases h0 : xs.size = 0
  · have : xs = #[] := Array.eq_empty_of_size_eq_zero h0
    subst this
    exact Total.pure ⟨by simp [indexOfA, findIndexI, findIdxI, findIdxUpTo, Enc.enc], rfl⟩
  simp only [h0, beq_iff_eq, ↓reduceIte]
  refine Total.bind_run (fun _ => run_integer_undefined) ?_
  simp only [hm1, hm2, Int.ofNat_eq_natCast, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true,
    Bool.false_or, ↓reduceIte, show ¬ ((0 : Int) ≥ (xs.size : Int)) by omega, decide_false,
    show ¬ ((0 : Int) < 0) by omega, Int.toNat_zero, Nat.zero_min, Nat.sub_zero, Nat.zero_add]
  refine Total.bind ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  let q : α → Nat → Bool := fun x _ => isStrictlyEqual (Enc.enc x) (Enc.enc v)
  let I : Nat → Option Value × Unit → State → Prop := fun i r st =>
    r = (none, ()) ∧ st = s ∧ findIdxUpTo xs q i = none
  refine Total.forIn_range' _ I xs.size 0 (none, ()) s ⟨rfl, rfl, rfl⟩ ?_ ?_
  · intro i r st hi ⟨hr, hst, hnone⟩
    subst hr hst
    simp only [Nat.zero_add]
    have hil : i < (xs.toList.map Enc.enc).length := by simpa using hi
    refine Total.bind_run (fun _ => run_hasIndex_dense hw hd hil) ?_
    simp only [↓reduceIte]
    refine Total.bind_run (fun _ => run_getProp (hd.getPropP_index (by simpa using hn) hil)) ?_
    have hval : (xs.toList.map Enc.enc)[i] = Enc.enc xs[i] := by simp
    simp only [hval]
    have hsucc : findIdxUpTo xs q (i + 1) = if q xs[i] i then some i else none := by
      simp [findIdxUpTo, hnone, hi]
    show Total (fun _ => if q xs[i] i = true then _ else _) _ _
    cases hq : q xs[i] i
    · exact Total.pure ⟨rfl, rfl, by rw [hsucc, hq]; rfl⟩
    · refine Total.pure (Total.pure ⟨?_, rfl⟩)
      have := findIdxUpTo_some (k := i) (by rw [hsucc, hq]; rfl) xs.size (by omega)
      simp [indexOfA, findIndexI, findIdxI, this, Enc.enc, Builtins.Array.num, Number.ofNat_eq_ofInt, q]
  · intro r st ⟨hr, hst, hnone⟩
    subst hr hst
    exact Total.pure ⟨by simp [indexOfA, findIndexI, findIdxI, hnone, Enc.enc, q], rfl⟩

end methods

end JS.Shallow
