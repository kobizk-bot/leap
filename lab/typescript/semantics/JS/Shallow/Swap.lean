import JS.Shallow.Math
import JS.Shallow.Call

/-!
# Destructuring swaps

`[a[i], a[j]] = [a[j], a[i]]` and other two-element destructuring assignments to elements of one
array variable: the right side allocates an array of its two values, its iterator yields them,
and each target is written in turn. The keys depend only on the environment records, so they
are not affected by the first write.

`RepL.change` is the general form of a state change at one owned array: every other cell of the
caller and every record is kept, the array holds the new contents, and new objects may appear.
-/

/-! ## Iterations -/

namespace JS.Logic

open Builtins.Iterator
open JSString (ofString)

theorem Iterating.stepped_state {s₀ σ : State} {r : IteratorRecord} {l : Loc} {vals : List Value} {i : Nat}
    (h : Iterating s₀ σ r l vals i) (hi : i < vals.length) :
    ∃ σ', (∀ k, run (iteratorStepValue (callFunction (k + 1)) r) σ = (.ok (some vals[i]), σ')) ∧
      Iterating s₀ σ' r l vals (i + 1) ∧
      σ' = stepped σ r.iterator (arrayIterator s₀.intrinsics.arrayIteratorPrototype l (i + 1))
        (iterResult σ.intrinsics.objectPrototype vals[i] false) := by
  obtain ⟨nf, fo, hnf, hfo, hfk⟩ := h.next
  have hw := h.world
  have hlen := h.array.length_le hw
  have hne := h.ne
  have hitl := lt_of_obj? h.iter
  have hint := h.kept.intrinsics
  have hd1 : DenseArray { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) } l vals := by
    simp only [DenseArray, obj?_setIfInBounds, Ne.symm hne, ite_false]; exact h.array
  have hres : ∀ k, run (resumeClosure (callFunction k) (.array l .value i))
      { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) } =
      (.ok (some (vals[i], .array l .value (i + 1))),
        { σ with objs := σ.objs.setIfInBounds r.iterator (executingIterator s₀.intrinsics.arrayIteratorPrototype) }) := by
    intro k
    simp [resumeClosure, run_bind, run_lengthOfArrayLike hd1 hlen, show ¬ vals.length ≤ i by omega,
      run_getProp (hd1.getPropP_index hlen hi), run_map]
  generalize hσ' : stepped σ r.iterator (arrayIterator s₀.intrinsics.arrayIteratorPrototype l (i + 1))
    (iterResult σ.intrinsics.objectPrototype vals[i] false) = σ'
  have hdv : (PropertyKey.string (ofString "done") == PropertyKey.string (ofString "value")) = false := by
    decide
  have hro : σ'.obj? σ.objs.size = some (iterResult σ.intrinsics.objectPrototype vals[i] false) := by
    simp [← hσ', obj?_stepped hitl]
  have hdone : getPropP σ' σ.objs.size (ofString "done") = some (.bool false) := by
    rw [getPropP, findPropertyP_own hro (p := .data (.bool false))
      (by simp [iterResult, Obj.ownProperty?, PropertyKey.ofString, List.lookup_cons, hdv])]; rfl
  have hvalue : getPropP σ' σ.objs.size (ofString "value") = some vals[i] := by
    rw [getPropP, findPropertyP_own hro (p := .data vals[i])
      (by simp [iterResult, Obj.ownProperty?, PropertyKey.ofString])]; rfl
  have hstep : ∀ k, run (iteratorStep (callFunction (k + 1)) r) σ = (.ok (some σ.objs.size), σ') := by
    intro k
    have hc : run (Builtins.Iterator.generatorResume (callFunction k) (.object r.iterator) .arrayIterator) σ =
        (.ok (.object σ.objs.size), σ') := by
      rw [← hσ']; exact run_generatorResume h.iter (hres k)
    simp [iteratorStep, callValue, run_bind, run_isCallable_builtin hfo hfk, hnf,
      run_callFunction_builtin hfo hfk findBuiltin_next, hc, run_getProp hdone, toBoolean]
  refine ⟨σ', fun k => ?_, ?_, rfl⟩
  · simp [iteratorStepValue, run_bind, hstep k, run_getProp hvalue, run_map]
  · subst hσ'
    have hv : vals[i].Valid σ := h.array.valid hw _ (List.getElem_mem hi)
    obtain ⟨hc, hk⟩ := h.setPush (o := arrayIterator s₀.intrinsics.arrayIteratorPrototype l (i + 1))
      (res := iterResult σ.intrinsics.objectPrototype vals[i] false)
      (h.iterator_wf _ rfl rfl ⟨_, rfl⟩) (h.iterResult_wf hv false)
    obtain ⟨nf', fo', hnf', hfo', hfk'⟩ := h.next
    refine ⟨h.base, hk, hc, h.fresh, ?_, ?_, ⟨nf', fo', hnf', ?_, hfk'⟩, by omega⟩
    · simp [obj?_stepped hitl, Nat.ne_of_lt hitl]
    · simp only [DenseArray, obj?_stepped hitl, Nat.ne_of_lt h.array.lt, hne, ↓reduceIte,
        stepped_intrinsics]
      exact h.array
    · have hnfl := lt_of_obj? hfo'
      have hnfi : nf' ≠ r.iterator := by
        intro e; rw [e, h.iter] at hfo'; cases hfo'; simp [arrayIterator] at hfk'
      simp only [obj?_stepped hitl, Nat.ne_of_lt hnfl, hnfi, ↓reduceIte]
      exact hfo'


/-- Writing an object other than the iterated array and the iterator, allocated after the base
world, keeps an iteration. -/
theorem Iterating.setOther {s₀ σ : State} {r : IteratorRecord} {l : Loc} {vals : List Value} {i : Nat}
    (h : Iterating s₀ σ r l vals i) {l' : Loc} {o : Obj} (hl : s₀.objs.size ≤ l') (hne : l' ≠ l)
    (hni : l' ≠ r.iterator) (hnb' : ∀ o' n, σ.obj? l' = some o' → o'.kind ≠ .builtin n)
    (ho : ObjWF σ l' o) :
    Iterating s₀ { σ with objs := σ.objs.set! l' o } r l vals i := by
  obtain ⟨nf, fo, hnf, hfo, hfk⟩ := h.next
  have hnfl : nf ≠ l' := by
    intro e; subst e; exact hnb' fo _ hfo hfk
  refine ⟨h.base, h.kept.setObj hl o, h.cells.setObj ho, h.fresh, ?_, ?_, ⟨nf, fo, hnf, ?_, hfk⟩, h.le⟩
  · simp only [obj?_setObj, hni, ↓reduceIte]; exact h.iter
  · simp only [DenseArray, obj?_setObj, hne, ↓reduceIte]; exact h.array
  · simp only [obj?_setObj, Ne.symm hnfl, ↓reduceIte]; exact hfo


/-- `run_getIterator`, with the state after it: the new iterator. -/
theorem run_getIterator_state {s₀ σ : State} {l : Loc} {vals : List Value} (hw : World s₀)
    (hk : Kept s₀ σ) (hc : CellsWF σ) (h : DenseArray σ l vals) :
    ∃ r, r.iterator = σ.objs.size ∧
      (∀ k, run (getIterator (callFunction (k + 1)) (.object l)) σ =
        (.ok r, { σ with objs := σ.objs.push (arrayIterator σ.intrinsics.arrayIteratorPrototype l 0) })) ∧
      Iterating s₀ { σ with objs := σ.objs.push (arrayIterator σ.intrinsics.arrayIteratorPrototype l 0) } r l vals 0 := by
  have hwσ : World σ := hw.of_kept hk hc
  have hint := hk.intrinsics
  obtain ⟨vf, vfo, hvf, hvfo, hvk⟩ := h.getPropP_method hwσ (key := .ofWellKnown .iterator)
    (name := "Array.prototype.values") rfl (by simp [PropertyKey.ofWellKnown]) (fun o ho => by
      obtain ⟨ao, hao, _, _, _, _, _, hiter⟩ := hwσ.realm.arrayPrototype
      rw [hao] at ho; cases ho; exact hiter)
  obtain ⟨io, hio, ⟨nf, w, e, c, fo, hp, hf, hfk⟩, -⟩ := hwσ.realm.arrayIteratorPrototype
  have hlt : σ.intrinsics.arrayIteratorPrototype < σ.objs.size := lt_of_obj? hio
  generalize hσ' : ({ σ with objs := σ.objs.push (arrayIterator σ.intrinsics.arrayIteratorPrototype l 0) } : State) = σ'
  have hit : σ'.obj? σ.objs.size = some (arrayIterator σ.intrinsics.arrayIteratorPrototype l 0) := by
    simp [← hσ']
  have hio' : σ'.obj? σ.intrinsics.arrayIteratorPrototype = some io := by
    simp [← hσ', Nat.ne_of_lt hlt, hio]
  have hnext : getPropP σ' σ.objs.size (ofString "next") = some (.object nf) := by
    rw [getPropP, findPropertyP_proto hit rfl rfl rfl hlt, findPropertyP_own hio' hp]; rfl
  have halloc : run (createIteratorFromClosure .arrayIterator σ.intrinsics.arrayIteratorPrototype
      (.array l .value 0)) σ = (.ok (.object σ.objs.size), σ') := by
    rw [← hσ']; simp [createIteratorFromClosure, run_allocObj, run_map]; rfl
  subst hσ'
  refine ⟨⟨σ.objs.size, .object nf⟩, rfl, fun k => ?_, ?_⟩
  · simp [getIterator, run_bind, run_getMethod_builtin hvf hvfo hvk, getIteratorFromMethod, callValue,
      run_isCallable_builtin hvfo hvk, run_callFunction_builtin hvfo hvk findBuiltin_values,
      Builtins.Array.iterator, Builtins.Object.toObject, intrinsics, halloc, getIteratorDirect,
      run_getProp hnext, run_map]
  · refine ⟨hw, hk.pushObj _, hc.pushObj ⟨fun p hp => ?_, fun kp hkp => by simp [arrayIterator] at hkp,
      trivial⟩, by simpa using hk.objs_size, by rw [obj?_pushObj, ite_eq_left rfl, hint], ?_, ⟨nf, fo, rfl, ?_, hfk⟩, Nat.zero_le _⟩
    · simp only [arrayIterator, Option.some.injEq] at hp; rw [← hp]; simpa using hlt
    · simp only [DenseArray, obj?_pushObj, Nat.ne_of_lt h.lt, ↓reduceIte]; exact h
    · simp only [obj?_pushObj, Nat.ne_of_lt (lt_of_obj? hf), ↓reduceIte]; exact hf


end JS.Logic

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## Expressions that only read bindings -/

/-- An expression whose value depends only on the environment records: literals, variables and
operators on them. -/
def envOnly : Expr → Bool
  | .num _ | .str _ | .bool _ | .null | .undefined | .ident _ => true
  | .unary _ a => envOnly a
  | .binary _ l r | .logical _ l r => envOnly l && envOnly r
  | .cond t c a => envOnly t && envOnly c && envOnly a
  | _ => false

theorem lookupBinding_envs {s s' : State} (h : ∀ e, s'.env? e = s.env? e) (env : EnvLoc) (x : String) :
    lookupBinding s' env x = lookupBinding s env x := by
  induction env using Nat.strongRecOn with
  | _ env ih =>
    rw [lookupBinding_eq, lookupBinding_eq, h env]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i o _
            split
            · rename_i hlt; exact ih o hlt
            · rfl
          · rfl

theorem evalP_envs {s s' : State} (h : ∀ e, s'.env? e = s.env? e) (env : EnvLoc) :
    ∀ e : Expr, envOnly e = true → evalP s' env e = evalP s env e
  | .num _, _ | .str _, _ | .bool _, _ | .null, _ | .undefined, _ => rfl
  | .ident x, _ => by simp [evalP, lookupVar, lookupBinding_envs h]
  | .unary op a, hc => by simp only [envOnly] at hc; simp [evalP, evalP_envs h env a hc]
  | .binary op l r, hc => by
    simp only [envOnly, Bool.and_eq_true] at hc
    simp [evalP, evalP_envs h env l hc.1, evalP_envs h env r hc.2]
  | .logical op l r, hc => by
    simp only [envOnly, Bool.and_eq_true] at hc
    simp [evalP, evalP_envs h env l hc.1, evalP_envs h env r hc.2]
  | .cond t c a, hc => by
    simp only [envOnly, Bool.and_eq_true] at hc
    simp [evalP, evalP_envs h env t hc.1.1, evalP_envs h env c hc.1.2, evalP_envs h env a hc.2]

/-! ## Changing one owned array -/

namespace RepL

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {L : ν → Loc} {s : σ} {st : State}

/-- A later world that keeps every record and every object except the array of the live
variable `x`, which then holds the contents of `x` in `s'`. -/
theorem change {Es : List EnvLoc} {scs : List (Scope ν)} (h : RepL Δ L Es scs s st) {x : ν}
    (hx : Live scs x) (hwr : x ∈ Δ.writable) {vs : List Value} (ha : Vars.val s x = .arr vs) {vs' : List Value}
    {s' : σ} (hx' : Vars.val s' x = .arr vs') (hother : ∀ y, y ≠ x → Vars.val s' y = Vars.val s y)
    (hrand : Vars.rand s' = Vars.rand s) {st' : State} (hw : World st') (henv : ∀ e, e < st.envs.size → st'.env? e = st.env? e)
    (hesize : st.envs.size ≤ st'.envs.size) (hosize : st.objs.size ≤ st'.objs.size)
    (hobj : ∀ l, l < st.objs.size → l ≠ L x → st'.obj? l = st.obj? l)
    (hint : st'.intrinsics = st.intrinsics) (hglob : st'.globalEnv = st.globalEnv)
    (hd : DenseArray st' (L x) vs') (hhost : st'.host = st.host) : RepL Δ L Es scs s' st' := by
  have hox : (Vars.val s x).isObj = true := by rw [ha]; rfl
  obtain ⟨hd0, hrealm, hown, horig⟩ := h.objs x hx hox
  rw [ha] at hd0
  have hbind : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    by_cases hv : sl.var = x
    · simp [bindingOf, hv, ha, hx', SVal.enc]
    · simp [bindingOf, hother _ hv]
  have hkind : ∀ y, (Vars.val s' y).isObj = (Vars.val s y).isObj := by
    intro y; by_cases hy : y = x
    · subst hy; rw [ha, hx']; rfl
    · rw [hother y hy]
  have hrx : Extends Δ.realm st' := by
    refine ⟨Nat.le_trans h.realm.objs_size hosize, Nat.le_trans h.realm.envs_size hesize, fun l hl => ?_,
      fun e he => (henv e (Nat.lt_of_lt_of_le he h.realm.envs_size)).trans (h.realm.env e he),
      hint.trans h.realm.intrinsics, hglob.trans h.realm.globalEnv⟩
    rw [hobj l (Nat.lt_of_lt_of_le hl h.realm.objs_size) (by lomega)]
    exact h.realm.obj l hl
  have hd0' : DenseArray st (L x) vs := hd0
  have hkeep : ∀ (v : SVal) l, v.Holds st l → l ≠ L x → L x ∉ v.inner st l → L x ∉ v.fieldLocs st l →
      L x ∉ v.frozen st l → v.Holds st' l ∧ v.inner st' l = v.inner st l := by
    intro v l hv hl hn hi hz
    cases v with
    | arr ws => simp only [SVal.Holds, DenseArray] at hv ⊢; rw [hobj l (lt_of_obj? hv) hl, hint]; exact ⟨hv, rfl⟩
    | record fs => simp only [SVal.Holds] at hv ⊢; rw [hobj l (lt_of_obj? hv) hl, hint]; exact ⟨hv, rfl⟩
    | records rs =>
      obtain ⟨refs, hdr, hn, hf⟩ := hv
      refine ⟨⟨refs, ?_, hn, fun p hp => ?_⟩, rfl⟩
      · simp only [DenseArray] at hdr ⊢; rw [hobj l (lt_of_obj? hdr) hl, hint]; exact hdr
      · have hr := hf p hp
        have hne : p.1 ≠ L x := by intro e; rw [e] at hr; exact DenseArray.not_record hd0 p.2 hr
        rw [hobj p.1 (lt_of_obj? hr) hne, hint]; exact hr
    | fn => obtain ⟨o, c, ho, hc⟩ := hv; exact ⟨⟨o, c, by rw [hobj l (lt_of_obj? ho) hl]; exact ho, hc⟩, rfl⟩
    | nest N =>
      have := N.frame hv (fun m hm => hobj m (N.lt hv m hm) (by
        rintro rfl
        rcases List.mem_cons.1 hm with hm | hm
        · exact hl hm.symm
        · rcases List.mem_append.1 hm with hm | hm
          · exact hn hm
          · exact hz hm)) hint
      exact ⟨this.1, this.2.1⟩
    | inst fs =>
      refine ⟨hv.frame (ms := [L x]) (fun k hk hk' => hobj k hk (by simpa using hk')) hint (by simpa using hl)
        (fun _ e => by cases e) (fun m hm => by simp at hm; subst hm; exact hn)
        (fun m hm => by simp at hm; subst hm; exact hi) (fun m hm => by simp at hm; subst hm; exact hz), rfl⟩
    | _ => exact ⟨trivial, rfl⟩
  have hnin : ∀ y, Live scs y → L x ∉ (Vars.val s y).fieldLocs st (L y) := fun y hy hm' =>
    (h.inner y (.inl hy) _ hm').2.2.1 x (.inl hx) hox rfl
  have hout : ∀ y, Live scs y → (Vars.val s y).isObj = true → y ≠ x → L x ∉ (Vars.val s y).inner st (L y) := by
    intro y hy hoy hne hm
    exact ((h.nest y hy).1 _ hm).2.2 x hx hox (Ne.symm hne) (.inr hwr) |>.1 rfl
  have hzx : ∀ y, LiveR Δ scs y → L x ∉ (Vars.val s y).frozen st (L y) := h.notin_frozen (.inl hx) hox (.inl hwr)
  obtain ⟨hre, hin, hpr, hfz⟩ := h.ext_changes [x] (by simpa using ⟨hx, hwr, hox⟩) (by simp [hx'])
    (fun y hy => hother y (by simpa using hy)) hkind (fun l hl hn => hobj l hl (by simpa using hn)) hint
    (fun _ _ _ _ _ hm => by simp at hm; subst hm; exact DenseArray.not_record hd0')
    (fun y hy m hm => by simp at hy; subst hy; rw [hx'] at hm; cases hm)
    (fun y hy m hm => by simp at hy; subst hy; rw [hx'] at hm; cases hm)
  refine ⟨h.realmWorld, hw, hrx, ?_, h.realm_s₀, h.fresh, h.menv,
    (h.chain.congr_bindings hbind).extend henv, h.nodup, ?_, ?_, ?_, h.pins, ?_, ?_, hre, hin, hpr, hfz,
    by rw [hrand]; exact h.host.congr hhost⟩
  rotate_left 5
  · refine h.nest.transport (fun y hy hoy => ?_) rfl rfl rfl fun _ hp => hp
    rw [hkind] at hoy
    by_cases hye : y = x
    · subst hye; rw [hx', ha]; exact ⟨hy, rfl, rfl, rfl⟩
    · rw [hother y hye]
      exact ⟨hy, hoy, rfl, (hkeep _ _ (h.objs y hy hoy).1 (h.distinct y x hy hx hoy hox hye (.inr hwr))
        (hout y hy hoy hye) (hnin y hy) (hzx y (.inl hy))).2⟩
  · refine ⟨Nat.le_trans h.keeps.objs_size hosize, Nat.le_trans h.keeps.envs_size hesize, fun l hl ho => ?_,
      fun e he => (henv e (Nat.lt_of_lt_of_le he h.keeps.envs_size)).trans (h.keeps.env e he),
      hint.trans h.keeps.intrinsics, hglob.trans h.keeps.globalEnv, fun l hl => ?_⟩
    · have hne : l ≠ L x := by
        rintro rfl
        rcases hown hwr with h' | h'
        · lomega
        · exact ho h'
      rw [hobj l (Nat.lt_of_lt_of_le hl h.keeps.objs_size) hne]
      exact h.keeps.obj l hl ho
    · rw [← h.keeps.proto l hl]
      by_cases hne : l = L x
      · subst hne
        simp only [protoOf]
        unfold DenseArray at hd hd0'
        rw [hd, hd0', hint]; rfl
      · simp only [protoOf, hobj l (Nat.lt_of_lt_of_le hl h.keeps.objs_size) hne]
  · intro y hy
    by_cases hye : y = x
    · subst hye; rw [hx']; trivial
    · rw [hother y hye]; exact h.oks y hy
  · intro y hy hoy
    by_cases hye : y = x
    · subst hye
      rw [hx']
      exact ⟨hd, hrealm, hown, horig⟩
    · rw [hother y hye] at hoy ⊢
      obtain ⟨hdy, h3, h4, h5⟩ := h.objs y hy hoy
      have hne : L y ≠ L x := h.distinct y x hy hx hoy hox hye (.inr hwr)
      exact ⟨(hkeep _ _ hdy hne (hout y hy hoy hye) (hnin y hy) (hzx y (.inl hy))).1, h3, h4, h5⟩
  · intro y z hy hz hoy hoz hne
    rw [hkind] at hoy hoz
    exact h.distinct y z hy hz hoy hoz hne
  · intro p hp
    obtain ⟨h1, h3⟩ := h.temps p hp
    have hne : p.1 ≠ L x := fun e => h3 x hx hox hwr e.symm
    exact ⟨by rw [hobj p.1 (lt_of_obj? h1) hne]; exact h1, fun y hy hoy => by rw [hkind] at hoy; exact h3 y hy hoy⟩

end RepL

/-! ## The swap -/

theorem Total.closeIfAbrupt' {α : Type} {s : State} {Q : Post α} {r : IteratorRecord} {call : Nat → CallFn}
    {c : Nat → M α} (h : Total c Q s) (ht : ∀ v s', ¬ Q.throw v s') :
    Total (fun k => JS.closeIfAbrupt (call k) r (c k)) Q s := by
  obtain ⟨k₀, ⟨o, s'⟩, hc, hq⟩ := h.converges
  cases o with
  | error e => cases e <;> first | cases hq | exact (ht _ _ hq).elim
  | ok v =>
    exact ⟨(.ok v, s'), ⟨k₀, fun k hk => by simp [JS.closeIfAbrupt, run_tryCatch, hc k hk]⟩, hq⟩

theorem converges_evalRef_index {st : State} {E : EnvLoc} {aN : String} {kE : Expr} {b kv : Value}
    (ha : lookupVar st E aN = some b) (hk : evalP st E kE = some kv) :
    Converges (evalRef · E (.index (.ident aN) kE)) st (.ok (.prop b kv b), st) := by
  refine Converges.of_succ ?_
  change Converges (fun k => evalExpr k E (.ident aN) >>= fun b' => evalExpr k E kE >>= fun kv' =>
    pure (Ref.prop b' kv' b')) st _
  exact (evalP_converges (.ident aN) (by simpa [evalP] using ha)).bind_ok
    ((evalP_converges kE hk).bind_ok (Converges.of_forall fun _ => rfl))

theorem converges_evalRef_indexP {st : State} {E : EnvLoc} {aE kE : Expr} {b kv : Value}
    (ha : evalP st E aE = some b) (hk : evalP st E kE = some kv) :
    Converges (evalRef · E (.index aE kE)) st (.ok (.prop b kv b), st) := by
  refine Converges.of_succ ?_
  change Converges (fun k => evalExpr k E aE >>= fun b' => evalExpr k E kE >>= fun kv' =>
    pure (Ref.prop b' kv' b')) st _
  exact (evalP_converges aE ha).bind_ok ((evalP_converges kE hk).bind_ok (Converges.of_forall fun _ => rfl))

theorem run_assignTarget_prop {st : State} {E : EnvLoc} {t : Expr} {l : Loc} {kv x : Value} {pk : PropertyKey}
    {st' : State} (hpk : propertyKeyP kv = some pk)
    (hput : ∀ call, run (putV call (.object l) pk x (.object l)) st = (.ok ⟨⟩, st')) (k : Nat) :
    run (assignTarget (k + 2) E t none (some (.prop (.object l) kv (.object l))) x) st = (.ok ⟨⟩, st') := by
  simp only [assignTarget, putRef, pure_bind, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, run_toPropertyKey hpk]
  exact hput _

/-- `[a[k₁], a[k₂]] = [v₁, v₂]` on the dense array that the expression `a` evaluates to without
effects, in every state that keeps the environment records and the objects other than the array,
with keys that depend only on the environment records and values without effects. -/
theorem total_swapA {st realm : State} {E : EnvLoc} {aE : Expr} {k1E k2E v1E v2E : Expr} {l : Loc}
    {vals : List Value} {x1 x2 : Value} {i1 i2 : Nat}
    (hw : World st) (hrw : World realm) (hrk : Kept realm st) (hlr : realm.objs.size ≤ l)
    (hd : DenseArray st l vals)
    (hl : ∀ st', (∀ e, st'.env? e = st.env? e) → st'.intrinsics = st.intrinsics →
      (∀ l', l' < st.objs.size → l' ≠ l → st'.obj? l' = st.obj? l') → evalP st' E aE = some (.object l))
    (hv1 : evalP st E v1E = some x1) (hv2 : evalP st E v2E = some x2)
    (hx1 : x1.Valid st) (hx2 : x2.Valid st)
    (henv1 : envOnly k1E = true) (henv2 : envOnly k2E = true)
    (hk1 : evalP st E k1E = some (.number (.ofNat i1))) (hk2 : evalP st E k2E = some (.number (.ofNat i2)))
    (hi1 : i1 < vals.length) (hi2 : i2 < vals.length) {Q : Post Value} (hthrow : ∀ v s, ¬ Q.throw v s)
    (hq : ∀ v st', World st' → (∀ e, st'.env? e = st.env? e) → st.envs.size ≤ st'.envs.size →
      st.objs.size ≤ st'.objs.size → (∀ l', l' < st.objs.size → l' ≠ l → st'.obj? l' = st.obj? l') →
      st'.intrinsics = st.intrinsics → st'.globalEnv = st.globalEnv →
      DenseArray st' l ((vals.set i1 x1).set i2 x2) → st'.host = st.host → Q.ok v st') :
    Total (evalExpr · E (.assign none (.array [.expr (.index aE k1E), .expr (.index aE k2E)])
      (.array [.expr v1E, .expr v2E]))) Q st := by
  apply Total.of_succ
  change Total (fun k => evalExpr k E (.array [.expr v1E, .expr v2E]) >>= fun v =>
    destructure k E (.array [.expr (.index aE k1E), .expr (.index aE k2E)]) v >>= fun _ => pure v) Q st
  apply Total.bind
  refine evalExpr_array (evalElems_expr (Total.of_converges (evalP_converges v1E hv1)
    (evalElems_expr (Total.of_converges (evalP_converges v2E hv2) (evalElems_nil ?_)))))
  refine ⟨by simp, ?_⟩
  show Total _ _ _
  rw [show [some x1, some x2] = [x1, x2].map some from rfl, literalArray_some _ [x1, x2]]
  simp only
  generalize hst1 : ({ st with objs := st.objs.push (denseArray st.intrinsics.arrayPrototype [x1, x2]) } : State) = st1
  have hd1 : DenseArray st1 st.objs.size [x1, x2] := by subst hst1; simp [DenseArray]
  have hw1 : World st1 := by
    subst hst1
    refine hw.pushObj (ObjWF.denseArray hw.arrayPrototype_lt (by simp) fun v hv => ?_)
    have hle : st.objs.size ≤ ({ st with objs := st.objs.push (denseArray st.intrinsics.arrayPrototype [x1, x2]) } : State).objs.size := by simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h <;> subst h
    · exact Value.Valid.mono hle hx1
    · exact Value.Valid.mono hle hx2
  have hkr1 : Kept realm st1 := by subst hst1; exact hrk.trans (Extends.pushObj _).kept
  apply Total.bind
  apply Total.of_succ
  apply Total.of_succ
  change Total (fun k => do
      let r ← getIterator (callFunction (k + 1)) (.object st.objs.size)
      let done ← assignElems (k + 1) E [.expr (.index aE k1E), .expr (.index aE k2E)] r false
      unless done do iteratorClose (callFunction (k + 1)) r) _ st1
  obtain ⟨r, hr2, hgi, hit2⟩ := run_getIterator_state hrw hkr1 hw1.cells hd1
  generalize hst2 : ({ st1 with objs := st1.objs.push (arrayIterator st1.intrinsics.arrayIteratorPrototype st.objs.size 0) } : State) = st2 at hgi hit2
  have he2 : st2.envs = st1.envs := by rw [← hst2]
  refine Total.bind_step hgi ?_
  apply Total.of_succ
  apply Total.of_succ
  apply Total.of_succ
  apply Total.of_succ
  conv => enter [1, k]; simp only [assignElems, closeUnlessDone, stepUnlessDone, Expr.splitDefault,
    Expr.isPattern, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  have henvs2 : ∀ e, st2.env? e = st.env? e := by
    intro e; simp only [State.env?, he2, ← hst1]
  have hint2 : st2.intrinsics = st.intrinsics := by rw [← hst2, ← hst1]
  have hold2 : ∀ l', l' < st.objs.size → l' ≠ l → st2.obj? l' = st.obj? l' := by
    intro l' hl' _
    rw [← hst2, ← hst1]
    have h1 : l' ≠ st.objs.size := by lomega
    have h2 : l' ≠ st.objs.size + 1 := by lomega
    simp [State.obj?, Array.getElem?_push, h1, h2]
  have hl2 : evalP st2 E aE = some (.object l) := hl st2 henvs2 hint2 hold2
  have hk12 : evalP st2 E k1E = some (.number (.ofNat i1)) := by rw [evalP_envs henvs2 E k1E henv1, hk1]
  apply Total.bind
  refine Total.closeIfAbrupt' (Total.of_converges ((converges_evalRef_indexP hl2 hk12).succ.succ.succ.succ.bind_ok
    (d := fun _ ref => pure (some ref)) (Converges.of_forall fun _ => rfl) |>.of_eq fun _ => (map_eq_pure_bind _ _).symm) ?_)
    (fun _ _ h => hthrow _ _ h)
  -- the first element
  obtain ⟨st3, hstep3, hit3, hst3⟩ := hit2.stepped_state (by simp : 0 < [x1, x2].length)
  refine Total.bind_step (fun k => hstep3 (k + 3)) ?_
  simp only [List.getElem_cons_zero, pure_bind, Bool.false_eq_true, ↓reduceIte]
  have hit2l : r.iterator < st2.objs.size := lt_of_obj? hit2.iter
  have hsz1 : st1.objs.size = st.objs.size + 1 := by rw [← hst1]; simp
  have hsz2 : st2.objs.size = st.objs.size + 2 := by rw [← hst2, ← hst1]; simp
  have hl1 : l < st.objs.size := hd.lt
  -- objects of the original state other than the new ones are kept
  have hold3 : ∀ l', l' < st.objs.size → st3.obj? l' = st.obj? l' := by
    intro l' hl'
    rw [hst3, Iterating.obj?_stepped hit2l, ite_eq_right (by lomega), ite_eq_right (by rw [hr2]; lomega)]
    rw [← hst2, ← hst1]
    have h1 : l' ≠ st.objs.size := by lomega
    have h2 : l' ≠ st.objs.size + 1 := by lomega
    simp [State.obj?, Array.getElem?_push, h1, h2]
  have hd3 : DenseArray st3 l vals := by
    simp only [DenseArray, hold3 l hl1, show st3.intrinsics = st.intrinsics by rw [hst3, ← hst2, ← hst1]; rfl]
    exact hd
  have hpk1 : propertyKeyP (.number (.ofNat i1)) = some (.ofNat i1) := by
    simp [propertyKeyP, Number.toJSString_ofNat (show i1 < 2^52 by have := hd.length_le hw; omega)]; rfl
  have hlen := hd.length_le hw
  apply Total.bind
  refine Total.closeIfAbrupt' (Total.of_forall (fun k => run_assignTarget_prop (k := k + 2) hpk1
    (fun call => run_putV_index hd3 hlen hi1)) ?_) (fun _ _ h => hthrow _ _ h)
  have hwf4 : ObjWF st3 l (denseArray st3.intrinsics.arrayPrototype (vals.set i1 x1)) := by
    have hw3 := hit3.world
    refine ObjWF.denseArray (hd3.proto_lt hw3) (by simp; omega) fun v hv => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    by_cases hj1 : j = i1
    · subst hj1; simp; exact Value.Valid.mono (by have := hit3.kept.objs_size; rw [hst3]; simp; lomega) hx1
    · simp [Ne.symm hj1]
      exact hd3.valid hw3 _ (List.getElem_mem _)
  have hit4 := hit3.setOther (l' := l) hlr (by lomega) (by rw [hr2]; lomega) (fun o' n ho' hk' => by
    rw [hd3] at ho'; cases ho'; simp [denseArray, arrayPrefix] at hk') hwf4
  generalize hst4 : ({ st3 with objs := st3.objs.set! l (denseArray st3.intrinsics.arrayPrototype (vals.set i1 x1)) } : State) = st4 at hit4 ⊢
  show Total _ _ st4
  have hint3 : st3.intrinsics = st.intrinsics := by rw [hst3, ← hst2, ← hst1]; rfl
  have hint4' : st4.intrinsics = st.intrinsics := by rw [← hst4]; exact hint3
  have henvs4 : ∀ e, st4.env? e = st.env? e := by
    intro e; rw [← hst4, hst3, ← hst2, ← hst1]; rfl
  have hl4 : evalP st4 E aE = some (.object l) := by
    refine hl st4 henvs4 hint4' fun l' hl' hne => ?_
    have h3 : st4.obj? l' = st3.obj? l' := by
      rw [← hst4]; simp [State.obj?, Array.set!_eq_setIfInBounds, Ne.symm hne]
    rw [h3, hold3 l' hl']
  have hk24 : evalP st4 E k2E = some (.number (.ofNat i2)) := by rw [evalP_envs henvs4 E k2E henv2, hk2]
  apply Total.bind
  refine Total.closeIfAbrupt' (Total.of_converges ((converges_evalRef_indexP hl4 hk24).succ.succ.succ.bind_ok
    (d := fun _ ref => pure (some ref)) (Converges.of_forall fun _ => rfl) |>.of_eq fun _ => (map_eq_pure_bind _ _).symm) ?_)
    (fun _ _ h => hthrow _ _ h)
  obtain ⟨st5, hstep5, hit5, hst5⟩ := hit4.stepped_state (by simp : 1 < [x1, x2].length)
  apply Total.bind
  refine Total.bind_step (fun k => hstep5 (k + 2)) (Total.pure ?_)
  show Total _ _ st5
  simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte]
  have hit4l : r.iterator < st4.objs.size := lt_of_obj? hit4.iter
  have hsz3 : st3.objs.size = st.objs.size + 3 := by rw [hst3]; simp [stepped, hsz2]
  have hsz4 : st4.objs.size = st.objs.size + 3 := by rw [← hst4]; simp [hsz3]
  have hint4 : st4.intrinsics = st.intrinsics := by rw [← hst4]; exact hint3
  have hl4o : st4.obj? l = some (denseArray st.intrinsics.arrayPrototype (vals.set i1 x1)) := by
    rw [← hst4]; simp only [hint3]
    simp [State.obj?, Array.set!_eq_setIfInBounds, show l < st3.objs.size by lomega]
  have hd5 : DenseArray st5 l (vals.set i1 x1) := by
    rw [hst5, DenseArray, Iterating.obj?_stepped hit4l, ite_eq_right (by lomega), ite_eq_right (by rw [hr2]; lomega)]
    simp [hint4, hl4o]
  have hpk2 : propertyKeyP (.number (.ofNat i2)) = some (.ofNat i2) := by
    simp [propertyKeyP, Number.toJSString_ofNat (show i2 < 2^52 by omega)]; rfl
  apply Total.bind
  refine Total.closeIfAbrupt' (Total.of_forall (fun k => run_assignTarget_prop (k := k + 1) hpk2
    (fun call => run_putV_index hd5 (by simp; omega) (by simp; omega))) ?_) (fun _ _ h => hthrow _ _ h)
  have hw5 := hit5.world
  have hint5 : st5.intrinsics = st.intrinsics := by rw [hst5]; simp [hint4]
  have hwf6 : ObjWF st5 l (denseArray st5.intrinsics.arrayPrototype ((vals.set i1 x1).set i2 x2)) := by
    refine ObjWF.denseArray (hd5.proto_lt hw5) (by simp; omega) fun v hv => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    by_cases hj2 : j = i2
    · subst hj2; simp; exact Value.Valid.mono (by have := hit5.kept.objs_size; rw [hst5]; simp; lomega) hx2
    · simp [Ne.symm hj2]
      exact hd5.valid hw5 _ (by simp)
  have hsz5 : st5.objs.size = st.objs.size + 4 := by rw [hst5]; simp [stepped, hsz4]
  have hit6 := hit5.setOther (l' := l) hlr (by lomega) (by rw [hr2]; lomega) (fun o' n ho' hk' => by
    rw [hd5] at ho'; cases ho'; simp [denseArray, arrayPrefix] at hk') hwf6
  generalize hst6 : ({ st5 with objs := st5.objs.set! l (denseArray st5.intrinsics.arrayPrototype ((vals.set i1 x1).set i2 x2)) } : State) = st6 at hit6 ⊢
  show Total _ _ st6
  simp only []
  refine Total.of_forall (fun k => hit6.close _) ?_
  show Total (fun _ => pure _) Q st6
  refine Total.pure (hq _ st6 hit6.world (fun e => ?_) ?_ ?_ (fun l' hl' hne => ?_) ?_ ?_ ?_ ?_)
  · rw [← hst6, hst5, ← hst4, hst3, ← hst2, ← hst1]; rfl
  · rw [← hst6, hst5, ← hst4, hst3, ← hst2, ← hst1]; simp [stepped]
  · rw [← hst6]; simp [hsz5]
  · have h1 : st6.obj? l' = st5.obj? l' := by
      rw [← hst6]; simp [State.obj?, Array.set!_eq_setIfInBounds, Ne.symm hne]
    have h2 : st5.obj? l' = st4.obj? l' := by
      rw [hst5, Iterating.obj?_stepped hit4l, ite_eq_right (by lomega), ite_eq_right (by rw [hr2]; lomega)]
    have h3 : st4.obj? l' = st3.obj? l' := by
      rw [← hst4]; simp [State.obj?, Array.set!_eq_setIfInBounds, Ne.symm hne]
    rw [h1, h2, h3, hold3 l' hl']
  · rw [← hst6]; exact hint5
  · rw [← hst6, hst5, ← hst4, hst3, ← hst2, ← hst1]; rfl
  · rw [← hst6]
    simp [DenseArray, State.obj?, Array.set!_eq_setIfInBounds,
      show l < st5.objs.size by lomega, hint5]
  · rw [← hst6, hst5, ← hst4, hst3, ← hst2, ← hst1]; rfl

/-- `[a[k₁], a[k₂]] = [v₁, v₂]` on the dense array that `a` names, with keys that depend only on
the environment records and values without effects. -/
theorem total_swap {st realm : State} {E : EnvLoc} {aN : String} {k1E k2E v1E v2E : Expr} {l : Loc}
    {vals : List Value} {x1 x2 : Value} {i1 i2 : Nat}
    (hw : World st) (hrw : World realm) (hrk : Kept realm st) (hlr : realm.objs.size ≤ l)
    (hd : DenseArray st l vals) (hl : lookupVar st E aN = some (.object l))
    (hv1 : evalP st E v1E = some x1) (hv2 : evalP st E v2E = some x2)
    (hx1 : x1.Valid st) (hx2 : x2.Valid st)
    (henv1 : envOnly k1E = true) (henv2 : envOnly k2E = true)
    (hk1 : evalP st E k1E = some (.number (.ofNat i1))) (hk2 : evalP st E k2E = some (.number (.ofNat i2)))
    (hi1 : i1 < vals.length) (hi2 : i2 < vals.length) {Q : Post Value} (hthrow : ∀ v s, ¬ Q.throw v s)
    (hq : ∀ v st', World st' → (∀ e, st'.env? e = st.env? e) → st.envs.size ≤ st'.envs.size →
      st.objs.size ≤ st'.objs.size → (∀ l', l' < st.objs.size → l' ≠ l → st'.obj? l' = st.obj? l') →
      st'.intrinsics = st.intrinsics → st'.globalEnv = st.globalEnv →
      DenseArray st' l ((vals.set i1 x1).set i2 x2) → st'.host = st.host → Q.ok v st') :
    Total (evalExpr · E (.assign none (.array [.expr (.index (.ident aN) k1E), .expr (.index (.ident aN) k2E)])
      (.array [.expr v1E, .expr v2E]))) Q st :=
  total_swapA hw hrw hrk hlr hd (fun st' he _ _ => by
      rw [← hl]; simp only [evalP, lookupVar, lookupBinding_envs he])
    hv1 hv2 hx1 hx2 henv1 henv2 hk1 hk2 hi1 hi2 hthrow hq

section eff

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- A destructuring swap of two elements of an array variable. -/
theorem eff_swap {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hwr : sl.var ∈ Δ.writable)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc))
    {k1E k2E v1E v2E : Expr} {fk1 fk2 : σ → Option Int} {fv1 fv2 : σ → Option α}
    (hk1 : SimPure Δ scs k1E fk1) (hk2 : SimPure Δ scs k2E fk2) (hv1 : SimPure Δ scs v1E fv1)
    (hv2 : SimPure Δ scs v2E fv2) (henv1 : envOnly k1E = true) (henv2 : envOnly k2E = true)
    (set : σ → Array α → σ) (hval : ∀ s a, Vars.val (set s a) sl.var = .arr (a.toList.map Enc.enc))
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (set s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) :
    SimEff (ρ := ρ) Δ scs (.assign none (.array [.expr (.index (.ident (VarNames.name sl.var)) k1E),
        .expr (.index (.ident (VarNames.name sl.var)) k2E)]) (.array [.expr v1E, .expr v2E]))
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
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  have hrealm := (hr.objs sl.var ⟨sl, hsl, rfl, hinit⟩ (by rw [hget s]; rfl)).2.1
  have hsize := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hb2' : k2.toNat < (get s).size := by simpa using hb2.2
  have hb2i : k2 < ((get s).size : Int) := by omega
  have hkey : ∀ k : Int, 0 ≤ k → Number.ofInt k = Number.ofNat k.toNat := fun k hk => by
    rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hk]
  refine total_swap (realm := Δ.realm) (i1 := k1.toNat) (i2 := k2.toNat) hr.world hr.realmWorld hr.realm.kept hrealm hd
    hl ev1 ev2 (Prim.valid _ _) (Prim.valid _ _) henv1 henv2 (by rw [ek1]; simp [Enc.enc, hkey k1 hb1.1])
    (by rw [ek2]; simp [Enc.enc, hkey k2 hb2.1]) (by simpa using hb1.2) (by simpa using hb2') (fun _ _ h => h)
    (fun v st' hw' henv' hes hos hobj hint hglob hd' hh' => ⟨set s (((get s).set! k1.toNat x1).set! k2.toNat x2),
      by simp [SM.step, hx1, hx2, hk1v, hk2v, upd, hb1, hb2i, hb2.1], L, ?_⟩)
  refine hr.change ⟨sl, hsl, rfl, hinit⟩ hwr (hget s) (hval s _) (hother s _) (hrand s _) hw' (fun e _ => henv' e) hes hos hobj hint hglob ?_ hh'
  simp only [map_enc_set]
  exact hd'

end eff

end JS.Shallow
