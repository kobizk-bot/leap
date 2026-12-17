import JS.Types.Safety.Block
import JS.Logic.Module

/-!
# Instantiating a scope

`instantiateLexical` declares a scope's `let` and `const` names uninitialized and binds each
function declaration to a new closure over the scope's record. From a new record, the result has
a closed form: the record's bindings, and the closure and prototype objects pushed in order.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

/-- The closure and prototype objects that the function declarations of a scope over the record
`n` create, from the object location `base` on. -/
def fnObjs (fp op : Loc) (n : EnvLoc) : Nat → List (String × Function) → List Obj
  | _, [] => []
  | base, (x, f) :: rest => Logic.closureObj f n (ofString x) fp (base + 1) ::
      Logic.prototypeObj op base :: fnObjs fp op n (base + 2) rest

theorem fnObjs_length (fp op : Loc) (n : EnvLoc) :
    ∀ (base : Nat) (fds : List (String × Function)), (fnObjs fp op n base fds).length = 2 * fds.length
  | _, [] => rfl
  | base, (_, _) :: rest => by
    simp only [fnObjs, List.length_cons, fnObjs_length fp op n (base + 2) rest]
    omega

theorem push_push_append (a : Array Obj) (x y : Obj) (l : List Obj) :
    (a.push x).push y ++ l.toArray = a ++ (x :: y :: l).toArray := by
  apply Array.ext'
  simp

/-- The function declarations of a scope, from a record that has none of their names. -/
theorem run_fn_loop {n : EnvLoc} :
    ∀ (fds : List (String × Function)) (σ : State) (r : EnvRec), σ.env? n = some r →
    (∀ p ∈ fds, r.vars.lookup p.1 = none) → (fds.map (·.1)).Nodup →
    (∀ p ∈ fds, Logic.IsNormalFunction p.2) →
    run (forIn fds PUnit.unit fun p _ => do
        declare n p.fst true none
        let v ← makeClosure p.snd n (ofString p.fst)
        initializeBinding n p.fst v
        pure (ForInStep.yield PUnit.unit)) σ =
      (.ok PUnit.unit, { σ with
        envs := σ.envs.set! n { r with vars := r.vars ++ Logic.functionBindings σ.objs.size fds },
        objs := σ.objs ++ (fnObjs σ.intrinsics.functionPrototype σ.intrinsics.objectPrototype n
          σ.objs.size fds).toArray })
  | [], σ, r, hr, _, _, _ => by
    simp only [List.forIn_nil, run_pure, Logic.functionBindings, List.append_nil, fnObjs]
    rw [show σ.objs ++ ([] : List Obj).toArray = σ.objs by simp]
    have hlt := Logic.lt_of_env? hr
    have hr' : σ.envs[n] = r := by
      simp only [State.env?, Array.getElem?_eq_getElem hlt] at hr
      exact Option.some.inj hr
    have : ({ r with } : EnvRec) = σ.envs[n] := by rw [hr']
    rw [this, Array.set!_eq_setIfInBounds, setIfInBounds_self _ _ hlt]
  | (x, f) :: rest, σ, r, hr, hnew, hnd, hnorm => by
    obtain ⟨nm, ps, rp, b, rfl⟩ := hnorm (x, f) (by simp)
    have hlt := Logic.lt_of_env? hr
    have hx : r.vars.lookup x = none := hnew (x, .mk nm ps rp b .normal) (by simp)
    let R1 : EnvRec := { r with vars := r.vars ++ [(x, ⟨none, true⟩)] }
    let σ1 : State := { σ with envs := σ.envs.set! n R1 }
    let C := Logic.closureObj (.mk nm ps rp b .normal) n (ofString x) σ.intrinsics.functionPrototype
      (σ.objs.size + 1)
    let P := Logic.prototypeObj σ.intrinsics.objectPrototype σ.objs.size
    let σ2 : State := { σ1 with objs := (σ1.objs.push C).push P }
    have h1 : run (declare n x true none) σ = (.ok ⟨⟩, σ1) := Logic.run_declare hr hx
    have h2 : run (makeClosure (.mk nm ps rp b .normal) n (ofString x)) σ1 =
        (.ok (.object σ.objs.size), σ2) := Logic.run_makeClosure_normal
    have hσ2 : σ2.env? n = some R1 := by simp [σ2, σ1, State.env?, Array.set!_eq_setIfInBounds, hlt]
    have hR1x : R1.vars.lookup x = some ⟨none, true⟩ := by
      simp only [R1]; rw [Logic.lookup_append_none hx]; simp
    have h3 := Logic.run_initializeBinding (v := .object σ.objs.size) hσ2 hR1x
    have hxr : x ∉ r.vars.map Prod.fst := by
      intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have := List.lookup_eq_none_iff.mp hx p hp
      simp at this
    let r' : EnvRec := { r with vars := r.vars ++ [(x, ⟨some (.object σ.objs.size), true⟩)] }
    have hupd : Logic.updateVars R1.vars x ⟨some (.object σ.objs.size), true⟩ = r'.vars := by
      simp only [R1, r']
      exact Logic.updateVars_mid hxr (by simp)
    let σ3 := Logic.writeBinding σ2 n R1 x ⟨some (.object σ.objs.size), true⟩
    have hσ3 : σ3.env? n = some r' := by
      have hn2 : n < σ2.envs.size := by simp [σ2, σ1, hlt]
      simp only [σ3, Logic.writeBinding_env?, ↓reduceIte, hn2, hupd]
      rfl
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.forIn_cons, run_bind, run_bind, h1]
    dsimp only
    rw [run_bind, h2]
    dsimp only
    rw [run_bind, h3]
    dsimp only
    rw [run_pure]
    dsimp only
    rw [run_fn_loop rest σ3 r' hσ3 (fun p hp => ?_) hnd.2 (fun p hp => hnorm p (by simp [hp]))]
    · simp only [σ3, σ2, σ1, Logic.writeBinding, r', R1, hupd, Array.set!_eq_setIfInBounds,
        Array.setIfInBounds_setIfInBounds, Array.size_push, Logic.functionBindings, List.append_assoc,
        List.singleton_append, fnObjs]
      congr 1
      simp only [State.mk.injEq]
      refine ⟨push_push_append _ _ _ _, ?_⟩
      simp
    · simp only [r', List.lookup_append, hnew p (by simp [hp]), Option.none_or]
      simp only [List.lookup_cons, List.lookup_nil]
      have : (p.1 == x) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp [this]

/-- The record of a scope after `instantiateLexical`: the bindings of `r₀`, a module's import
bindings, then the scope's declarations. -/
def scopeRec (r₀ : EnvRec) (base : Nat) (body : List Stmt) : EnvRec :=
  { r₀ with vars := r₀.vars ++ declared (lexicalNames body) ++ Logic.functionBindings base (functionDecls body) }

/-- The state after instantiating a scope in a new record `r₀` without bindings of its names. -/
def scopeState (s : State) (r₀ : EnvRec) (body : List Stmt) : State :=
  { s with
    envs := s.envs.push (scopeRec r₀ s.objs.size body),
    objs := s.objs ++ (fnObjs s.intrinsics.functionPrototype s.intrinsics.objectPrototype s.envs.size
      s.objs.size (functionDecls body)).toArray }

theorem run_instantiate {s : State} {r₀ : EnvRec} {body : List Stmt}
    (hr₀ : ∀ x ∈ (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1), r₀.vars.lookup x = none)
    (hnd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup)
    (hnorm : ∀ p ∈ functionDecls body, Logic.IsNormalFunction p.2) :
    run (instantiateLexical s.envs.size body) (s.pushEnv r₀) = (.ok (), scopeState s r₀ body) := by
  have hnd' := List.nodup_append.mp hnd
  simp only [instantiateLexical]
  have h0 : (s.pushEnv r₀).env? s.envs.size = some r₀ := pushEnv_env?_new
  rw [run_bind, run_declare_loop _ _ _ h0 (fun p hp => hr₀ _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    (by simpa [Function.comp_def] using hnd'.1)]
  dsimp only
  let r₁ : EnvRec := { r₀ with vars := r₀.vars ++ declared (lexicalNames body) }
  have h1 : ({ s.pushEnv r₀ with envs := (s.pushEnv r₀).envs.set! s.envs.size r₁ } : State).env? s.envs.size =
      some r₁ := by simp [State.env?, Array.set!_eq_setIfInBounds]
  have hloop := run_fn_loop (n := s.envs.size) (functionDecls body) _ r₁ h1
    (fun p hp => ?_) hnd'.2.1 hnorm
  · rw [run_bind, hloop]
    dsimp only
    rw [run_pure]
    simp only [scopeState, scopeRec, r₁, Array.set!_eq_setIfInBounds, Array.setIfInBounds_setIfInBounds]
    rw [← Array.set!_eq_setIfInBounds, push_set_size]
  · simp only [r₁, List.lookup_append]
    rw [hr₀ _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)), Option.none_or]
    apply Logic.lookup_none_of_not_mem
    intro hm
    have hm' : p.1 ∈ (lexicalNames body).map (·.1) := by simpa [declared] using hm
    exact hnd'.2.2 p.1 hm' p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) rfl

theorem fnObjs_get (fp op : Loc) (n : EnvLoc) :
    ∀ (base : Nat) (fds : List (String × Function)) (i : Nat) (hi : i < fds.length),
      (fnObjs fp op n base fds)[2 * i]? =
        some (Logic.closureObj fds[i].2 n (ofString fds[i].1) fp (base + 2 * i + 1)) ∧
      (fnObjs fp op n base fds)[2 * i + 1]? = some (Logic.prototypeObj op (base + 2 * i))
  | _, [], _, hi => by simp at hi
  | base, (x, f) :: rest, 0, _ => by simp [fnObjs]
  | base, (x, f) :: rest, i + 1, hi => by
    have ih := fnObjs_get fp op n (base + 2) rest i (by simpa using hi)
    simp only [fnObjs, List.getElem_cons_succ]
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by omega]
    simp only [List.getElem?_cons_succ]
    refine ⟨by rw [ih.1]; congr 3; omega, by rw [ih.2, show base + 2 + 2 * i = base + (2 * i + 2) by omega]⟩

/-- Every object a scope's function declarations create is a closure or a prototype object. -/
theorem fnObjs_mem {fp op : Loc} {n : EnvLoc} :
    ∀ {base : Nat} {fds : List (String × Function)} {j : Nat} {o : Obj},
      (fnObjs fp op n base fds)[j]? = some o →
      ∃ i, ∃ hi : i < fds.length,
        (j = 2 * i ∧ o = Logic.closureObj fds[i].2 n (ofString fds[i].1) fp (base + 2 * i + 1)) ∨
        (j = 2 * i + 1 ∧ o = Logic.prototypeObj op (base + 2 * i))
  | _, [], j, o, h => by simp [fnObjs] at h
  | base, (x, f) :: rest, 0, o, h => by
    simp only [fnObjs, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨0, by simp, .inl ⟨rfl, by simp [h]⟩⟩
  | base, (x, f) :: rest, 1, o, h => by
    simp only [fnObjs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨0, by simp, .inr ⟨rfl, by simp [h]⟩⟩
  | base, (x, f) :: rest, j + 2, o, h => by
    simp only [fnObjs, List.getElem?_cons_succ] at h
    obtain ⟨i, hi, hc⟩ := fnObjs_mem h
    refine ⟨i + 1, by simpa using hi, ?_⟩
    simp only [List.getElem_cons_succ]
    rw [show base + 2 * (i + 1) = base + 2 + 2 * i by omega]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨by omega, rfl⟩
    · exact .inr ⟨by omega, rfl⟩

section state

variable {s : State} {r₀ : EnvRec} {body : List Stmt}

theorem scopeState_obj?_old {l : Loc} (hl : l < s.objs.size) :
    (scopeState s r₀ body).obj? l = s.obj? l := by
  simp [scopeState, State.obj?, Array.getElem?_append_left hl]

theorem scopeState_obj?_new (j : Nat) :
    (scopeState s r₀ body).obj? (s.objs.size + j) =
      (fnObjs s.intrinsics.functionPrototype s.intrinsics.objectPrototype s.envs.size s.objs.size
        (functionDecls body))[j]? := by
  simp [scopeState, State.obj?, Array.getElem?_append_right]

theorem scopeState_objs_size : (scopeState s r₀ body).objs.size = s.objs.size + 2 * (functionDecls body).length := by
  simp [scopeState, fnObjs_length]

theorem scopeState_env?_old {l : EnvLoc} (hl : l < s.envs.size) :
    (scopeState s r₀ body).env? l = s.env? l := by
  simp [scopeState, State.env?, Array.getElem?_push, Nat.ne_of_lt hl]

theorem scopeState_env?_new : (scopeState s r₀ body).env? s.envs.size = some (scopeRec r₀ s.objs.size body) := by
  simp [scopeState, State.env?]

/-- The scope's record pushed, then its objects. -/
theorem scopeState_grows : Grows (s.pushEnv (scopeRec r₀ s.objs.size body)) (scopeState s r₀ body) where
  envs := fun _ => rfl
  objs := fun l o h => by
    have hl : l < s.objs.size := Logic.lt_of_obj? h
    rw [scopeState_obj?_old hl]; exact h
  objs_size := by simp [scopeState]
  envs_size := rfl
  intrinsics := rfl
  globalEnv := rfl

end state

/-- The declared type of a name of a scope. -/
def declTy (decls : List (String × VarTy)) (x : String) : Ty := ((decls.lookup x).map (·.ty)).getD .never

/-- The store typing with the closures of a scope's function declarations typed, from the object
location `base` on. -/
def StoreTy.withFns (W : StoreTy) (σ : List (String × Ty)) (decls : List (String × VarTy)) :
    Nat → List (String × Function) → StoreTy
  | _, [] => W
  | base, (x, _) :: rest =>
    (W.withObj base (.function ((declTy decls x).subst σ))).withFns σ decls (base + 2) rest

section withFns

variable {σ : List (String × Ty)} {decls : List (String × VarTy)}

theorem withFns_envs : ∀ (W : StoreTy) (base : Nat) (fds : List (String × Function)),
    (W.withFns σ decls base fds).envs = W.envs ∧ (W.withFns σ decls base fds).shared = W.shared
  | _, _, [] => ⟨rfl, rfl⟩
  | W, base, (_, _) :: rest => withFns_envs (W.withObj base _) (base + 2) rest

theorem withFns_objs_fn : ∀ (W : StoreTy) (base : Nat) (fds : List (String × Function)) (i : Nat)
    (hi : i < fds.length), (W.withFns σ decls base fds).objs (base + 2 * i) =
      some (.function ((declTy decls fds[i].1).subst σ))
  | _, _, [], _, hi => by simp at hi
  | W, base, (x, f) :: rest, i, hi => by
    simp only [StoreTy.withFns]
    cases i with
    | zero =>
      rw [withFns_objs_old (W.withObj base _) (base + 2) rest (by lomega)]
      simp [StoreTy.withObj]
    | succ i =>
      rw [show base + 2 * (i + 1) = base + 2 + 2 * i by lomega]
      exact withFns_objs_fn _ (base + 2) rest i (by simpa using hi)
where
  withFns_objs_old : ∀ (W : StoreTy) (base : Nat) (fds : List (String × Function)) {l : Loc},
      l < base → (W.withFns σ decls base fds).objs l = W.objs l
    | _, _, [], _, _ => rfl
    | W, base, (_, _) :: rest, l, hl => by
      simp only [StoreTy.withFns]
      rw [withFns_objs_old _ (base + 2) rest (by lomega)]
      simp [StoreTy.withObj, Nat.ne_of_lt hl]

/-- A location the closures do not take keeps its type. -/
theorem withFns_objs_other : ∀ (W : StoreTy) (base : Nat) (fds : List (String × Function)) {l : Loc},
    (∀ i < fds.length, l ≠ base + 2 * i) → (W.withFns σ decls base fds).objs l = W.objs l
  | _, _, [], _, _ => rfl
  | W, base, (_, _) :: rest, l, hl => by
    simp only [StoreTy.withFns]
    rw [withFns_objs_other _ (base + 2) rest (fun i hi => by
      have := hl (i + 1) (by simpa using hi); lomega)]
    have : l ≠ base := by have := hl 0 (by simp); simpa using this
    simp [StoreTy.withObj, this]

theorem withFns_objs_cases (W : StoreTy) (base : Nat) (fds : List (String × Function)) (l : Loc) :
    (W.withFns σ decls base fds).objs l = W.objs l ∨ ∃ i, ∃ hi : i < fds.length, l = base + 2 * i ∧
      (W.withFns σ decls base fds).objs l = some (.function ((declTy decls fds[i].1).subst σ)) := by
  by_cases h : ∃ i, ∃ hi : i < fds.length, l = base + 2 * i
  · obtain ⟨i, hi, rfl⟩ := h
    exact .inr ⟨i, hi, rfl, withFns_objs_fn W base fds i hi⟩
  · exact .inl (withFns_objs_other W base fds fun i hi he => h ⟨i, hi, he⟩)

theorem withFns_ext : ∀ (W : StoreTy) (base : Nat) (fds : List (String × Function)),
    (∀ l, base ≤ l → W.objs l = none) → W ≼ W.withFns σ decls base fds
  | W, _, [], _ => WorldExtends.refl W
  | W, base, (_, _) :: rest, h => by
    simp only [StoreTy.withFns]
    refine (StoreTy.withObj_ext (h base (Nat.le_refl _))).trans (withFns_ext _ (base + 2) rest ?_)
    intro l hl
    simp [StoreTy.withObj, show l ≠ base by lomega, h l (by lomega)]

theorem ObjOK.withFns {s : State} {o : Obj} {d : ObjTy} :
    ∀ (W : StoreTy) (base : Nat) (fds : List (String × Function)),
    (∀ l, base ≤ l → W.objs l = none) → ObjOK W s o d → ObjOK (W.withFns σ decls base fds) s o d
  | _, _, [], _, h => h
  | W, base, (_, _) :: rest, hfree, h => by
    simp only [StoreTy.withFns]
    refine ObjOK.withFns _ (base + 2) rest ?_ (h.withObj (hfree base (Nat.le_refl _)))
    intro l hl
    simp [StoreTy.withObj, show l ≠ base by lomega, hfree l (by lomega)]

theorem FlowOK.withFns {s : State} {env : EnvLoc} {Γ : Ctx} {σ' : List (String × Ty)} {Φ : Flow} :
    ∀ (W : StoreTy) (base : Nat) (fds : List (String × Function)),
    (∀ l, base ≤ l → W.objs l = none) → FlowOK W s env Γ σ' Φ →
      FlowOK (W.withFns σ decls base fds) s env Γ σ' Φ
  | _, _, [], _, h => h
  | W, base, (_, _) :: rest, hfree, h => by
    simp only [StoreTy.withFns]
    refine FlowOK.withFns _ (base + 2) rest ?_ (h.withObj (hfree base (Nat.le_refl _)))
    intro l hl
    simp [StoreTy.withObj, show l ≠ base by lomega, hfree l (by lomega)]

end withFns

theorem functionBindings_mem : ∀ {base : Nat} {fds : List (String × Function)} {xb : String × Binding},
    xb ∈ Logic.functionBindings base fds → ∃ i, i < fds.length ∧ xb.2 = ⟨some (.object (base + 2 * i)), true⟩
  | _, [], _, h => by simp [Logic.functionBindings] at h
  | base, (x, f) :: rest, xb, h => by
    simp only [Logic.functionBindings, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, he⟩ := functionBindings_mem h
      exact ⟨i + 1, by simpa using hi, by rw [he, show base + 2 + 2 * i = base + 2 * (i + 1) by omega]⟩

section cells

variable {s : State} {r₀ : EnvRec} {body : List Stmt}

/-- The cells of an instantiated scope are well-formed. -/
theorem scopeState_cells (hc : Logic.CellsWF s)
    (hwf : Logic.EnvWF s s.envs.size r₀) (hfp : s.intrinsics.functionPrototype < s.objs.size)
    (hop : s.intrinsics.objectPrototype < s.objs.size) :
    Logic.CellsWF (scopeState s r₀ body) := by
  have hsz := scopeState_objs_size (s := s) (r₀ := r₀) (body := body)
  have hes : (scopeState s r₀ body).envs.size = s.envs.size + 1 := by simp [scopeState]
  have hle : s.objs.size ≤ (scopeState s r₀ body).objs.size := by rw [hsz]; omega
  have hle' : s.envs.size ≤ (scopeState s r₀ body).envs.size := by rw [hes]; omega
  constructor
  · intro l o ho
    by_cases hl : l < s.objs.size
    · rw [scopeState_obj?_old hl] at ho
      exact (hc.objs l o ho).mono hle hle'
    · obtain ⟨j, rfl⟩ : ∃ j, l = s.objs.size + j := ⟨l - s.objs.size, by lomega⟩
      rw [scopeState_obj?_new] at ho
      have hj := (List.getElem?_eq_some_iff.mp ho).1
      rw [fnObjs_length] at hj
      obtain ⟨i, hi, hc'⟩ := fnObjs_mem ho
      rcases hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun p hp => ?_, fun kp hkp => ?_, ?_⟩
        · cases hp; lomega
        · simp only [Logic.closureObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
          rcases hkp with rfl | rfl | rfl <;> simp [Property.Valid, Value.Valid] <;> rw [hsz] <;> lomega
        · simp [Logic.closureObj, Logic.KindWF, Logic.ClosureWF, hes]
      · refine ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
        · cases hp; lomega
        · simp only [Logic.prototypeObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
          subst hkp
          simp [Property.Valid, Value.Valid]; rw [hsz]; lomega
  · intro e r he
    by_cases hl : e < s.envs.size
    · rw [scopeState_env?_old hl] at he
      exact (hc.envs e r he).mono hle
    · have he' : e = s.envs.size := by
        have := Logic.lt_of_env? he; rw [hes] at this; lomega
      subst he'
      rw [scopeState_env?_new] at he
      cases he
      refine ⟨fun o ho => hwf.outer o ho, fun xb hxb v hv => ?_, fun b hb => ?_⟩
      · simp only [scopeRec, List.mem_append] at hxb
        rcases hxb with (hxb | hxb) | hxb
        · exact (hwf.vars xb hxb v hv).mono hle
        · simp only [declared, List.mem_map] at hxb
          obtain ⟨_, _, rfl⟩ := hxb
          cases hv
        · obtain ⟨i, hi, hxb⟩ := functionBindings_mem hxb
          rw [hxb] at hv
          cases hv
          simp only [Value.Valid]
          rw [hsz]; lomega
      · obtain ⟨h1, h2, h3⟩ := hwf.this b hb
        exact ⟨fun v hv => (h1 v hv).mono hle, fun f hf => Nat.lt_of_lt_of_le (h2 f hf) hle, h3.mono hle⟩

end cells

/-- A state with a new record that also binds function declarations to new closures over it,
and the closure and prototype objects pushed in order. -/
def fnState (s : State) (r : EnvRec) (fds : List (String × Function)) : State :=
  { s with
    envs := s.envs.push { r with vars := r.vars ++ Logic.functionBindings s.objs.size fds },
    objs := s.objs ++ (fnObjs s.intrinsics.functionPrototype s.intrinsics.objectPrototype s.envs.size
      s.objs.size fds).toArray }

section fnState

variable {s : State} {r : EnvRec} {fds : List (String × Function)}

theorem fnState_obj?_old {l : Loc} (hl : l < s.objs.size) : (fnState s r fds).obj? l = s.obj? l := by
  simp [fnState, State.obj?, Array.getElem?_append_left hl]

theorem fnState_obj?_new (j : Nat) :
    (fnState s r fds).obj? (s.objs.size + j) =
      (fnObjs s.intrinsics.functionPrototype s.intrinsics.objectPrototype s.envs.size s.objs.size fds)[j]? := by
  simp [fnState, State.obj?, Array.getElem?_append_right]

theorem fnState_objs_size : (fnState s r fds).objs.size = s.objs.size + 2 * fds.length := by
  simp [fnState, fnObjs_length]

theorem fnState_env?_old {l : EnvLoc} (hl : l < s.envs.size) : (fnState s r fds).env? l = s.env? l := by
  simp [fnState, State.env?, Array.getElem?_push, Nat.ne_of_lt hl]

theorem fnState_env?_new :
    (fnState s r fds).env? s.envs.size = some { r with vars := r.vars ++ Logic.functionBindings s.objs.size fds } := by
  simp [fnState, State.env?]

theorem fnState_grows :
    Grows (s.pushEnv { r with vars := r.vars ++ Logic.functionBindings s.objs.size fds }) (fnState s r fds) where
  envs := fun _ => rfl
  objs := fun l o h => by
    have hl : l < s.objs.size := Logic.lt_of_obj? h
    rw [fnState_obj?_old hl]; exact h
  objs_size := by simp [fnState]
  envs_size := rfl
  intrinsics := rfl
  globalEnv := rfl

/-- The cells of the state are well-formed. -/
theorem fnState_cells (hc : Logic.CellsWF s) (hwf : Logic.EnvWF s s.envs.size r)
    (hfp : s.intrinsics.functionPrototype < s.objs.size) (hop : s.intrinsics.objectPrototype < s.objs.size) :
    Logic.CellsWF (fnState s r fds) := by
  have hsz := fnState_objs_size (s := s) (r := r) (fds := fds)
  have hes : (fnState s r fds).envs.size = s.envs.size + 1 := by simp [fnState]
  have hle : s.objs.size ≤ (fnState s r fds).objs.size := by rw [hsz]; omega
  have hle' : s.envs.size ≤ (fnState s r fds).envs.size := by rw [hes]; omega
  constructor
  · intro l o ho
    by_cases hl : l < s.objs.size
    · rw [fnState_obj?_old hl] at ho
      exact (hc.objs l o ho).mono hle hle'
    · obtain ⟨j, rfl⟩ : ∃ j, l = s.objs.size + j := ⟨l - s.objs.size, by lomega⟩
      rw [fnState_obj?_new] at ho
      have hj := (List.getElem?_eq_some_iff.mp ho).1
      rw [fnObjs_length] at hj
      obtain ⟨i, hi, hc'⟩ := fnObjs_mem ho
      rcases hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun p hp => ?_, fun kp hkp => ?_, ?_⟩
        · cases hp; lomega
        · simp only [Logic.closureObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
          rcases hkp with rfl | rfl | rfl <;> simp [Property.Valid, Value.Valid] <;> rw [hsz] <;> lomega
        · simp [Logic.closureObj, Logic.KindWF, Logic.ClosureWF, hes]
      · refine ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
        · cases hp; lomega
        · simp only [Logic.prototypeObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
          subst hkp
          simp [Property.Valid, Value.Valid]; rw [hsz]; lomega
  · intro e r' he
    by_cases hl : e < s.envs.size
    · rw [fnState_env?_old hl] at he
      exact (hc.envs e r' he).mono hle
    · have he' : e = s.envs.size := by
        have := Logic.lt_of_env? he; rw [hes] at this; lomega
      subst he'
      rw [fnState_env?_new] at he
      cases he
      refine ⟨fun o ho => hwf.outer o ho, fun xb hxb v hv => ?_, fun b hb => ?_⟩
      · rcases List.mem_append.mp hxb with hxb | hxb
        · exact (hwf.vars xb hxb v hv).mono hle
        · obtain ⟨i, hi, hxb⟩ := functionBindings_mem hxb
          rw [hxb] at hv
          cases hv
          simp only [Value.Valid]
          rw [hsz]; lomega
      · obtain ⟨h1, h2, h3⟩ := hwf.this b hb
        exact ⟨fun v hv => (h1 v hv).mono hle, fun f hf => Nat.lt_of_lt_of_le (h2 f hf) hle, h3.mono hle⟩

/-- The closures of the state run functions of the fragment when the declared functions are. -/
theorem fnState_closures (hfr : ∀ p ∈ fds, p.2.inFragment = true) (hf : FragmentClosures s) :
    FragmentClosures (fnState s r fds) := by
  intro l o c ho hk
  by_cases hl : l < s.objs.size
  · rw [fnState_obj?_old hl] at ho
    exact hf l o c ho hk
  · obtain ⟨j, rfl⟩ : ∃ j, l = s.objs.size + j := ⟨l - s.objs.size, by lomega⟩
    rw [fnState_obj?_new] at ho
    obtain ⟨i, hi, hc⟩ := fnObjs_mem ho
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [Logic.closureObj, ObjKind.closure.injEq] at hk
      subst hk
      exact ⟨_, rfl, hfr _ (List.getElem_mem hi)⟩
    · simp [Logic.prototypeObj] at hk

/-- The function declarations of a scope, in a record just pushed. -/
theorem run_fn_loop_push (hnone : ∀ p ∈ fds, r.vars.lookup p.1 = none) (hnd : (fds.map (·.1)).Nodup)
    (hnorm : ∀ p ∈ fds, Logic.IsNormalFunction p.2) :
    run (forIn fds PUnit.unit fun p _ => do
        declare s.envs.size p.fst true none
        let v ← makeClosure p.snd s.envs.size (ofString p.fst)
        initializeBinding s.envs.size p.fst v
        pure (ForInStep.yield PUnit.unit)) (s.pushEnv r) = (.ok PUnit.unit, fnState s r fds) := by
  rw [run_fn_loop fds _ r pushEnv_env?_new hnone hnd hnorm]
  simp only [fnState, Logic.push_set]

end fnState

theorem lookup_declared_mem : ∀ {names : List (String × Bool)} {x : String} {m : Bool},
    (names.map (·.1)).Nodup → (x, m) ∈ names → (declared names).lookup x = some ⟨none, m⟩
  | [], _, _, _, h => by cases h
  | (y, m') :: names, x, m, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [declared, List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp h with he | hm
    · cases he; simp
    · have hne : (x == y) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨(x, m), hm, rfl⟩)
      simp only [hne]
      exact lookup_declared_mem hnd.2 hm

theorem lookup_declared_none {names : List (String × Bool)} {x : String}
    (h : x ∉ names.map (·.1)) : (declared names).lookup x = none := by
  apply Logic.lookup_none_of_not_mem
  simpa [declared] using h

section lookups

variable {r₀ : EnvRec} {base : Nat} {body : List Stmt}
  (hnd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup)
include hnd

theorem scopeRec_lexical {x : String} {m : Bool} (h₀ : r₀.vars.lookup x = none) (h : (x, m) ∈ lexicalNames body) :
    (scopeRec r₀ base body).vars.lookup x = some ⟨none, m⟩ := by
  have hnd' := List.nodup_append.mp hnd
  simp only [scopeRec, List.lookup_append, h₀, Option.none_or, lookup_declared_mem hnd'.1 h, Option.some_or]

theorem scopeRec_fn (i : Nat) (hi : i < (functionDecls body).length)
    (h₀ : r₀.vars.lookup (functionDecls body)[i].1 = none) :
    (scopeRec r₀ base body).vars.lookup (functionDecls body)[i].1 =
      some ⟨some (.object (base + 2 * i)), true⟩ := by
  have hnd' := List.nodup_append.mp hnd
  have hx : (functionDecls body)[i].1 ∉ (lexicalNames body).map (·.1) := fun hm =>
    hnd'.2.2 _ hm _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩) rfl
  simp only [scopeRec, List.lookup_append, h₀, lookup_declared_none hx, Option.none_or]
  exact Logic.functionBindings_lookup base _ hnd'.2.1 i hi

omit hnd in
theorem scopeRec_none {x : String} (h₀ : r₀.vars.lookup x = none) (hl : x ∉ (lexicalNames body).map (·.1))
    (hf : x ∉ (functionDecls body).map (·.1)) : (scopeRec r₀ base body).vars.lookup x = none := by
  simp only [scopeRec, List.lookup_append, h₀, lookup_declared_none hl, Option.none_or]
  exact Logic.lookup_none_of_not_mem (by rw [Logic.functionBindings_keys]; exact hf)

end lookups

theorem nodup_mem_lookup {decls : List (String × VarTy)} (hnd : (decls.map (·.1)).Nodup) {x : String}
    {vt : VarTy} (h : (x, vt) ∈ decls) : decls.lookup x = some vt := by
  induction decls with
  | nil => cases h
  | cons d ds ih =>
    obtain ⟨y, vt'⟩ := d
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with he | hm
    · cases he; simp
    · have hne : (x == y) = false := by
        simp only [beq_eq_false_iff_ne]
        rintro rfl
        exact hnd.1 (List.mem_map.mpr ⟨(x, vt), hm, rfl⟩)
      simp only [List.lookup_cons, hne]
      exact ih hnd.2 hm

section entry

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}
  {r₀ : EnvRec} {body : List Stmt} {decls : List (String × VarTy)}

/-- Instantiating a scope in a new record `r₀`: the store typing gains the record, typed with the
declarations, and the closures of the function declarations, typed with their declared types;
the facts of the enclosing scope hold in the record for the context extended with the
declarations. -/
theorem scope_entry (hs : StoreOK W s) (hl : LibraryOK W s) (henv : ∃ e, s.env? env = some e)
    (hro : r₀.outer = some env) (hru : r₀.unmodelled = []) (hri : r₀.indirect = []) (hrv : r₀.vars = [])
    (hwf₀ : Logic.EnvWF s s.envs.size r₀)
    (hσ : σ.map (·.1) = Γ.tvars) (hcl : Closed σ) (hΓ : (Γ.extend decls).WF)
    (hfresh : Γ.fresh (decls.map (·.1)) = true)
    (hlex : ∀ x m, (x, m) ∈ lexicalNames body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m)
    (hdecl : ∀ x vt, decls.lookup x = some vt →
      x ∈ (lexicalNames body).map (·.1) ∨ x ∈ (functionDecls body).map (·.1))
    (hfd : ∀ p ∈ functionDecls body, ∃ vt, decls.lookup p.1 = some vt ∧
      HasFunction (Γ.extend decls) p.2 vt.ty)
    (hnd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup)
    (hnorm : ∀ p ∈ functionDecls body, Logic.IsNormalFunction p.2 ∧ p.2.inFragment = true)
    (hcov : ∀ p ∈ functionDecls body, Γ.Covers p.2.summary.closure)
    (hwfd : decls.all (Γ.wf ·.2.ty) = true)
    (hvars : ∀ x vt, Γ.lookup x = some vt → ∃ l b bs, BindingAt s env x l b ∧ W.envs l = some bs ∧
      (x, vt.ty.subst σ) ∈ bs ∧ (vt.mutable = true → b.mutable = true) ∧
      (∀ v, bindingValue s l x b = some v → ∀ t, Φ.typeOf Γ x = some t → ValueHasType W v (t.subst σ)) ∧
      (Γ.stable x = true → x ∉ W.shared l) ∧
      (vt.mutable = true → x ∈ Γ.closureWritten → x ∈ W.shared l))
    (hscope : ∀ y l bs t, Resolves s env y l → W.envs l = some bs → (y, t) ∈ bs →
      (Γ.lookup y).isSome = true)
    (htypes : ∀ x t, (x, t) ∈ Φ.types → (Γ.lookup x).isSome = true)
    (hbounds : ∀ i a, (i, a) ∈ Φ.bounds → (Γ.lookup a).isSome = true ∧
      (∀ y, i = .var y → (Γ.lookup y).isSome = true) ∧ BoundHolds s env i a)
    (hthis : ∃ v, ThisIs (s.pushEnv (scopeRec r₀ s.objs.size body)) s.envs.size v ∧
      ValueHasType W v (Γ.this.subst σ))
    {Ψ : Flow} (hty : Ψ.types = Φ.types) (hbd : Ψ.bounds = Φ.bounds) :
    Step W s ((W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)).withFns σ decls
        s.objs.size (functionDecls body)) (scopeState s r₀ body) env {} [] ∧
      FlowOK ((W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)).withFns σ decls
        s.objs.size (functionDecls body)) (scopeState s r₀ body) s.envs.size (Γ.extend decls) σ Ψ := by
  have hndd := fresh_nodup hfresh
  have hgrow : Grows (s.pushEnv (scopeRec r₀ s.objs.size body)) (scopeState s r₀ body) := scopeState_grows
  have hext₁ := hs.withEnv_ext (blockTy σ decls) (blockShared Γ decls)
  have hfree : ∀ l, s.objs.size ≤ l →
      (W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)).objs l = none := by
    intro l hl
    cases h : W.objs l with
    | none => exact h
    | some d =>
      obtain ⟨o, ho, _⟩ := hs.objs l d h
      exact absurd (Logic.lt_of_obj? ho) (by lomega)
  have hext₂ := withFns_ext (σ := σ) (decls := decls) _ s.objs.size (functionDecls body) hfree
  have hext := hext₁.trans hext₂
  have hWenv := withFns_envs (σ := σ) (decls := decls)
    (W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)) s.objs.size (functionDecls body)
  have hn : (scopeState s r₀ body).env? s.envs.size = some (scopeRec r₀ s.objs.size body) :=
    scopeState_env?_new
  have tb {x l b} (h : BindingAt s env x l b) : BindingAt (scopeState s r₀ body) env x l b :=
    hgrow.binding h.pushEnv
  -- the declarations and their bindings
  have hfnty : ∀ i (hi : i < (functionDecls body).length) vt,
      decls.lookup (functionDecls body)[i].1 = some vt →
      ValueHasType ((W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)).withFns σ decls
        s.objs.size (functionDecls body)) (.object (s.objs.size + 2 * i)) (vt.ty.subst σ) := by
    intro i hi vt hvt
    obtain ⟨vt', hvt', hf⟩ := hfd _ (List.getElem_mem hi)
    rw [hvt] at hvt'
    cases hvt'
    obtain ⟨a, r, ps, rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
      generalize hT : vt.ty = T at hf
      generalize hg : (functionDecls body)[i].2 = g at hf
      cases hf; exact ⟨_, _, _, _, _, rfl⟩
    refine ValueHasType.of_fn (withFns_objs_fn _ s.objs.size (functionDecls body) i hi) ?_
      ⟨_, _, _, _, _, by rw [hF, Ty.subst_fn]⟩
    simp only [ObjTy.view, declTy, hvt, Option.map_some, Option.getD_some]
    exact sub_refl _
  have hrb : ∀ x vt, decls.lookup x = some vt → ∃ b, (scopeRec r₀ s.objs.size body).vars.lookup x = some b ∧
      (vt.mutable = true → b.mutable = true) ∧ ∀ v, b.value = some v →
        ValueHasType ((W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)).withFns σ decls
          s.objs.size (functionDecls body)) v (vt.ty.subst σ) := by
    intro x vt hvt
    rcases hdecl x vt hvt with hx | hx
    · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hx
      obtain ⟨vt', hvt', hm⟩ := hlex x' m hxm
      rw [hvt] at hvt'
      cases hvt'
      exact ⟨_, scopeRec_lexical hnd (by simp [hrv]) hxm, fun h => by rw [← hm]; exact h, fun v hv => by cases hv⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨_, scopeRec_fn hnd i hi (by simp [hrv]), fun _ => rfl, fun v hv => by cases hv; exact hfnty i hi vt hvt⟩
  have hrv : ∀ x, decls.lookup x = none → (scopeRec r₀ s.objs.size body).vars.lookup x = none := by
    intro x hx
    refine scopeRec_none (by simp [hrv]) (fun hm => ?_) (fun hm => ?_)
    · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hm
      obtain ⟨vt, hvt, _⟩ := hlex x' m hxm
      rw [hx] at hvt; cases hvt
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      obtain ⟨vt, hvt, _⟩ := hfd p hp
      rw [hx] at hvt; cases hvt
  -- the facts in the scope's record
  have hflow : FlowOK ((W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)).withFns σ decls
      s.objs.size (functionDecls body)) (scopeState s r₀ body) s.envs.size (Γ.extend decls) σ Ψ := by
    refine FlowOK.enter_rec (env := env) (Φ := Φ) hfresh (fun x vt hx => ?_) (fun y l bs t hr hwl hm => ?_) htypes
      (fun i a hi => ?_) hn (by simp [scopeRec, hro]) (by simp [scopeRec, hru]) (by simp [scopeRec, hri]) (fun x hx _ => hrv x hx) hrb
      (by rw [hWenv.1]; simp [StoreTy.withEnv]) (by rw [hWenv.2]; simp [StoreTy.withEnv]) hty hbd ?_
    · obtain ⟨l, b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := hvars x vt hx
      obtain ⟨hwl', hsh'⟩ := hext.2 l bs hwl
      exact ⟨l, b, bs, tb hb, hwl', hm, hmut, fun v hv t ht => ValueHasType.mono hext _
        (hval v (hs.bindingValue_old (fun _ h => scopeState_env?_old h) hwl ▸ hv) t ht),
        fun h => hsh' ▸ hst h, fun h1 h2 => hsh' ▸ hsh h1 h2⟩
    · have hr0 := (Preserves.pushEnv (W := W) (r := scopeRec r₀ s.objs.size body)).resolves_back hs
        (hgrow.resolves_back hr) henv
      obtain ⟨e, he⟩ := hr0.exists_target
      have hlt := Logic.lt_of_env? he
      rw [hWenv.1, (withEnv_old hlt).1] at hwl
      exact hscope y l bs t hr0 hwl hm
    · have hold : ∀ {y l b}, (Γ.lookup y).isSome = true → BindingAt s env y l b →
          bindingValue (scopeState s r₀ body) l y b = bindingValue s l y b := by
        intro y l b hy hb
        obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp hy
        obtain ⟨l', b', bs, hb', hwl, _⟩ := hvars y vt hvt
        obtain ⟨rfl, rfl⟩ := hb.unique hb'
        exact hs.bindingValue_old (fun _ h => scopeState_env?_old h) hwl
      obtain ⟨ha, hgi, la, ba, loc, len, w, m, hba, hbv, ho, hidx, hlt⟩ := hbounds i a hi
      refine ⟨ha, hgi, la, ba, loc, len, w, m, tb hba, (hold ha hba).symm ▸ hbv, ?_, ?_, hlt⟩
      · cases hlo : s.obj? loc with
        | none => rw [hlo] at ho; cases ho
        | some o => rw [hlo] at ho; rw [hgrow.objs loc o hlo]; exact ho
      · cases i with
        | lit _ => exact hidx
        | var y =>
          obtain ⟨li, bi, ni, hbi, hvi, hni⟩ := hidx
          exact ⟨li, bi, ni, tb hbi, (hold (hgi y rfl) hbi).symm ▸ hvi, hni⟩
    · obtain ⟨v, hv, hvt⟩ := hthis
      exact ⟨v, hgrow.this hv, ValueHasType.mono hext _ hvt⟩
  -- the store typing
  have henvs : ∀ l bs, ((W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)).withFns σ decls
      s.objs.size (functionDecls body)).envs l = some bs → (bs.map (·.1)).Nodup ∧
      ∃ e, (scopeState s r₀ body).env? l = some e ∧ ∀ x t, (x, t) ∈ bs → ∃ b, e.vars.lookup x = some b ∧
        ∀ v, b.value = some v → ValueHasType ((W.withEnv s.envs.size (blockTy σ decls)
          (blockShared Γ decls)).withFns σ decls s.objs.size (functionDecls body)) v t := by
    intro l bs h
    rw [hWenv.1] at h
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl
      subst hl
      cases h
      refine ⟨by rw [blockTy_names]; exact hndd, _, hn, fun x t hm => ?_⟩
      obtain ⟨⟨x', vt⟩, hmem, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨b, hb, _, hv⟩ := hrb x' vt (nodup_mem_lookup hndd hmem)
      exact ⟨b, hb, hv⟩
    · obtain ⟨hnd', e, he, hv⟩ := hs.envs l bs h
      refine ⟨hnd', e, by rw [scopeState_env?_old (Logic.lt_of_env? he)]; exact he, fun x t hm => ?_⟩
      obtain ⟨b, hb, hvb⟩ := hv x t hm
      exact ⟨b, hb, fun v h => ValueHasType.mono hext _ (hvb v h)⟩
  have himports := hs.imports_new hext (fun _ h => scopeState_env?_old h) rfl (fun l bs h h' => by
    rw [hWenv.1] at h
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl
      subst hl
      exact ⟨_, hn, by simp [scopeRec, hri]⟩
    · rw [h] at h'; cases h')
  have hentry := FlowOK.entry_of henvs himports hflow
  have hstore : StoreOK ((W.withEnv s.envs.size (blockTy σ decls) (blockShared Γ decls)).withFns σ decls
      s.objs.size (functionDecls body)) (scopeState s r₀ body) := by
    refine ⟨fun l d hd => ?_, henvs, scopeState_cells hs.cells hwf₀ hl.functionPrototype_lt
      hl.objectPrototype_lt, himports⟩
    rcases withFns_objs_cases _ s.objs.size (functionDecls body) l with h | ⟨i, hi, rfl, h⟩
    · rw [h] at hd
      obtain ⟨o, ho, hok⟩ := hs.objs l d hd
      exact ⟨o, by rw [scopeState_obj?_old (Logic.lt_of_obj? ho)]; exact ho,
        ObjOK.withFns _ _ _ hfree (hgrow.objOK (hok.pushEnv hs))⟩
    · rw [h] at hd
      cases hd
      obtain ⟨vt, hvt, hf⟩ := hfd _ (List.getElem_mem hi)
      obtain ⟨⟨nm, ps, rp, b, hfn⟩, hfrag⟩ := hnorm _ (List.getElem_mem hi)
      have ho := scopeState_obj?_new (s := s) (r₀ := r₀) (body := body) (2 * i)
      rw [(fnObjs_get _ _ _ _ _ i hi).1] at ho
      refine ⟨_, ho, ?_, ?_⟩
      · obtain ⟨a, r, ps', rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
          generalize hT : vt.ty = T at hf
          generalize hg : (functionDecls body)[i].2 = g at hf
          cases hf; exact ⟨_, _, _, _, _, rfl⟩
        simp only [declTy, hvt, Option.map_some, Option.getD_some, hF, Ty.subst_fn]
        exact ⟨_, _, _, _, _, rfl⟩
      simp only [Logic.closureObj]
      have hdt : declTy decls (functionDecls body)[i].1 = vt.ty := by simp [declTy, hvt]
      refine ⟨(functionDecls body)[i].2, Γ.extend decls, vt.ty, σ, rfl, by rw [hfn]; rfl, hf, hΓ, ?_,
        by rw [hdt], hσ, hcl, hentry, ?_⟩
      · have := List.all_eq_true.mp hwfd _ (lookup_mem hvt)
        simpa [Ctx.wf, Ctx.extend] using this
      · intro y hy l bs t hr hw hm
        obtain ⟨vt', hvt'⟩ := Option.isSome_iff_exists.mp (hflow.scope y l bs t hr hw hm)
        have hmut : vt'.mutable = true := by
          generalize hT : vt.ty = T at hf
          generalize hg : (functionDecls body)[i].2 = g at hf hy
          cases hf with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ _ ha =>
            have := List.all_eq_true.mp ha y hy
            simpa [hvt'] using this
        obtain ⟨l', b', bs', hb', _, _, _, _, _, hsh⟩ := hflow.vars y vt' hvt'
        rw [Resolves.unique hr hb'.1]
        exact hsh hmut (hcov _ (List.getElem_mem hi) y hy)
  refine ⟨⟨hext, hstore, ?_, ?_, ?_, ?_, ?_⟩, hflow⟩
  · refine ⟨by rw [scopeState_objs_size]; omega, by simp [scopeState], fun l e he => ?_,
      fun l o ho => .inr (by rw [scopeState_obj?_old (Logic.lt_of_obj? ho)]; exact ho), fun l len w h => ?_,
      rfl, rfl, fun l e e' h h' => by rw [scopeState_env?_old (Logic.lt_of_env? h), h] at h'; cases h'; rfl, rfl⟩
    · exact ⟨e, by rw [scopeState_env?_old (Logic.lt_of_env? he)]; exact he, rfl, rfl, rfl, fun _ => rfl,
        fun _ b hb hi => ⟨b, hb, hi⟩⟩
    · cases hlo : s.obj? l with
      | none => rw [hlo] at h; cases h
      | some o =>
        rw [hlo] at h
        exact ⟨len, w, by rw [scopeState_obj?_old (Logic.lt_of_obj? hlo), hlo]; exact h, Nat.le_refl _⟩
  · intro l bs x t e e' _ _ he he'
    rw [scopeState_env?_old (Logic.lt_of_env? he), he] at he'
    cases he'
    exact .inl rfl
  · intro l d h h'
    rcases withFns_objs_cases _ s.objs.size (functionDecls body) l with h1 | ⟨i, hi, rfl, h2⟩
    · rw [h1] at h; simp only [StoreTy.withEnv] at h; rw [h] at h'; cases h'
    · rw [h2] at h
      cases h
      exact ⟨by omega, fun _ _ h => by cases h⟩
  · intro l bs h h'
    rw [hWenv.1] at h
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl; rw [hl]; exact Nat.le_refl _
    · rw [h] at h'; cases h'
  · intro hfc l o c ho hk
    by_cases hl : l < s.objs.size
    · rw [scopeState_obj?_old hl] at ho
      exact hfc l o c ho hk
    · obtain ⟨j, rfl⟩ : ∃ j, l = s.objs.size + j := ⟨l - s.objs.size, by lomega⟩
      rw [scopeState_obj?_new] at ho
      obtain ⟨i, hi, hc⟩ := fnObjs_mem ho
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp only [Logic.closureObj, ObjKind.closure.injEq] at hk
        subst hk
        exact ⟨_, rfl, (hnorm _ (List.getElem_mem hi)).2⟩
      · simp [Logic.prototypeObj] at hk

end entry

section fnEntry

variable {W : StoreTy} {s : State} {r : EnvRec} {fds : List (String × Function)} {bs : List (String × Ty)}
  {sh : List String} {σ : List (String × Ty)} {decls : List (String × VarTy)}

/-- The store typing of a new record typed `bs` and of the closures of its function declarations,
typed with their declared types. -/
abbrev fnTy (W : StoreTy) (s : State) (bs : List (String × Ty)) (sh : List String) (σ : List (String × Ty))
    (decls : List (String × VarTy)) (fds : List (String × Function)) : StoreTy :=
  (W.withEnv s.envs.size bs sh).withFns σ decls s.objs.size fds

theorem fnTy_free (hs : StoreOK W s) : ∀ l, s.objs.size ≤ l → (W.withEnv s.envs.size bs sh).objs l = none := by
  intro l hl
  cases h : W.objs l with
  | none => exact h
  | some d =>
    obtain ⟨o, ho, _⟩ := hs.objs l d h
    exact absurd (Logic.lt_of_obj? ho) (by lomega)

theorem fnTy_ext (hs : StoreOK W s) : W ≼ fnTy W s bs sh σ decls fds :=
  (hs.withEnv_ext bs sh).trans (withFns_ext _ _ _ (fnTy_free hs))

/-- The state's store typing: the new record by `bs`, whose bindings hold values of their types,
and the closures by their declared types, their code typed in the context the record matches. -/
theorem fnState_storeOK {Γ : Ctx} {Ψ : Flow} (hs : StoreOK W s) (hl : LibraryOK W s)
    (hwf : Logic.EnvWF s s.envs.size r) (hri : r.indirect = []) (hbs : (bs.map (·.1)).Nodup)
    (hrec : ∀ x t, (x, t) ∈ bs → ∃ b, (r.vars ++ Logic.functionBindings s.objs.size fds).lookup x = some b ∧
      ∀ v, b.value = some v → ValueHasType (fnTy W s bs sh σ decls fds) v t)
    (hflow : FlowOK (fnTy W s bs sh σ decls fds) (fnState s r fds) s.envs.size Γ σ Ψ)
    (hfd : ∀ p ∈ fds, ∃ vt, decls.lookup p.1 = some vt ∧ HasFunction Γ p.2 vt.ty ∧ Γ.wf vt.ty = true ∧
      Γ.Covers p.2.summary.closure)
    (hnorm : ∀ p ∈ fds, Logic.IsNormalFunction p.2) (hΓ : Γ.WF) (hσ : σ.map (·.1) = Γ.tvars)
    (hcl : Closed σ) : StoreOK (fnTy W s bs sh σ decls fds) (fnState s r fds) := by
  have hfree := fnTy_free (bs := bs) (sh := sh) hs
  have hext : W ≼ fnTy W s bs sh σ decls fds := fnTy_ext hs
  have hWenv := withFns_envs (σ := σ) (decls := decls) (W.withEnv s.envs.size bs sh) s.objs.size fds
  have hgrow : Grows (s.pushEnv { r with vars := r.vars ++ Logic.functionBindings s.objs.size fds })
    (fnState s r fds) := fnState_grows
  have henvs : ∀ l bs', (fnTy W s bs sh σ decls fds).envs l = some bs' → (bs'.map (·.1)).Nodup ∧
      ∃ e, (fnState s r fds).env? l = some e ∧ ∀ x t, (x, t) ∈ bs' → ∃ b, e.vars.lookup x = some b ∧
        ∀ v, b.value = some v → ValueHasType (fnTy W s bs sh σ decls fds) v t := by
    intro l bs' h
    rw [hWenv.1] at h
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl'
      subst hl'
      cases h
      exact ⟨hbs, _, fnState_env?_new, fun x t hm => hrec x t hm⟩
    · obtain ⟨hnd', e, he, hv⟩ := hs.envs l bs' h
      refine ⟨hnd', e, by rw [fnState_env?_old (Logic.lt_of_env? he)]; exact he, fun x t hm => ?_⟩
      obtain ⟨b, hb, hvb⟩ := hv x t hm
      exact ⟨b, hb, fun v h => ValueHasType.mono hext _ (hvb v h)⟩
  have himports := hs.imports_new hext (fun _ h => fnState_env?_old h) rfl (fun l bs' h h' => by
    rw [hWenv.1] at h
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl'
      subst hl'
      exact ⟨{ r with vars := r.vars ++ Logic.functionBindings s.objs.size fds }, fnState_env?_new, by simpa using hri⟩
    · rw [h] at h'; cases h')
  have hentry := FlowOK.entry_of henvs himports hflow
  refine ⟨fun l d hd => ?_, henvs, fnState_cells hs.cells hwf hl.functionPrototype_lt hl.objectPrototype_lt,
    himports⟩
  rcases withFns_objs_cases _ s.objs.size fds l with h | ⟨i, hi, rfl, h⟩
  · rw [h] at hd
    obtain ⟨o, ho, hok⟩ := hs.objs l d hd
    exact ⟨o, by rw [fnState_obj?_old (Logic.lt_of_obj? ho)]; exact ho,
      ObjOK.withFns _ _ _ hfree (hgrow.objOK (hok.pushEnv hs))⟩
  · rw [h] at hd
    cases hd
    obtain ⟨vt, hvt, hf, hwft, hcov⟩ := hfd _ (List.getElem_mem hi)
    obtain ⟨nm, ps, rp, b, hfn⟩ := hnorm _ (List.getElem_mem hi)
    have ho := fnState_obj?_new (s := s) (r := r) (fds := fds) (2 * i)
    rw [(fnObjs_get _ _ _ _ _ i hi).1] at ho
    refine ⟨_, ho, ?_, ?_⟩
    · obtain ⟨a, r', ps', rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
        generalize hT : vt.ty = T at hf
        generalize hg : fds[i].2 = g at hf
        cases hf; exact ⟨_, _, _, _, _, rfl⟩
      simp only [declTy, hvt, Option.map_some, Option.getD_some, hF, Ty.subst_fn]
      exact ⟨_, _, _, _, _, rfl⟩
    simp only [Logic.closureObj]
    have hdt : declTy decls fds[i].1 = vt.ty := by simp [declTy, hvt]
    refine ⟨fds[i].2, Γ, vt.ty, σ, rfl, by rw [hfn]; rfl, hf, hΓ, hwft, by rw [hdt], hσ, hcl, hentry, ?_⟩
    intro y hy l bs' t hr hw hm
    obtain ⟨vt', hvt'⟩ := Option.isSome_iff_exists.mp (hflow.scope y l bs' t hr hw hm)
    have hmut : vt'.mutable = true := by
      generalize hT : vt.ty = T at hf
      generalize hg : fds[i].2 = g at hf hy
      cases hf with
      | mk _ _ _ _ _ _ _ _ _ _ _ _ _ ha =>
        have := List.all_eq_true.mp ha y hy
        simpa [hvt'] using this
    obtain ⟨l', b', bs'', hb', _, _, _, _, _, hsh⟩ := hflow.vars y vt' hvt'
    rw [Resolves.unique hr hb'.1]
    exact hsh hmut (hcov y hy)

/-- Entering the new record after growing `s` to `sa`: a step from `s` that types the record and
the closures, changing nothing typed. -/
theorem Step.fnState_entry {sa : State} {env : EnvLoc} (hsa : StoreOK W sa) (hg : Grows s sa)
    (hm : sa.modules = s.modules) (hcl : ClosuresFrom s sa) (hok : StoreOK (fnTy W sa bs sh σ decls fds) (fnState sa r fds))
    (hfr : ∀ p ∈ fds, p.2.inFragment = true) :
    Step W s (fnTy W sa bs sh σ decls fds) (fnState sa r fds) env {} [] where
  ext := fnTy_ext hsa
  ok := hok
  preserves := by
    have hpa : Preserves W s sa := hg.preserves W hm
    have hpb : Preserves W sa (sa.pushEnv { r with vars := r.vars ++ Logic.functionBindings sa.objs.size fds }) :=
      Preserves.pushEnv
    have hpc : Preserves W (sa.pushEnv { r with vars := r.vars ++ Logic.functionBindings sa.objs.size fds })
      (fnState sa r fds) := fnState_grows.preserves W
    exact (hpa.trans (WorldExtends.refl W) (fun _ _ h h' => by rw [h] at h'; cases h') hpb).trans
      (WorldExtends.refl W) (fun _ _ h h' => by rw [h] at h'; cases h') hpc
  assigns := by
    intro l bs' x t e e' _ _ he he'
    have hlt := Logic.lt_of_env? he
    have : (fnState sa r fds).env? l = s.env? l := by
      rw [fnState_env?_old (by rw [hg.envs_size]; exact hlt), hg.envs]
    rw [this, he] at he'
    cases he'
    exact .inl rfl
  newObjs := by
    intro l d h h'
    rcases withFns_objs_cases _ sa.objs.size fds l with h1 | ⟨i, hi, rfl, h2⟩
    · rw [h1] at h; simp only [StoreTy.withEnv] at h; rw [h] at h'; cases h'
    · rw [h2] at h
      cases h
      exact ⟨Nat.le_trans hg.objs_size (by omega), fun _ _ h => by cases h⟩
  newEnvs := by
    intro l bs' h h'
    rw [(withFns_envs _ _ _).1] at h
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl; exact Nat.le_of_eq (by rw [hl, hg.envs_size])
    · rw [h] at h'; cases h'
  closures := fun hf => fnState_closures hfr (hcl.fragment hf)

end fnEntry

end JS.Types
