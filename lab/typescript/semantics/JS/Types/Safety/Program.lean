import JS.Types.Safety.Fuel
import JS.Types.Safety.RealmInit
import JS.Logic.Module

/-!
# Programs

A typed program evaluates from the initial realm as the spec's Link and Evaluate prescribe, in
depth-first order over its acyclic import graph. Linking a module creates its record after the
global one, with import bindings of the records of the modules it imports, already linked, and the
scope's declarations and function objects, all typed. Evaluating a module first evaluates the
modules it imports, then runs its body typed from the facts that hold in its record, and its normal
completion leaves every declaration initialized, so its exports hold values of their types.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)
open _root_.JS.JSString (ofString)

/-! ## Outcomes -/

/-- An abort that is not an unmodelled case. -/
def Modelled : Abort → Prop
  | .unsupported _ => False
  | _ => True

/-- The outcome of a computation: a normal result satisfies `Q`, and an abort is modelled. -/
def Sat {α : Type} (Q : α → State → Prop) : Except Abort α × State → Prop
  | (.ok a, s) => Q a s
  | (.error e, _) => Modelled e

theorem sat_bind {α β : Type} {c : M α} {d : α → M β} {s : State} {Q₁ : α → State → Prop}
    {Q : β → State → Prop} (h : Sat Q₁ (run c s)) (hd : ∀ a s', Q₁ a s' → Sat Q (run (d a) s')) :
    Sat Q (run (c >>= d) s) := by
  rw [run_bind]
  rcases hr : run c s with ⟨r, s'⟩
  rw [hr] at h
  cases r with
  | ok a => exact hd a s' h
  | error e => exact h

theorem sat_of_eq {α : Type} {c : M α} {s s' : State} {a : α} {Q : α → State → Prop}
    (h : run c s = (.ok a, s')) (hq : Q a s') : Sat Q (run c s) := by
  rw [h]; exact hq

/-- A loop whose body keeps an invariant indexed by the number of elements done. -/
theorem sat_forIn {α β : Type} (P : Nat → β → State → Prop) :
    ∀ (l : List α) (f : α → β → M (ForInStep β)) (j : Nat),
      (∀ i (hi : i < l.length) b σ, P (j + i) b σ →
        Sat (fun r σ' => ∃ b', r = .yield b' ∧ P (j + i + 1) b' σ') (run (f l[i] b) σ)) →
      ∀ b σ, P j b σ → Sat (fun b' σ' => P (j + l.length) b' σ') (run (forIn l b f) σ)
  | [], f, j, _, b, σ, h => by simpa [Sat] using h
  | a :: l, f, j, hf, b, σ, h => by
    rw [List.forIn_cons]
    refine sat_bind (hf 0 (by simp) b σ (by simpa using h)) (fun r σ' hr => ?_)
    obtain ⟨b', rfl, hb'⟩ := hr
    have := sat_forIn P l f (j + 1) (fun i hi b σ hP => by
      have h1 := hf (i + 1) (by simp; omega) b σ (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hP)
      simp only [List.getElem_cons_succ] at h1
      rwa [show j + (i + 1) + 1 = j + 1 + i + 1 by omega] at h1) b' σ' (by simpa using hb')
    rwa [show j + 1 + l.length = j + (a :: l).length by simp; omega] at this

/-- A loop without state whose body runs from the state of the elements done to that of one more. -/
theorem run_forIn_unit {α : Type} (S : Nat → State) :
    ∀ (l : List α) (f : α → PUnit → M (ForInStep PUnit)) (j : Nat),
      (∀ i (hi : i < l.length), run (f l[i] ⟨⟩) (S (j + i)) = (.ok (.yield ⟨⟩), S (j + i + 1))) →
      run (forIn l ⟨⟩ f) (S j) = (.ok ⟨⟩, S (j + l.length))
  | [], f, j, _ => by simp
  | a :: l, f, j, hf => by
    have h0 := hf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    rw [List.forIn_cons, run_bind, h0]
    dsimp only
    rw [run_forIn_unit S l f (j + 1) (fun i hi => by
      have := hf (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [show j + 1 + i = j + (i + 1) by omega, this])]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → r.length = l.length ∧
      ∀ i (hi : i < l.length) (hr : i < r.length), f l[i] = some r[i]
  | [], r, h => by simp at h; subst h; exact ⟨rfl, fun _ hi => by simp at hi⟩
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        have h' : b :: bs = r := by simpa [ha, hl] using h
        subst h'
        obtain ⟨hlen, hget⟩ := mapM_some hl
        refine ⟨by simp [hlen], fun i hi hr => ?_⟩
        cases i with
        | zero => exact ha
        | succ i => exact hget i (by simpa using hi) (by simpa using hr)

/-! ## Module records -/

/-- A module record's static fields, on which ResolveExport depends. -/
def _root_.JS.ModuleRecord.static (r : ModuleRecord) : ModuleRecord := { source := r.source, loaded := r.loaded }

theorem resolveExportFrom_static (ms : Array ModuleRecord) :
    ∀ bound, resolveExportFrom ms bound = resolveExportFrom (ms.map (·.static)) bound
  | 0 => by funext m n set; simp [resolveExportFrom]
  | bound + 1 => by
    funext m n set
    have ih := resolveExportFrom_static ms bound
    simp only [resolveExportFrom, ih, Array.getElem?_map]
    cases ms[m]? <;> rfl

theorem resolveBound_static (ms : Array ModuleRecord) : resolveBound (ms.map (·.static)) = resolveBound ms := by
  simp [resolveBound, Function.comp_def, ModuleRecord.static]

/-- The records of a state, whose static fields are those of the program's records. -/
def RecordsOf (p : Program) (ms : Array ModuleRecord) : Prop := ms.map (·.static) = p.records

theorem Program.records_static (p : Program) : p.records.map (·.static) = p.records := by
  simp [Program.records, ModuleRecord.static, Function.comp_def]

theorem RecordsOf.size {p : Program} {ms : Array ModuleRecord} (h : RecordsOf p ms) :
    ms.size = p.modules.length := by
  have := congrArg Array.size h
  simpa [Program.records] using this

/-- ResolveExport in a state whose records are the program's. -/
theorem run_resolveExport {p : Program} {s : State} (h : RecordsOf p s.modules) {m : Nat} {n : String}
    {r : Resolution} (hr : p.resolveExport m n = some r) : run (resolveExport m n) s = (.ok r, s) := by
  have hb : resolveBound s.modules = resolveBound p.records := by rw [← h, resolveBound_static]
  have he : resolveExportFrom s.modules (resolveBound s.modules) m n [] =
      resolveExportFrom p.records (resolveBound p.records) m n [] := by
    rw [hb, resolveExportFrom_static, h]
  unfold Program.resolveExport at hr
  obtain ⟨⟨r', set⟩, hrs, rfl⟩ := Option.map_eq_some_iff.mp hr
  simp only [resolveExport, run_bind, Logic.run_get]
  rw [he, hrs]
  rfl

theorem RecordsOf.set {p : Program} {ms : Array ModuleRecord} (h : RecordsOf p ms) {m : Nat}
    {r r' : ModuleRecord} (hm : ms[m]? = some r) (hs : r'.static = r.static) : RecordsOf p (ms.set! m r') := by
  unfold RecordsOf at *
  rw [← h]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_map, Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    split
    · rename_i hi; subst hi
      simp only [Array.getElem?_eq_some_iff] at hm
      obtain ⟨_, rfl⟩ := hm
      exact hs
    · rfl

/-! ## Reachable modules -/

/-- The module `k` is reachable from the module `m` of a program through module requests. -/
inductive Reaches (p : Program) : Nat → Nat → Prop
  | refl (m : Nat) : Reaches p m m
  | step {m j k : Nat} {pm : ProgramModule} {r : String} : p.modules[m]? = some pm → r ∈ pm.module.requests →
      pm.resolved.lookup r = some j → Reaches p j k → Reaches p m k

/-- The requests of each module of a program cover those of its re-exports, as ParseModule
computes them. -/
def ReexportsRequested (p : Program) : Prop :=
  ∀ (m : Nat) (pm : ProgramModule), p.modules[m]? = some pm →
    (∀ e ∈ pm.module.indirectExports, e.moduleRequest ∈ pm.module.requests) ∧
    ∀ r ∈ pm.module.starExports, r ∈ pm.module.requests

theorem _root_.JS.Program.records_getElem? (p : Program) (m : Nat) :
    p.records[m]? = (p.modules[m]?).map fun pm => { source := pm.module, loaded := pm.resolved } := by
  simp [Program.records]

theorem option_forIn_inv {α β : Type} (P : β → Prop) :
    ∀ (l : List α) (f : α → β → Option (ForInStep β)) (b : β), P b →
      (∀ a ∈ l, ∀ b, P b → ∀ r, f a b = some r → P (match r with | .done b' => b' | .yield b' => b')) →
      ∀ r, forIn l b f = some r → P r
  | [], f, b, hb, _, r, h => by
    have : b = r := by simpa using h
    subst this; exact hb
  | a :: l, f, b, hb, hf, r, h => by
    rw [List.forIn_cons] at h
    cases ha : f a b with
    | none => simp [ha] at h
    | some x =>
      have hx := hf a (by simp) b hb x ha
      rw [ha] at h
      cases x with
      | done b' =>
        have : b' = r := by simpa using h
        subst this; exact hx
      | yield b' =>
        exact option_forIn_inv P l f b' hx (fun a' ha' => hf a' (by simp [ha'])) r (by simpa using h)

/-- An export that resolves to a binding of the module `k` resolves through module requests. -/
theorem resolveExportFrom_reaches {p : Program} (hp : ReexportsRequested p) :
    ∀ bound m n set k y set', resolveExportFrom p.records bound m n set = some (.resolved (.binding k y), set') →
      Reaches p m k
  | 0, _, _, _, _, _, _, h => by simp [resolveExportFrom] at h
  | bound + 1, m, n, set, k, y, set', h => by
    simp only [resolveExportFrom] at h
    split at h
    · simp at h
    cases hr : p.records[m]? with
    | none => simp [hr] at h
    | some r =>
      rw [hr] at h
      have hr' := hr
      rw [p.records_getElem?] at hr'
      obtain ⟨pm, hpm, rfl⟩ := Option.map_eq_some_iff.mp hr'
      obtain ⟨hind, hstar⟩ := hp m pm hpm
      dsimp only [bind, Option.bind] at h
      have ihr := resolveExportFrom_reaches hp bound
      split at h
      · rename_i heq
        simp only [pure, Option.some.injEq, Prod.mk.injEq, Resolution.resolved.injEq,
          ResolvedBinding.binding.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact .refl m
      · split at h
        · rename_i e he
          have hem := List.mem_of_find?_eq_some he
          cases hj : pm.resolved.lookup e.moduleRequest with
          | none => simp [ModuleRecord.importedModule?, hj] at h
          | some j =>
            simp only [ModuleRecord.importedModule?, hj] at h
            split at h
            · simp [pure] at h
            · exact .step hpm (hind e hem) hj (ihr _ _ _ _ _ _ h)
        · split at h
          · simp [pure] at h
          · split at h
            · simp at h
            · rename_i st hl
              have hinv := option_forIn_inv (fun st : Option (Resolution × List (Nat × String)) × Option ResolvedBinding ×
                  List (Nat × String) => (∀ x, st.1 = some x → x.1 = .ambiguous) ∧
                    ∀ k' y', st.2.1 = some (.binding k' y') → Reaches p m k') pm.module.starExports _ _
                ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩ (fun r hr st hst res hres => ?_) st hl
              · simp only at h
                split at h
                · rename_i x hx
                  have := hinv.1 x hx
                  simp only [pure, Option.some.injEq] at h
                  subst h
                  cases this
                · rename_i hx
                  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨h1, _⟩ := h
                  cases hb : st.2.1 with
                  | none => rw [hb] at h1; cases h1
                  | some b =>
                    rw [hb] at h1
                    simp only [Option.elim, Resolution.resolved.injEq] at h1
                    subst h1
                    exact hinv.2 k y hb
              · cases hj : pm.resolved.lookup r with
                | none => simp [ModuleRecord.importedModule?, hj] at hres
                | some j =>
                  simp only [ModuleRecord.importedModule?, hj] at hres
                  cases hx : resolveExportFrom p.records bound j n st.2.2 with
                  | none => simp [hx] at hres
                  | some x =>
                    simp only [hx] at hres
                    obtain ⟨x₁, x₂⟩ := x
                    simp only at hres
                    split at hres
                    · simp only [pure, Option.some.injEq] at hres
                      subst hres
                      exact ⟨fun z hz => by simp at hz; subst hz; rfl, hst.2⟩
                    · simp only [pure, Option.some.injEq] at hres
                      subst hres
                      exact ⟨fun z hz => by simp at hz, hst.2⟩
                    · rename_i b hb
                      split at hres
                      · simp only [pure, Option.some.injEq] at hres
                        subst hres
                        refine ⟨fun z hz => by simp at hz, fun k' y' hk => ?_⟩
                        simp only [Option.some.injEq] at hk
                        subst hk
                        exact .step hpm (hstar r hr) hj (ihr _ _ _ _ _ _ hx)
                      · split at hres
                        · simp only [pure, Option.some.injEq] at hres
                          subst hres
                          exact ⟨fun z hz => by simp at hz; subst hz; rfl, hst.2⟩
                        · simp only [pure, Option.some.injEq] at hres
                          subst hres
                          exact ⟨fun z hz => by simp at hz, hst.2⟩

/-! ## Instantiating a module's scope -/

/-- The bindings of a module's imports, uninitialized and immutable (CreateImportBinding). -/
def importVars (imports : List (String × (EnvLoc × String))) : List (String × Binding) :=
  imports.map fun i => (i.1, { value := none, mutable := false })

/-- The `this` binding of a module's record. -/
def moduleThis : ThisBinding := { value := some .undefined, functionObject := none, newTarget := .undefined }

/-- The record of a module with its import bindings (NewModuleEnvironment, CreateImportBinding). -/
def importRec (g : EnvLoc) (imports : List (String × (EnvLoc × String))) : EnvRec :=
  { outer := some g, thisBinding := some moduleThis, vars := importVars imports, indirect := imports }

/-- The entry of an import binding a module record's import creates (InitializeEnvironment): a named
import of an export that resolves to a binding of a module whose record exists. -/
def importEntry (p : Program) (ms : Array ModuleRecord) (r : ModuleRecord) (ie : ImportEntry) :
    Option (String × (EnvLoc × String)) :=
  match ie.importName with
  | .name n =>
    match r.loaded.lookup ie.moduleRequest with
    | some j =>
      match p.resolveExport j n with
      | some (.resolved (.binding k y)) => ((ms[k]?).bind (·.environment)).map fun t => (ie.localName, (t, y))
      | _ => none
    | none => none
  | .namespaceObject => none

theorem run_getModule {s : State} {m : Nat} {r : ModuleRecord} (h : s.modules[m]? = some r) :
    run (getModule m) s = (.ok r, s) := by
  simp [getModule, run_bind, Logic.run_get, h]

/-- The state after NewModuleEnvironment of the module `m`: its empty record, and its module record
with the record's location. -/
def newModuleEnv (s : State) (m : Nat) (r : ModuleRecord) : State :=
  { s with envs := s.envs.push (importRec s.globalEnv []),
           modules := s.modules.set! m { r with environment := some s.envs.size } }

theorem run_moduleEnvironment_new {s : State} {m : Nat} {r : ModuleRecord} (hm : s.modules[m]? = some r)
    (henv : r.environment = none) :
    run (moduleEnvironment m) s = (.ok s.envs.size, newModuleEnv s m r) := by
  simp [moduleEnvironment, newModuleEnv, getModule, run_bind, Logic.run_map, hm, henv, Logic.run_get, Logic.run_allocEnv,
    modifyModule, setModule, importRec, importVars, moduleThis]

theorem run_moduleEnvironment_old {s : State} {m : Nat} {r : ModuleRecord} {t : EnvLoc}
    (hm : s.modules[m]? = some r) (henv : r.environment = some t) : run (moduleEnvironment m) s = (.ok t, s) := by
  simp [moduleEnvironment, run_bind, run_getModule hm, henv]

theorem run_initializeEnvironment {p : Program} {s : State} {m : Nat} {r : ModuleRecord}
    {ims : List (String × (EnvLoc × String))} (hrec : RecordsOf p s.modules) (hm : s.modules[m]? = some r)
    (henv : r.environment = none)
    (hind : r.source.indirectExports.all (fun e => p.resolveExport m e.exportName matches some (.resolved _)) = true)
    (hims : r.source.imports.mapM (importEntry p s.modules r) = some ims)
    (hvar : varNames r.source.body = [])
    (hfresh : ∀ x ∈ (lexicalNames r.source.body).map (·.1) ++ (functionDecls r.source.body).map (·.1),
      (importRec s.globalEnv ims).vars.lookup x = none)
    (hnd : ((lexicalNames r.source.body).map (·.1) ++ (functionDecls r.source.body).map (·.1)).Nodup)
    (hnorm : ∀ q ∈ functionDecls r.source.body, Logic.IsNormalFunction q.2) :
    run (initializeEnvironment m) s =
      (.ok (), { scopeState s (importRec s.globalEnv ims) r.source.body with
        modules := s.modules.set! m { r with environment := some s.envs.size } }) := by
  let ms₁ := s.modules.set! m { r with environment := some s.envs.size }
  have hrec₁ : RecordsOf p ms₁ := hrec.set hm rfl
  let S : Nat → State := fun i => { s with envs := s.envs.push (importRec s.globalEnv (ims.take i)), modules := ms₁ }
  obtain ⟨hlen, hget⟩ := mapM_some hims
  unfold initializeEnvironment
  rw [run_bind, run_getModule hm]
  dsimp only
  rw [run_bind, run_forIn_unit (fun _ => s) r.source.indirectExports _ 0 (fun i hi => ?_)]
  · dsimp only
    rw [run_bind, run_moduleEnvironment_new hm henv]
    dsimp only
    rw [run_bind, show newModuleEnv s m r = S 0 by simp [S, newModuleEnv, ms₁], run_forIn_unit S _ _ 0
      (fun i hi => ?_)]
    · dsimp only
      rw [hvar, run_bind, List.forIn_nil, run_pure]
      dsimp only
      have hS : S (0 + r.source.imports.length) = ({ s with modules := ms₁ } : State).pushEnv (importRec s.globalEnv ims) := by
        simp [S, State.pushEnv, ← hlen]
      rw [hS]
      exact run_instantiate (s := { s with modules := ms₁ }) (r₀ := importRec s.globalEnv ims)
        (body := r.source.body) hfresh hnd hnorm
    · simp only [Nat.zero_add] at hi ⊢
      have hie := hget i hi (by rw [hlen]; exact hi)
      generalize hie' : r.source.imports[i] = ie at hie
      unfold importEntry at hie
      rw [run_bind]
      cases hj : r.loaded.lookup ie.moduleRequest with
      | none => cases hn : ie.importName <;> simp [hn, hj] at hie
      | some j =>
        have hij : run (importedModule r ie.moduleRequest) (S i) = (.ok j, S i) := by
          simp [importedModule, ModuleRecord.importedModule?, hj]
        rw [hij]
        dsimp only
        cases hn : ie.importName with
        | namespaceObject => simp [hn] at hie
        | name n =>
          simp only [hn, hj] at hie
          dsimp only
          cases hres : p.resolveExport j n with
          | none => simp [hres] at hie
          | some res =>
            rcases res with (⟨k, y⟩ | ⟨k⟩) | _ | _ <;> simp [hres] at hie
            · obtain ⟨rk, hrk, hrkt⟩ := Option.bind_eq_some_iff.mp hie
              obtain ⟨t, hrkt, hentry⟩ := Option.map_eq_some_iff.mp hrkt
              have hrkt : rk.environment = some t := hrkt
              have hkm : k ≠ m := by
                rintro rfl; rw [hm] at hrk; cases hrk; rw [henv] at hrkt; cases hrkt
              have hrk₁ : (S i).modules[k]? = some rk := by
                simp only [S, ms₁, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm hkm)]
                exact hrk
              have hi' : i < ims.length := by rw [hlen]; exact hi
              have htake : ims.take (i + 1) = ims.take i ++ [(ie.localName, (t, y))] := by
                rw [List.take_add_one, List.getElem?_eq_getElem hi', hentry]; rfl
              have hSi : (S i).env? s.envs.size = some (importRec s.globalEnv (ims.take i)) := by
                simp [S, State.env?]
              rw [run_bind, run_resolveExport (s := S i) hrec₁ hres]
              dsimp only
              rw [run_bind]
              have hc : run (createImportBinding s.envs.size ie.localName k y) (S i) = (.ok (), S (i + 1)) := by
                simp only [createImportBinding, run_bind, run_moduleEnvironment_old hrk₁ hrkt, Logic.run_getEnv hSi,
                  setEnv, Logic.run_modify]
                simp only [S, htake, push_set_size, importRec, importVars, List.map_append, List.map_cons,
                  List.map_nil]
              rw [hc]
              rfl
  · have h1 := List.all_eq_true.mp hind _ (List.getElem_mem hi)
    cases hres : p.resolveExport m r.source.indirectExports[i].exportName with
    | none => rw [hres] at h1; cases h1
    | some res =>
      cases res with
      | resolved b =>
        rw [run_bind, run_resolveExport hrec hres]
        rfl
      | _ => rw [hres] at h1; cases h1

/-! ## The facts in a module's record -/

/-- The context of a module before its declarations: the globals, with the bindings closures of
its body assign. -/
def moduleOuter (cw : List String) : Ctx := { moduleCtx with closureWritten := cw }

theorem moduleOuter_WF (cw : List String) : (moduleOuter cw).WF := by
  refine ⟨fun x vt hx => ?_, show moduleCtx.wf moduleCtx.this = true by simp [Ctx.wf, moduleCtx, Ty.freeVars],
    show moduleCtx.lookup "arguments" = none by simp [Ctx.lookup, moduleCtx, globals]⟩
  have hmem := lookup_mem_beq hx
  simp only [moduleOuter, moduleCtx, globals, List.mem_cons, List.not_mem_nil, or_false] at hmem
  show moduleCtx.wf vt.ty = true
  rcases hmem with h | h | h | h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp [Ctx.wf, moduleCtx, mathFields, numberFn, intrinsicTy, Ty.freeVars]

theorem globals_immutable {x : String} {vt : VarTy} (h : globals.lookup x = some vt) : vt.mutable = false := by
  have hmem := lookup_mem_beq h
  simp only [globals, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

/-- The global record is the outermost. -/
def GlobalOuter (s : State) : Prop := ∃ g, s.env? s.globalEnv = some g ∧ g.outer = none

/-- The facts without current types or bounds hold in a module's record, from its structure: it
binds exactly the module's declarations `ds`, typed, after the global record; the globals are
typed in the realm. -/
theorem module_flow {W : StoreTy} {s : State} {n : EnvLoc} {e : EnvRec} {ds : List (String × VarTy)}
    {cw : List String} {Ψ : Flow}
    (hbt : ∀ {env l x b bs t v}, BindingAt s env x l b → W.envs l = some bs → (x, t) ∈ bs →
      bindingValue s l x b = some v → ValueHasType W v t)
    (hgty : W.envs s.globalEnv = some (globals.map fun xv => (xv.1, xv.2.ty)))
    (hgsh : W.shared s.globalEnv = [])
    (hginit : ∀ x vt, globals.lookup x = some vt → ∃ b, BindingAt s s.globalEnv x s.globalEnv b ∧ b.value.isSome = true)
    (hg : GlobalOuter s)
    (he : s.env? n = some e) (heo : e.outer = some s.globalEnv) (het : e.thisBinding = some moduleThis)
    (heu : e.unmodelled = []) (hW : W.envs n = some (blockTy [] ds))
    (hsh : W.shared n = blockShared (moduleOuter cw) ds)
    (hnames : ∀ x, (e.vars.lookup x).isSome = (ds.lookup x).isSome)
    (hmut : ∀ x vt b, ds.lookup x = some vt → e.vars.lookup x = some b → vt.mutable = true → b.mutable = true)
    (hfresh : moduleCtx.fresh (ds.map (·.1)) = true) (hty : Ψ.types = []) (hbd : Ψ.bounds = []) :
    FlowOK W s n ((moduleOuter cw).extend ds) [] Ψ := by
  have hnd := fresh_nodup hfresh
  obtain ⟨g, hge, hgo⟩ := hg
  have htyOf : ∀ x, Ψ.typeOf ((moduleOuter cw).extend ds) x = (((moduleOuter cw).extend ds).lookup x).map (·.ty) := by
    intro x; simp [Flow.typeOf, hty]
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hwl hm => ?_, fun x t hx => (by rw [hty] at hx; cases hx),
    fun i a hi => (by rw [hbd] at hi; cases hi), ?_⟩
  · rw [Ctx.extend_lookup] at hx
    cases hd : ds.lookup x with
    | some vt' =>
      rw [hd, Option.some_or] at hx
      cases hx
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (by rw [hnames, hd]; rfl : (e.vars.lookup x).isSome = true)
      have hbx : BindingAt s n x n b := ⟨.here he (by rw [hb]; rfl), e, he, hb⟩
      refine ⟨n, b, _, hbx, hW, blockTy_mem hd, hmut x vt b hd hb, fun v hv t ht => ?_, fun hst hsh' => ?_,
        fun hm hc => ?_⟩
      · rw [htyOf, Ctx.extend_lookup, hd] at ht
        simp only [Option.some_or, Option.map_some, Option.some.injEq] at ht
        subst ht
        exact hbt hbx hW (blockTy_mem hd) hv
      · rw [hsh, blockShared_iff hnd hd] at hsh'
        have hxd : x ∈ ds.map (·.1) := List.mem_map.mpr ⟨(x, vt), lookup_mem hd, rfl⟩
        unfold Ctx.stable at hst
        rw [Ctx.extend_lookup, hd, Option.some_or] at hst
        simp [Ctx.extend, hsh'.1, moduleOuter, hxd] at hst
        exact hst hsh'.2
      · rw [hsh]; exact (blockShared_iff hnd hd).mpr ⟨hm, hc⟩
    | none =>
      rw [hd, Option.none_or] at hx
      have hx' : globals.lookup x = some vt := hx
      have hxn : e.vars.lookup x = none := by
        cases h : e.vars.lookup x with
        | none => rfl
        | some _ => have := hnames x; rw [h, hd] at this; cases this
      obtain ⟨b, hb, _⟩ := hginit x vt hx'
      have hmemb : (x, vt.ty) ∈ globals.map fun xv => (xv.1, xv.2.ty) :=
        List.mem_map.mpr ⟨(x, vt), lookup_mem_beq hx', rfl⟩
      have hmut' := globals_immutable hx'
      have hbx : BindingAt s n x s.globalEnv b :=
        ⟨.outer he (by rw [hxn]; rfl) (by rw [heu]; rfl) heo hb.1, hb.2⟩
      refine ⟨s.globalEnv, b, _, hbx, hgty, by simpa using hmemb, fun h => (by rw [hmut'] at h; cases h),
        fun v hv t ht => ?_, fun _ => (by rw [hgsh]; simp), fun h => (by rw [hmut'] at h; cases h)⟩
      rw [htyOf, Ctx.extend_lookup, hd, Option.none_or] at ht
      simp only [moduleOuter, Ctx.lookup] at ht
      change (globals.lookup x).map (·.ty) = some t at ht
      rw [hx'] at ht
      cases ht
      simpa using hbt hbx hgty hmemb hv
  · cases hr with
    | here he' hy =>
      rw [he] at he'
      cases he'
      rw [Ctx.extend_lookup]
      have : (ds.lookup y).isSome = true := by rw [← hnames]; exact hy
      obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp this
      simp [hvt]
    | outer he' _ _ ho hr' =>
      rw [he] at he'
      cases he'
      rw [heo] at ho
      cases ho
      have hlg := Resolves.global_eq hge hgo hr'
      subst hlg
      rw [hgty] at hwl
      cases hwl
      obtain ⟨xv, hxv, hxe⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at hxe
      obtain ⟨rfl, _⟩ := hxe
      rw [Ctx.extend_lookup]
      cases ds.lookup xv.1 with
      | some _ => rfl
      | none =>
        show (globals.lookup xv.1).isSome = true
        exact List.lookup_isSome_iff.mpr ⟨xv, hxv, by simp⟩
  · exact ⟨.undefined, .here he het rfl, by simp [moduleOuter, moduleCtx, Ctx.extend, ValueHasType]⟩

/-! ## Linking a module -/

theorem lookup_importVars (ims : List (String × (EnvLoc × String))) (x : String) :
    (importVars ims).lookup x = (ims.lookup x).map fun _ => ⟨none, false⟩ := by
  induction ims with
  | nil => rfl
  | cons i ims ih =>
    obtain ⟨y, t⟩ := i
    by_cases h : x = y
    · subst h; simp [importVars]
    · simp only [importVars, List.map_cons, List.lookup_cons, show (x == y) = false by simp [h]] at ih ⊢
      exact ih

/-- The store typing of a linked module's record, typed with its imports and declarations `ds`, and
of its function objects, typed with their declared types. -/
abbrev modTy (W : StoreTy) (s : State) (ds : List (String × VarTy)) (cw : List String) (body : List Stmt) :
    StoreTy :=
  (W.withEnv s.envs.size (blockTy [] ds) (blockShared (moduleOuter cw) ds)).withFns [] ds s.objs.size
    (functionDecls body)

section entry

variable {W : StoreTy} {s : State} {ims : List (String × (EnvLoc × String))} {ds : List (String × VarTy)}
  {cw : List String} {body : List Stmt}

/-- What a module's typing says about its record: its imports bind declarations of linked modules'
records, and its declarations are those of its scope. -/
structure ModuleScope (W : StoreTy) (s : State) (ims : List (String × (EnvLoc × String)))
    (ds : List (String × VarTy)) (cw : List String) (body : List Stmt) : Prop where
  fresh : moduleCtx.fresh (ds.map (·.1)) = true
  wf : ds.all (moduleCtx.wf ·.2.ty) = true
  imports : ∀ x t y, ims.lookup x = some (t, y) → ∃ vt, ds.lookup x = some vt ∧ vt.mutable = false ∧
    ∃ bs et, W.envs t = some bs ∧ (y, vt.ty.subst []) ∈ bs ∧ y ∉ W.shared t ∧ s.env? t = some et ∧
      et.outer = some s.globalEnv ∧ (et.vars.lookup y).isSome = true
  lex : ∀ x m, (x, m) ∈ lexicalNames body → ∃ vt, ds.lookup x = some vt ∧ vt.mutable = m
  decl : ∀ x vt, ds.lookup x = some vt →
    (ims.lookup x).isSome = true ∨ x ∈ (lexicalNames body).map (·.1) ∨ x ∈ (functionDecls body).map (·.1)
  fd : ∀ p ∈ functionDecls body, ∃ vt, ds.lookup p.1 = some vt ∧ HasFunction ((moduleOuter cw).extend ds) p.2 vt.ty
  nd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup
  disjoint : ∀ x ∈ (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1), ims.lookup x = none
  norm : ∀ p ∈ functionDecls body, Logic.IsNormalFunction p.2 ∧ p.2.inFragment = true
  cov : ∀ p ∈ functionDecls body, ∀ y ∈ p.2.summary.closure.innerAssigned, y ∈ cw

variable (h : ModuleScope W s ims ds cw body)
include h

theorem ModuleScope.importVars_none {x : String} (hx : x ∈ (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)) :
    (importVars ims).lookup x = none := by
  rw [lookup_importVars, h.disjoint x hx]; rfl

/-- The record binds exactly the module's names: its import bindings, immutable, then its
declarations. -/
theorem ModuleScope.rec_lookup (base : Nat) (x : String) :
    ((scopeRec (importRec s.globalEnv ims) base body).vars.lookup x).isSome = (ds.lookup x).isSome ∧
    ∀ vt b, ds.lookup x = some vt → (scopeRec (importRec s.globalEnv ims) base body).vars.lookup x = some b →
      vt.mutable = true → b.mutable = true := by
  have hrv : (importRec s.globalEnv ims).vars = importVars ims := rfl
  cases hi : ims.lookup x with
  | some ty =>
    obtain ⟨t, y⟩ := ty
    obtain ⟨vt, hvt, hmut, _⟩ := h.imports x t y hi
    have hl : (scopeRec (importRec s.globalEnv ims) base body).vars.lookup x = some ⟨none, false⟩ := by
      simp [scopeRec, hrv, List.lookup_append, lookup_importVars, hi]
    refine ⟨by rw [hl, hvt]; rfl, fun vt' b hvt' hb hm => ?_⟩
    rw [hvt] at hvt'; cases hvt'; rw [hmut] at hm; cases hm
  | none =>
    have h0 : (importRec s.globalEnv ims).vars.lookup x = none := by rw [hrv, lookup_importVars, hi]; rfl
    by_cases hlx : x ∈ (lexicalNames body).map (·.1)
    · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hlx
      obtain ⟨vt, hvt, hm⟩ := h.lex x' m hxm
      have hl := scopeRec_lexical (base := base) (r₀ := importRec s.globalEnv ims) h.nd h0 hxm
      refine ⟨by rw [hl, hvt]; rfl, fun vt' b hvt' hb hm' => ?_⟩
      rw [hvt] at hvt'; cases hvt'; rw [hl] at hb; cases hb; rw [← hm]; exact hm'
    · by_cases hfx : x ∈ (functionDecls body).map (·.1)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hfx
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
        obtain ⟨vt, hvt, _⟩ := h.fd _ hp
        have hl := scopeRec_fn (base := base) (r₀ := importRec s.globalEnv ims) h.nd i hi' h0
        refine ⟨by rw [hl, hvt]; rfl, fun vt' b _ hb _ => ?_⟩
        rw [hl] at hb; cases hb; rfl
      · have hl := scopeRec_none (base := base) (r₀ := importRec s.globalEnv ims) h0 hlx hfx
        refine ⟨?_, fun vt b _ hb _ => by rw [hl] at hb; cases hb⟩
        rw [hl]
        cases hd : ds.lookup x with
        | none => rfl
        | some vt =>
          rcases h.decl x vt hd with h' | h' | h'
          · rw [hi] at h'; cases h'
          · exact absurd h' hlx
          · exact absurd h' hfx

/-- Linking a module: the state InitializeEnvironment leaves, with the module's record and function
objects typed, is a typed step. -/
theorem module_entry (hs : StoreOK W s) (hl : LibraryOK W s) (hg : GlobalOuter s) :
    Step W s (modTy W s ds cw body) (scopeState s (importRec s.globalEnv ims) body) s.globalEnv {} [] := by
  let r₀ := importRec s.globalEnv ims
  let fds := functionDecls body
  have hndd := fresh_nodup h.fresh
  have hgrow : Grows (s.pushEnv (scopeRec r₀ s.objs.size body)) (scopeState s r₀ body) := scopeState_grows
  have hfree : ∀ l, s.objs.size ≤ l →
      (W.withEnv s.envs.size (blockTy [] ds) (blockShared (moduleOuter cw) ds)).objs l = none := by
    intro l hl'
    cases hw : W.objs l with
    | none => exact hw
    | some d =>
      obtain ⟨o, ho, _⟩ := hs.objs l d hw
      exact absurd (Logic.lt_of_obj? ho) (by lomega)
  have hext₁ := hs.withEnv_ext (blockTy [] ds) (blockShared (moduleOuter cw) ds)
  have hext₂ := withFns_ext (σ := []) (decls := ds) _ s.objs.size fds hfree
  have hext : W ≼ modTy W s ds cw body := hext₁.trans hext₂
  have hWenv := withFns_envs (σ := []) (decls := ds)
    (W.withEnv s.envs.size (blockTy [] ds) (blockShared (moduleOuter cw) ds)) s.objs.size fds
  have hn : (scopeState s r₀ body).env? s.envs.size = some (scopeRec r₀ s.objs.size body) := scopeState_env?_new
  have hold : ∀ l, l < s.envs.size → (scopeState s r₀ body).env? l = s.env? l := fun _ h' => scopeState_env?_old h'
  have hWn : (modTy W s ds cw body).envs s.envs.size = some (blockTy [] ds) := by
    rw [hWenv.1]; simp [StoreTy.withEnv]
  have hWsh : (modTy W s ds cw body).shared s.envs.size = blockShared (moduleOuter cw) ds := by
    rw [hWenv.2]; simp [StoreTy.withEnv]
  have hWold : ∀ l, l < s.envs.size → (modTy W s ds cw body).envs l = W.envs l ∧
      (modTy W s ds cw body).shared l = W.shared l := by
    intro l hl'
    rw [hWenv.1, hWenv.2]
    exact withEnv_old hl'
  -- the function objects and the record's bindings
  have hfnty : ∀ i (hi : i < fds.length) vt, ds.lookup fds[i].1 = some vt →
      ValueHasType (modTy W s ds cw body) (.object (s.objs.size + 2 * i)) (vt.ty.subst []) := by
    intro i hi vt hvt
    obtain ⟨vt', hvt', hf⟩ := h.fd _ (List.getElem_mem hi)
    rw [hvt] at hvt'
    cases hvt'
    obtain ⟨a, r, ps, rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
      generalize hT : vt.ty = T at hf
      generalize hgf : fds[i].2 = g at hf
      cases hf; exact ⟨_, _, _, _, _, rfl⟩
    refine ValueHasType.of_fn (withFns_objs_fn _ s.objs.size fds i hi) ?_
      ⟨_, _, _, _, _, by rw [hF, Ty.subst_fn]⟩
    simp only [ObjTy.view, declTy, hvt, Option.map_some, Option.getD_some]
    exact sub_refl _
  have hrb : ∀ x vt, ds.lookup x = some vt → ∃ b, (scopeRec r₀ s.objs.size body).vars.lookup x = some b ∧
      ∀ v, b.value = some v → ValueHasType (modTy W s ds cw body) v (vt.ty.subst []) := by
    intro x vt hvt
    have hrv : r₀.vars = importVars ims := rfl
    cases hi : ims.lookup x with
    | some ty =>
      exact ⟨⟨none, false⟩, by simp [scopeRec, r₀, importRec, List.lookup_append, lookup_importVars, hi],
        fun v hv => by cases hv⟩
    | none =>
      have h0 : r₀.vars.lookup x = none := by rw [hrv, lookup_importVars, hi]; rfl
      rcases h.decl x vt hvt with hx | hx | hx
      · rw [hi] at hx; cases hx
      · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hx
        exact ⟨_, scopeRec_lexical h.nd h0 hxm, fun v hv => by cases hv⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
        exact ⟨_, scopeRec_fn h.nd i hi' h0, fun v hv => by cases hv; exact hfnty i hi' vt hvt⟩
  have henvs : ∀ l bs, (modTy W s ds cw body).envs l = some bs → (bs.map (·.1)).Nodup ∧
      ∃ e, (scopeState s r₀ body).env? l = some e ∧ ∀ x t, (x, t) ∈ bs → ∃ b, e.vars.lookup x = some b ∧
        ∀ v, b.value = some v → ValueHasType (modTy W s ds cw body) v t := by
    intro l bs hb
    rw [hWenv.1] at hb
    simp only [StoreTy.withEnv] at hb
    split at hb
    · rename_i hl'
      subst hl'
      cases hb
      refine ⟨by rw [blockTy_names]; exact hndd, _, hn, fun x t hm => ?_⟩
      obtain ⟨⟨x', vt⟩, hmem, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hrb x' vt (nodup_mem_lookup hndd hmem)
    · obtain ⟨hnd', e, he, hv⟩ := hs.envs l bs hb
      refine ⟨hnd', e, by rw [hold _ (Logic.lt_of_env? he)]; exact he, fun x t hm => ?_⟩
      obtain ⟨b, hb', hvb⟩ := hv x t hm
      exact ⟨b, hb', fun v h' => ValueHasType.mono hext _ (hvb v h')⟩
  obtain ⟨g, hge, hgo⟩ := hg
  have hglt : s.globalEnv < s.envs.size := Logic.lt_of_env? hge
  have hge' : (scopeState s r₀ body).env? (scopeState s r₀ body).globalEnv = some g := by
    rw [show (scopeState s r₀ body).globalEnv = s.globalEnv from rfl, hold _ hglt]; exact hge
  have himports : ImportsOK (modTy W s ds cw body) (scopeState s r₀ body) := by
    intro l bs hb
    by_cases hl' : l = s.envs.size
    · subst hl'
      rw [hWn] at hb
      cases hb
      refine ⟨_, hn, fun x t y hx => ?_⟩
      obtain ⟨vt, hvt, hmut, bs', et, hwt, hyt, hsh, het, heto, hy⟩ := h.imports x t y hx
      have htl := Logic.lt_of_env? het
      have hx₀ : ims.lookup x = some (t, y) := hx
      have hx' : (scopeRec r₀ s.objs.size body).vars.lookup x = some ⟨none, false⟩ := by
        simp [scopeRec, r₀, importRec, List.lookup_append, lookup_importVars, hx₀]
      have hwt' : (modTy W s ds cw body).envs t = some bs' := by rw [(hWold t htl).1]; exact hwt
      have hsh' : y ∉ (modTy W s ds cw body).shared t := by rw [(hWold t htl).2]; exact hsh
      have het' : (scopeState s r₀ body).env? t = some et := by rw [hold t htl]; exact het
      exact ⟨by rw [hx']; rfl, rfl, rfl, ⟨g, hge', hgo⟩, htl,
        ⟨vt.ty.subst [], bs', et, blockTy_mem hvt, hwt', hyt, hsh', het', heto, hy⟩⟩
    · cases hw0 : W.envs l with
      | none =>
        rw [hWenv.1] at hb
        simp only [StoreTy.withEnv, hl', ↓reduceIte] at hb
        rw [hw0] at hb; cases hb
      | some bs₀ =>
        have hbs := (hext.2 l bs₀ hw0).1
        rw [hb] at hbs
        cases hbs
        obtain ⟨e, he, hi⟩ := hs.imports l bs hw0
        exact ⟨e, by rw [hold _ (env?_lt he)]; exact he, fun x t y hx => (hi x t y hx).of_old hext hold rfl⟩
  have hgty : (modTy W s ds cw body).envs s.globalEnv = some (globals.map fun xv => (xv.1, xv.2.ty)) := by
    rw [(hWold _ hglt).1]; exact hl.globalTy
  have hgsh : (modTy W s ds cw body).shared s.globalEnv = [] := by
    rw [(hWold _ hglt).2]; exact hl.globalShared
  have hginit : ∀ x vt, globals.lookup x = some vt → ∃ b, BindingAt (scopeState s r₀ body) s.globalEnv x s.globalEnv b ∧
      b.value.isSome = true := by
    intro x vt hx
    obtain ⟨b, hb, hbv⟩ := hl.globalInit x vt hx
    exact ⟨b, hgrow.binding hb.pushEnv, hbv⟩
  have hflow : FlowOK (modTy W s ds cw body) (scopeState s r₀ body) s.envs.size ((moduleOuter cw).extend ds) []
      (entryFlow []) :=
    module_flow (binding_of henvs himports) hgty hgsh hginit ⟨g, hge', hgo⟩ hn rfl rfl rfl hWn hWsh
      (fun x => (h.rec_lookup s.objs.size x).1) (fun x vt b => (h.rec_lookup s.objs.size x).2 vt b) h.fresh rfl rfl
  have hΓ : ((moduleOuter cw).extend ds).WF := (moduleOuter_WF cw).extend h.wf (fresh_arguments h.fresh)
  have hwf₀ : Logic.EnvWF s s.envs.size r₀ := by
    refine ⟨fun o ho => by cases ho; exact hglt, fun xb hxb v hv => ?_, fun b hb => ?_⟩
    · simp only [r₀, importRec, importVars, List.mem_map] at hxb
      obtain ⟨_, _, rfl⟩ := hxb
      cases hv
    · simp only [r₀, importRec, Option.some.injEq] at hb
      subst hb
      exact ⟨fun v hv => by simp [moduleThis] at hv; subst hv; trivial, fun f hf => by simp [moduleThis] at hf, trivial⟩
  have hstore : StoreOK (modTy W s ds cw body) (scopeState s r₀ body) := by
    refine ⟨fun l d hd => ?_, henvs, scopeState_cells hs.cells hwf₀ hl.functionPrototype_lt hl.objectPrototype_lt,
      himports⟩
    rcases withFns_objs_cases _ s.objs.size fds l with h' | ⟨i, hi, rfl, h'⟩
    · rw [h'] at hd
      obtain ⟨o, ho, hok⟩ := hs.objs l d hd
      exact ⟨o, by rw [scopeState_obj?_old (Logic.lt_of_obj? ho)]; exact ho,
        ObjOK.withFns _ _ _ hfree (hgrow.objOK (hok.pushEnv hs))⟩
    · rw [h'] at hd
      cases hd
      obtain ⟨vt, hvt, hf⟩ := h.fd _ (List.getElem_mem hi)
      obtain ⟨⟨nm, ps, rp, b, hfn⟩, _⟩ := h.norm _ (List.getElem_mem hi)
      have ho := scopeState_obj?_new (s := s) (r₀ := r₀) (body := body) (2 * i)
      rw [(fnObjs_get _ _ _ _ _ i hi).1] at ho
      refine ⟨_, ho, ?_, ?_⟩
      · obtain ⟨a, r, ps', rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
          generalize hT : vt.ty = T at hf
          generalize hgf : fds[i].2 = g at hf
          cases hf; exact ⟨_, _, _, _, _, rfl⟩
        simp only [declTy, hvt, Option.map_some, Option.getD_some, hF, Ty.subst_fn]
        exact ⟨_, _, _, _, _, rfl⟩
      simp only [Logic.closureObj]
      have hdt : declTy ds fds[i].1 = vt.ty := by simp [declTy, hvt]
      refine ⟨fds[i].2, (moduleOuter cw).extend ds, vt.ty, [], rfl, by rw [hfn]; rfl, hf, hΓ, ?_,
        by rw [hdt], rfl, (fun _ h' => by cases h'), hflow, ?_⟩
      · have := List.all_eq_true.mp h.wf _ (lookup_mem hvt)
        simpa [Ctx.wf, Ctx.extend, moduleOuter] using this
      · intro y hy l bs t hr hw hm
        obtain ⟨vt', hvt'⟩ := Option.isSome_iff_exists.mp (hflow.scope y l bs t hr hw hm)
        have hmut : vt'.mutable = true := by
          generalize hT : vt.ty = T at hf
          generalize hgf : fds[i].2 = g at hf hy
          cases hf with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ _ ha =>
            have := List.all_eq_true.mp ha y hy
            simpa [hvt'] using this
        obtain ⟨l', b', bs', hb', _, _, _, _, _, hsh⟩ := hflow.vars y vt' hvt'
        rw [Resolves.unique hr hb'.1]
        exact hsh hmut (h.cov _ (List.getElem_mem hi) y hy)
  refine ⟨hext, hstore, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by rw [scopeState_objs_size]; omega, by simp [scopeState], fun l e he => ?_,
      fun l o ho => .inr (by rw [scopeState_obj?_old (Logic.lt_of_obj? ho)]; exact ho), fun l len w h' => ?_,
      rfl, rfl, fun l e e' h₁ h₂ => by rw [hold _ (Logic.lt_of_env? h₁), h₁] at h₂; cases h₂; rfl, rfl⟩
    · exact ⟨e, by rw [hold _ (Logic.lt_of_env? he)]; exact he, rfl, rfl, rfl, fun _ => rfl,
        fun _ b hb hi => ⟨b, hb, hi⟩⟩
    · cases hlo : s.obj? l with
      | none => rw [hlo] at h'; cases h'
      | some o =>
        rw [hlo] at h'
        exact ⟨len, w, by rw [scopeState_obj?_old (Logic.lt_of_obj? hlo), hlo]; exact h', Nat.le_refl _⟩
  · intro l bs x t e e' _ _ he he'
    rw [hold _ (Logic.lt_of_env? he), he] at he'
    cases he'
    exact .inl rfl
  · intro l d h₁ h₂
    rcases withFns_objs_cases _ s.objs.size fds l with h₃ | ⟨i, hi, rfl, h₄⟩
    · rw [h₃] at h₁; simp only [StoreTy.withEnv] at h₁; rw [h₁] at h₂; cases h₂
    · rw [h₄] at h₁
      cases h₁
      exact ⟨by omega, fun _ _ h' => by cases h'⟩
  · intro l bs h₁ h₂
    rw [hWenv.1] at h₁
    simp only [StoreTy.withEnv] at h₁
    split at h₁
    · rename_i hl'; rw [hl']; exact Nat.le_refl _
    · rw [h₁] at h₂; cases h₂
  · intro hfc l o c ho hk
    by_cases hl' : l < s.objs.size
    · rw [scopeState_obj?_old hl'] at ho
      exact hfc l o c ho hk
    · obtain ⟨j, rfl⟩ : ∃ j, l = s.objs.size + j := ⟨l - s.objs.size, by lomega⟩
      rw [scopeState_obj?_new] at ho
      obtain ⟨i, hi, hc⟩ := fnObjs_mem ho
      rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · simp only [Logic.closureObj, ObjKind.closure.injEq] at hk
        subst hk
        exact ⟨_, rfl, (h.norm _ (List.getElem_mem hi)).2⟩
      · simp [Logic.prototypeObj] at hk

end entry

/-! ## Linked modules -/

/-- The types of a module's import bindings, then its top-level declarations. -/
def moduleDecls (p : Program) (D : List (List (String × VarTy))) (i : Nat) : Option (List (String × VarTy)) := do
  let pm ← p.modules[i]?
  let decls ← D[i]?
  let imps ← pm.module.imports.mapM fun ie => (p.importTy D pm ie).map (ie.localName, ·)
  pure (imps ++ decls)

/-- The bindings a module's closures assign. -/
abbrev bodyCw (pm : ProgramModule) : List String := (Stmt.summaries pm.module.body).innerAssigned

/-- The module `i` of a program is linked to the record `menv`: after the global record, it binds the
module's imports and declarations, typed as declared, its function declarations initialized. -/
def Linked (p : Program) (D : List (List (String × VarTy))) (W : StoreTy) (s : State) (i : Nat)
    (menv : EnvLoc) : Prop :=
  ∃ pm ds e, p.modules[i]? = some pm ∧ moduleDecls p D i = some ds ∧ s.env? menv = some e ∧
    e.outer = some s.globalEnv ∧ e.thisBinding = some moduleThis ∧ e.unmodelled = [] ∧
    W.envs menv = some (blockTy [] ds) ∧ W.shared menv = blockShared (moduleOuter (bodyCw pm)) ds ∧
    (ds.map (·.1)).Nodup ∧ (∀ x, (e.vars.lookup x).isSome = (ds.lookup x).isSome) ∧
    (∀ x vt b, ds.lookup x = some vt → e.vars.lookup x = some b → vt.mutable = true → b.mutable = true) ∧
    InitIn s menv ((functionDecls pm.module.body).map (·.1))

theorem Linked.preserve {p : Program} {D : List (List (String × VarTy))} {W W' : StoreTy} {s s' : State}
    {i : Nat} {menv : EnvLoc} (h : Linked p D W s i menv) (hp : Preserves W s s') (hw : W ≼ W') :
    Linked p D W' s' i menv := by
  obtain ⟨pm, ds, e, hpm, hds, he, ho, ht, hu, hW, hsh, hnd, hn, hm, hi⟩ := h
  obtain ⟨e', he', ho', ht', hu', hv', _⟩ := hp.envs _ _ he
  obtain ⟨hW', hsh'⟩ := hw.2 _ _ hW
  refine ⟨pm, ds, e', hpm, hds, he', by rw [ho', ho, hp.globalEnv], by rw [ht', ht], by rw [hu', hu], hW',
    by rw [hsh', hsh], hnd, fun x => by rw [lookup_isSome_eq hv', hn], fun x vt b hvt hb hmut => ?_, hi.preserve hp⟩
  have := hv' x
  rw [hb] at this
  cases hb₀ : e.vars.lookup x with
  | none => rw [hb₀] at this; cases this
  | some b₀ =>
    rw [hb₀] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this]
    exact hm x vt b₀ hvt hb₀ hmut

theorem Linked.withModules {p : Program} {D : List (List (String × VarTy))} {W : StoreTy} {s : State}
    {i : Nat} {menv : EnvLoc} (ms : Array ModuleRecord) (h : Linked p D W s i menv) :
    Linked p D W { s with modules := ms } i menv := h

theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome = true) → ∃ r, l.mapM f = some r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (by simp))
    obtain ⟨r, hr⟩ := mapM_isSome (l := l) (fun a' ha' => h a' (by simp [ha']))
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr]⟩

theorem mem_getElem_of_mem {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ i, ∃ hi : i < l.length, l[i] = a :=
  List.getElem_of_mem h

/-- The scope facts of a module of a typed program whose import targets are linked. -/
theorem HasModule.moduleScope {p : Program} {D : List (List (String × VarTy))} {i : Nat}
    {decls : List (String × VarTy)} {sig : List (String × Ty)} {pm : ProgramModule} {W : StoreTy} {s : State}
    {r : ModuleRecord} (h : HasModule p D i decls sig) (hpm : p.modules[i]? = some pm) (hD : D[i]? = some decls)
    (hr : r.source = pm.module ∧ r.loaded = pm.resolved)
    (htgt : ∀ ie ∈ pm.module.imports, ∀ n j k y, ie.importName = .name n → pm.resolved.lookup ie.moduleRequest = some j →
      p.resolveExport j n = some (.resolved (.binding k y)) →
      ∃ rk t, s.modules[k]? = some rk ∧ rk.environment = some t ∧ Linked p D W s k t) :
    ∃ imps ims, moduleDecls p D i = some (imps ++ decls) ∧
      pm.module.imports.mapM (importEntry p s.modules r) = some ims ∧
      ModuleScope W s ims (imps ++ decls) (bodyCw pm) pm.module.body := by
  have hfo := h.fragment hpm
  cases h with
  | mk hpm' hm hreq hci hce hcs himps hx hsusp hn hmu hfresh hdw hΓ hfun hbody hsig he hexn =>
  rename_i pm' m imps Γ Φend
  rw [hpm] at hpm'
  cases hpm'
  subst hm
  subst hΓ
  have hndd := fresh_nodup hfresh
  have hmd : moduleDecls p D i = some (imps ++ decls) := by simp [moduleDecls, hpm, hD, himps]
  obtain ⟨hlenI, hgetI⟩ := mapM_some himps
  -- an import's type and entry come from the same resolution
  have hres : ∀ idx (hidx : idx < pm.module.imports.length) (hi' : idx < imps.length),
      ∃ n j k y vt, pm.module.imports[idx].importName = .name n ∧
        pm.resolved.lookup pm.module.imports[idx].moduleRequest = some j ∧
        p.resolveExport j n = some (.resolved (.binding k y)) ∧ (D[k]?).bind (·.lookup y) = some vt ∧
        vt.mutable = false ∧ imps[idx] = (pm.module.imports[idx].localName, vt) := by
    intro idx hidx hi'
    have hty := hgetI idx hidx hi'
    generalize pm.module.imports[idx] = ie at hty ⊢
    obtain ⟨vt, hvt, hvi⟩ := Option.map_eq_some_iff.mp hty
    unfold Program.importTy at hvt
    split at hvt
    · cases hvt
    · rename_i n hn
      split at hvt
      · cases hvt
      · rename_i j hj
        split at hvt
        · rename_i k y hk
          split at hvt
          · rename_i vt' hvt'
            split at hvt
            · cases hvt
            · rename_i hmut
              cases hvt
              exact ⟨n, j, k, y, _, hn, hj, hk, hvt', by simpa using hmut, hvi.symm⟩
          · cases hvt
        · cases hvt
  have hent : ∀ ie ∈ pm.module.imports, (importEntry p s.modules r ie).isSome = true := by
    intro ie hie
    obtain ⟨idx, hidx, rfl⟩ := mem_getElem_of_mem hie
    obtain ⟨n, j, k, y, vt, hn, hj, hk, _, _, _⟩ := hres idx hidx (by rw [hlenI]; exact hidx)
    obtain ⟨rk, t, hrk, ht, _⟩ := htgt _ hie n j k y hn hj hk
    simp [importEntry, hn, hr.2, hj, hk, hrk, ht]
  obtain ⟨ims, hims⟩ := mapM_isSome hent
  obtain ⟨hlenE, hgetE⟩ := mapM_some hims
  refine ⟨imps, ims, hmd, hims, ?_⟩
  have hnames : ims.map (·.1) = imps.map (·.1) := by
    apply List.ext_getElem (by simp [hlenE, hlenI])
    intro idx h₁ h₂
    simp only [List.length_map] at h₁ h₂
    simp only [List.getElem_map]
    have hidx : idx < pm.module.imports.length := by rw [← hlenE]; exact h₁
    obtain ⟨n, j, k, y, vt, hn', hj, hk, _, _, himp⟩ := hres idx hidx h₂
    have he' := hgetE idx hidx h₁
    rw [himp]
    simp only [importEntry, hn', hr.2, hj, hk] at he'
    obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp he'
    rw [← ht]
  have hndi : (imps.map (·.1) ++ decls.map (·.1)).Nodup := by simpa using hndd
  have hdsl : ∀ x, x ∈ decls.map (·.1) → (imps ++ decls).lookup x = decls.lookup x := by
    intro x hx
    rw [List.lookup_append, lookup_none_of_not_mem_keys (fun hm => (List.nodup_append.mp hndi).2.2 x hm x hx rfl),
      Option.none_or]
  have hpairs := map_pair_eq _ _ decls _ hn hmu
  have hperm := scopeNames_perm hfo
  have hmem : ∀ x m', (x, m') ∈ scopeNames pm.module.body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m' := by
    intro x m' h'
    rw [← hpairs] at h'
    obtain ⟨⟨y, vt⟩, hy, he'⟩ := List.mem_map.mp h'
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    exact ⟨vt, nodup_mem_lookup (List.nodup_append.mp hndi).2.1 hy, rfl⟩
  have hdn : (scopeNames pm.module.body).map (·.1) = decls.map (·.1) := by rw [← hpairs]; simp
  have hnd : ((lexicalNames pm.module.body).map (·.1) ++ (functionDecls pm.module.body).map (·.1)).Nodup := by
    have h2 := (hperm.map (·.1)).nodup_iff.mp (hdn ▸ (List.nodup_append.mp hndi).2.1)
    simpa [Function.comp_def] using h2
  have hdeclnames : ∀ x, x ∈ (lexicalNames pm.module.body).map (·.1) ++ (functionDecls pm.module.body).map (·.1) →
      x ∈ decls.map (·.1) := by
    intro x hx
    rw [← hdn]
    have : x ∈ (lexicalNames pm.module.body ++ (functionDecls pm.module.body).map fun p => (p.1, false)).map (·.1) := by
      simpa [Function.comp_def] using hx
    exact (hperm.map (·.1)).mem_iff.mpr this
  refine ⟨hfresh, hdw, fun x t y hx => ?_, fun x m' hxm => ?_, fun x vt hx => ?_, fun q hq => ?_, hnd,
    fun x hx => ?_, fun q hq => functionDecls_fragment hfo hq,
    fun q hq => covers_functionDecls (Γ := moduleOuter (bodyCw pm)) (fun _ h' => h') hq⟩
  · -- an import binding and its target
    obtain ⟨idx, hidx, hie⟩ := mem_getElem_of_mem (lookup_mem hx)
    have hidx' : idx < pm.module.imports.length := by rw [← hlenE]; exact hidx
    obtain ⟨n, j, k, y', vt, hn', hj, hk, hvt, hmut, himp⟩ := hres idx hidx' (by rw [hlenI, ← hlenE]; exact hidx)
    have he' := hgetE idx hidx' hidx
    rw [hie] at he'
    simp only [importEntry, hn', hr.2, hj, hk] at he'
    obtain ⟨t', hbind, hxt⟩ := Option.map_eq_some_iff.mp he'
    obtain ⟨rk, hrk, hrkt⟩ := Option.bind_eq_some_iff.mp hbind
    simp only [Prod.mk.injEq] at hxt
    obtain ⟨hxl, ht', hy'⟩ := hxt
    subst ht' hy'
    obtain ⟨rk', t'', hrk', hrkt'', hlk⟩ := htgt _ (List.getElem_mem hidx') n j k y' hn' hj hk
    rw [hrk] at hrk'
    cases hrk'
    have hrkt₀ : rk.environment = some t' := hrkt
    rw [hrkt₀] at hrkt''
    cases hrkt''
    obtain ⟨pmk, dsk, ek, hpmk, hdsk, hek, heko, _, _, hWk, hshk, hndk, hnk, _, _⟩ := hlk
    obtain ⟨declsk, hDk, hyk⟩ := Option.bind_eq_some_iff.mp hvt
    have hdskm : (y', vt) ∈ dsk := by
      simp only [moduleDecls, hpmk, hDk] at hdsk
      cases hm : List.mapM (fun ie => Option.map (fun x => (ie.localName, x)) (p.importTy D pmk ie)) pmk.module.imports with
      | none => simp [hm] at hdsk
      | some impsk =>
        have hdk' : impsk ++ declsk = dsk := by simpa [hm] using hdsk
        rw [← hdk']
        exact List.mem_append_right _ (lookup_mem hyk)
    have hyl := nodup_mem_lookup hndk hdskm
    refine ⟨vt, nodup_mem_lookup hndd (List.mem_append_left _ (by rw [← hxl, ← himp]; exact List.getElem_mem _)),
      hmut, blockTy [] dsk, ek, hWk, blockTy_mem hyl, fun hsh' => ?_, hek, heko, by rw [hnk, hyl]; rfl⟩
    rw [hshk, blockShared_iff hndk hyl] at hsh'
    rw [hmut] at hsh'
    exact Bool.false_ne_true hsh'.1
  · obtain ⟨vt, hvt, hm'⟩ := hmem x m' (hperm.mem_iff.mpr (List.mem_append_left _ hxm))
    exact ⟨vt, by rw [hdsl x (by rw [← hdn]; exact List.mem_map.mpr ⟨_, hperm.mem_iff.mpr (List.mem_append_left _ hxm), rfl⟩), hvt], hm'⟩
  · have hxm : x ∈ imps.map (·.1) ++ decls.map (·.1) := by
      simpa using (List.mem_map.mpr ⟨(x, vt), lookup_mem hx, rfl⟩ : x ∈ (imps ++ decls).map (·.1))
    rcases List.mem_append.mp hxm with hxi | hxd
    · left
      rw [← hnames] at hxi
      exact lookup_isSome_of_mem hxi
    · right
      rw [← hdn] at hxd
      have h' := (hperm.map (·.1)).mem_iff.mp hxd
      simp only [List.map_append, List.mem_append, List.map_map, Function.comp_def] at h'
      rcases h' with h' | h'
      · exact .inl h'
      · exact .inr h'
  · obtain ⟨vt, hvt, _⟩ := hmem q.1 false
      (hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    have hds := hdsl q.1 (hdeclnames q.1 (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩)))
    exact ⟨vt, by rw [hds, hvt], hfun q.1 q.2 vt (functionDecls_mem hq)
      (show ((moduleOuter (bodyCw pm)).extend (imps ++ decls)).lookup q.1 = some vt by
        rw [Ctx.extend_lookup, hds, hvt]; rfl)⟩
  · apply lookup_none_of_not_mem_keys
    rw [hnames]
    intro hm
    exact (List.nodup_append.mp hndi).2.2 x hm x (hdeclnames x hx) rfl

/-! ## Linking -/

/-- Module records are invisible to typing. -/
theorem typed_withModules {W : StoreTy} {s : State} (ms : Array ModuleRecord) (hs : StoreOK W s)
    (hl : LibraryOK W s) (hfc : FragmentClosures s) (hg : GlobalOuter s) :
    StoreOK W { s with modules := ms } ∧ LibraryOK W { s with modules := ms } ∧
      FragmentClosures { s with modules := ms } ∧ GlobalOuter { s with modules := ms } := by
  have hgr : Grows s { s with modules := ms } := ⟨fun _ => rfl, fun _ _ h => h, Nat.le_refl _, rfl, rfl, rfl⟩
  have hc : Logic.CellsWF { s with modules := ms } :=
    ⟨fun l o h => Logic.ObjWF.mono (s := s) (Nat.le_refl _) (Nat.le_refl _) (hs.cells.objs l o h),
      fun e r h => Logic.EnvWF.mono (s := s) (Nat.le_refl _) (hs.cells.envs e r h)⟩
  exact ⟨hgr.storeOK hs hc, hl.grows hgr, fun l o c h hk => hfc l o c h hk, hg⟩

theorem RecordsOf.get {p : Program} {ms : Array ModuleRecord} (h : RecordsOf p ms) {j : Nat} {r : ModuleRecord}
    {pm : ProgramModule} (hr : ms[j]? = some r) (hp : p.modules[j]? = some pm) :
    r.source = pm.module ∧ r.loaded = pm.resolved := by
  have := congrArg (·[j]?) h
  simp only [Array.getElem?_map, hr, Option.map_some, p.records_getElem?, hp, Option.some.injEq] at this
  simp only [ModuleRecord.static, ModuleRecord.mk.injEq] at this
  exact ⟨this.1, this.2.1⟩

theorem RecordsOf.exists {p : Program} {ms : Array ModuleRecord} (h : RecordsOf p ms) {j : Nat}
    {pm : ProgramModule} (hp : p.modules[j]? = some pm) : ∃ r, ms[j]? = some r := by
  have hj : j < ms.size := by rw [h.size]; exact (List.getElem?_eq_some_iff.mp hp).1
  exact ⟨_, Array.getElem?_eq_getElem hj⟩

theorem idxOf_append_self {l : List Nat} {m : Nat} (h : m ∉ l) : (l ++ [m]).idxOf m = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a ≠ m := fun h' => h (h' ▸ List.mem_cons_self)
    simp only [List.cons_append, List.idxOf_cons, List.length_cons]
    rw [ite_eq_right (by simpa using ha), ih (fun h' => h (List.mem_cons_of_mem _ h'))]

theorem run_modifyModule {s : State} {m : Nat} {r : ModuleRecord} (h : s.modules[m]? = some r)
    (f : ModuleRecord → ModuleRecord) :
    run (modifyModule m f) s = (.ok (), { s with modules := s.modules.set! m (f r) }) := by
  simp [modifyModule, setModule, run_bind, run_getModule h]

theorem getElem?_set!_eq {ms : Array ModuleRecord} {m : Nat} {r r' : ModuleRecord} (h : ms[m]? = some r) :
    (ms.set! m r')[m]? = some r' := by
  have := (Array.getElem?_eq_some_iff.mp h).1
  simp [Array.set!_eq_setIfInBounds, this]

theorem getElem?_set!_ne {ms : Array ModuleRecord} {m j : Nat} {r' : ModuleRecord} (h : j ≠ m) :
    (ms.set! m r')[j]? = ms[j]? := by
  simp [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne (Ne.symm h)]



/-- The fields of a module record that linking leaves as loading creates them. -/
def Unevaluated (r : ModuleRecord) : Prop :=
  r.evaluationError = none ∧ r.asyncEvaluationOrder = .unset ∧ r.topLevelCapability = none ∧
    r.cycleRoot = none ∧ r.pendingAsyncDependencies = 0 ∧ r.asyncParentModules = []

/-- A module record while the program links: unlinked, linking on the stack `L`, or linked to a
typed record, every module it reaches linked. -/
def LinkRec (p : Program) (D : List (List (String × VarTy))) (W : StoreTy) (s : State) (L : List Nat)
    (j : Nat) (r : ModuleRecord) : Prop :=
  Unevaluated r ∧
    ((r.status = .unlinked ∧ r.environment = none ∧ j ∉ L) ∨
     (r.status = .linking ∧ r.environment = none ∧ j ∈ L ∧ r.dfsAncestorIndex = r.dfsIndex) ∨
     (r.status = .linked ∧ j ∉ L ∧ ∃ menv, r.environment = some menv ∧ Linked p D W s j menv ∧
       ∀ k, Reaches p j k → ∃ rk, s.modules[k]? = some rk ∧ rk.status = .linked))

/-- A state while the program links, with the stack `L` of the modules linking. -/
structure LinkInv (p : Program) (D : List (List (String × VarTy))) (W : StoreTy) (s : State) (L : List Nat) :
    Prop where
  store : StoreOK W s
  library : LibraryOK W s
  closures : FragmentClosures s
  global : GlobalOuter s
  records : RecordsOf p s.modules
  recs : ∀ j r, s.modules[j]? = some r → LinkRec p D W s L j r
  nodup : L.Nodup
  promise : s.intrinsics.promisePrototype < s.objs.size

/-- Linking a module whose rank is below that of the modules on the stack links it and the
modules it reaches, keeping the stack. -/
theorem link_module {p : Program} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    (hP : HasProgram p D sigs) (hrr : ReexportsRequested p) {rank : Nat → Nat}
    (hrank : ∀ i pm, p.modules[i]? = some pm → ∀ r j, (r, j) ∈ pm.resolved → rank j < rank i) :
    ∀ fuel m stack index W s, LinkInv p D W s stack → m < p.modules.length → (∀ j ∈ stack, rank m < rank j) →
      Sat (fun (res : List Nat × Nat) s' => res.1 = stack ∧ ∃ W', W ≼ W' ∧ LinkInv p D W' s' stack ∧
        (∃ rm, s'.modules[m]? = some rm ∧ rm.status = .linked) ∧
        ∀ (j : Nat) (rj : ModuleRecord), s.modules[j]? = some rj → rj.status = .linked →
          ∃ rj', s'.modules[j]? = some rj' ∧ rj'.status = .linked)
        (run (innerModuleLinking fuel m stack index) s)
  | 0, _, _, _, _, _, _, _, _ => by simp [innerModuleLinking, Sat, Modelled]
  | fuel + 1, m, stack, index, W, s, hinv, hm, hrk => by
    have hsz := hinv.records.size
    obtain ⟨r, hr⟩ : ∃ r, s.modules[m]? = some r := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    unfold innerModuleLinking
    rw [run_bind, run_getModule hr]
    dsimp only
    obtain ⟨hue, hst⟩ := hinv.recs m r hr
    rcases hst with ⟨hun, henv, hnot⟩ | ⟨hlk, _, hin, _⟩ | ⟨hld, hnot, menv, henv, hlinked, hreach⟩
    · simp only [hun, Bool.false_eq_true, ↓reduceIte]
      rw [run_bind, run_modifyModule hr]
      dsimp only
      let r₁ : ModuleRecord := { r with status := .linking, dfsIndex := index, dfsAncestorIndex := index }
      let s₁ : State := { s with modules := s.modules.set! m r₁ }
      have hr₁ : s₁.modules[m]? = some r₁ := getElem?_set!_eq hr
      have hinv₁ : LinkInv p D W s₁ (stack ++ [m]) := by
        obtain ⟨h1, h2, h3, h4⟩ := typed_withModules (s.modules.set! m r₁) hinv.store hinv.library hinv.closures
          hinv.global
        refine ⟨h1, h2, h3, h4, hinv.records.set hr rfl, fun j rj hj => ?_,
          List.nodup_append.mpr ⟨hinv.nodup, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩,
          hinv.promise⟩
        by_cases hjm : j = m
        · subst hjm
          rw [hr₁] at hj
          cases hj
          exact ⟨hue, .inr (.inl ⟨rfl, henv, by simp, rfl⟩)⟩
        · rw [show s₁.modules[j]? = s.modules[j]? from getElem?_set!_ne hjm] at hj
          obtain ⟨hue', hst'⟩ := hinv.recs j rj hj
          refine ⟨hue', ?_⟩
          rcases hst' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, menv', h3, h4, h5⟩
          · exact .inl ⟨h1, h2, by simp [h3, hjm]⟩
          · exact .inr (.inl ⟨h1, h2, by simp [h3], h4⟩)
          · refine .inr (.inr ⟨h1, by simp [h2, hjm], menv', h3, h4.withModules _, fun k hk => ?_⟩)
            obtain ⟨rk, hrk', hrkl⟩ := h5 k hk
            have hkm : k ≠ m := by rintro rfl; rw [hr] at hrk'; cases hrk'; rw [hun] at hrkl; cases hrkl
            exact ⟨rk, by rw [show s₁.modules[k]? = s.modules[k]? from getElem?_set!_ne hkm]; exact hrk', hrkl⟩
      obtain ⟨pm, hpm⟩ : ∃ pm, p.modules[m]? = some pm := ⟨_, List.getElem?_eq_getElem hm⟩
      obtain ⟨hsrc, hld⟩ := hinv.records.get hr hpm
      obtain ⟨decls, sig, hD, _, hmod⟩ := hP.modules m pm hpm
      have hreq : ∀ q ∈ pm.module.requests, ∃ j, pm.resolved.lookup q = some j ∧ j < p.modules.length := by
        cases hmod with | mk hpm' hm' hreq => rw [hpm] at hpm'; cases hpm'; subst hm'; exact hreq
      let P : Nat → Nat × List Nat → State → Prop := fun i b σ => b.2 = stack ++ [m] ∧ ∃ Wσ, W ≼ Wσ ∧
        LinkInv p D Wσ σ (stack ++ [m]) ∧
        (∀ i' (hi' : i' < r.source.requests.length) j, i' < i → r.loaded.lookup r.source.requests[i'] = some j →
          ∃ rj, σ.modules[j]? = some rj ∧ rj.status = .linked) ∧
        ∀ (j : Nat) (rj : ModuleRecord), s.modules[j]? = some rj → rj.status = .linked →
          ∃ rj', σ.modules[j]? = some rj' ∧ rj'.status = .linked
      refine sat_bind (sat_forIn P r.source.requests _ 0 (fun i hi b σ hP => ?_) (index + 1, stack ++ [m]) s₁
        ⟨rfl, W, WorldExtends.refl W, hinv₁, fun _ _ _ h => absurd h (Nat.not_lt_zero _),
          fun j rj hj hl => ?_⟩) (fun b σ hP => ?_)
      · -- a request
        obtain ⟨hb2, Wσ, hWσ, hinvσ, hdone, hmono⟩ := hP
        have hq : r.source.requests[i] ∈ pm.module.requests := hsrc ▸ List.getElem_mem hi
        obtain ⟨j, hj, hjn⟩ := hreq _ hq
        have hj' : r.loaded.lookup r.source.requests[i] = some j := by rw [hld]; exact hj
        have hrkj : rank j < rank m := hrank m pm hpm _ j (lookup_mem_beq hj)
        rw [run_bind, show run (importedModule r r.source.requests[i]) σ = (.ok j, σ) by
          simp [importedModule, ModuleRecord.importedModule?, hj']]
        dsimp only
        rw [hb2]
        refine sat_bind (link_module hP hrr hrank fuel j (stack ++ [m]) b.1 Wσ σ hinvσ hjn (fun x hx => ?_))
          (fun x σ' hx => ?_)
        · rcases List.mem_append.mp hx with hx | hx
          · exact Nat.lt_trans hrkj (hrk x hx)
          · simp at hx; subst hx; exact hrkj
        · obtain ⟨hx1, W', hW', hinv', ⟨rj, hrj, hrjl⟩, hmono'⟩ := hx
          rw [run_bind, run_getModule hrj]
          simp only [hrjl]
          refine ⟨_, rfl, ?_, W', hWσ.trans hW', hinv', fun i' hi' j' hlt hj'' => ?_, fun j₀ rj₀ h₀ hl₀ => ?_⟩
          · exact hx1
          · rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hlt) with hlt | rfl
            · obtain ⟨rj', hrj', hl'⟩ := hdone i' hi' j' (by simpa using hlt) hj''
              exact hmono' _ _ hrj' hl'
            · rw [hj'] at hj''
              cases hj''
              exact ⟨rj, hrj, hrjl⟩
          · obtain ⟨rj', hrj', hl'⟩ := hmono j₀ rj₀ h₀ hl₀
            exact hmono' _ _ hrj' hl'
      · -- linked modules stay linked
        by_cases hjm : j = m
        · subst hjm; rw [hr] at hj; cases hj; rw [hun] at hl; cases hl
        · exact ⟨rj, by rw [show s₁.modules[j]? = s.modules[j]? from getElem?_set!_ne hjm]; exact hj, hl⟩
      · -- the module's environment
        obtain ⟨hb2, Wσ, hWσ, hinvσ, hdone, hmono⟩ := hP
        obtain ⟨rm, hrm⟩ := hinvσ.records.exists hpm
        obtain ⟨hsrcm, hldm⟩ := hinvσ.records.get hrm hpm
        obtain ⟨huem, hstm⟩ := hinvσ.recs m rm hrm
        have hmL : m ∈ stack ++ [m] := by simp
        obtain ⟨hlkm, henvm, hdfs⟩ : rm.status = .linking ∧ rm.environment = none ∧ rm.dfsAncestorIndex = rm.dfsIndex := by
          rcases hstm with ⟨_, _, hn⟩ | ⟨h1, h2, _, h4⟩ | ⟨_, hn, _⟩
          · exact absurd hmL hn
          · exact ⟨h1, h2, h4⟩
          · exact absurd hmL hn
        -- the modules the requests reach are linked
        have hlinked : ∀ q ∈ pm.module.requests, ∀ j k, pm.resolved.lookup q = some j → Reaches p j k →
            ∃ rk, σ.modules[k]? = some rk ∧ rk.status = .linked := by
          intro q hq j k hj hk
          obtain ⟨i', hi', rfl⟩ := mem_getElem_of_mem (hsrc ▸ hq : q ∈ r.source.requests)
          obtain ⟨rj, hrj, hrjl⟩ := hdone i' hi' j (by simpa using hi') (by rw [hld]; exact hj)
          obtain ⟨_, hstj⟩ := hinvσ.recs j rj hrj
          rcases hstj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, _, hreach⟩
          · rw [hrjl] at h1; cases h1
          · rw [hrjl] at h1; cases h1
          · exact hreach k hk
        have hci : ∀ ie ∈ pm.module.imports, ie.moduleRequest ∈ pm.module.requests := by
          cases hmod with | mk hpm' hm' _ hci => rw [hpm] at hpm'; cases hpm'; subst hm'; exact hci
        have htgt : ∀ ie ∈ pm.module.imports, ∀ n j k y, ie.importName = .name n →
            pm.resolved.lookup ie.moduleRequest = some j → p.resolveExport j n = some (.resolved (.binding k y)) →
            ∃ rk t, σ.modules[k]? = some rk ∧ rk.environment = some t ∧ Linked p D Wσ σ k t := by
          intro ie hie n j k y hn hj hk
          have hreach : Reaches p j k := by
            unfold Program.resolveExport at hk
            obtain ⟨⟨res, set'⟩, hres, hres'⟩ := Option.map_eq_some_iff.mp hk
            simp only at hres'
            subst hres'
            exact resolveExportFrom_reaches hrr _ _ _ _ _ _ _ hres
          obtain ⟨rk, hrk, hrkl⟩ := hlinked _ (hci ie hie) j k hj hreach
          obtain ⟨_, hstk⟩ := hinvσ.recs k rk hrk
          rcases hstk with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, t, ht, hlk, _⟩
          · rw [hrkl] at h1; cases h1
          · rw [hrkl] at h1; cases h1
          · exact ⟨rk, t, hrk, ht, hlk⟩
        obtain ⟨imps, ims, hmd, hims, hscope⟩ := hmod.moduleScope hpm hD ⟨hsrcm, hldm⟩ htgt
        have hind : pm.module.indirectExports.all
            (fun e => p.resolveExport m e.exportName matches some (.resolved _)) = true := by
          cases hmod with | mk hpm' hm' _ _ _ _ _ hx => rw [hpm] at hpm'; cases hpm'; subst hm'; exact hx
        have hfo := hmod.fragment hpm
        have hie := run_initializeEnvironment (p := p) (s := σ) (m := m) (r := rm) (ims := ims) hinvσ.records hrm henvm
          (by rw [hsrcm]; exact hind) (by rw [hsrcm]; exact hims) (by rw [hsrcm]; exact varNames_nil hfo)
          (by rw [hsrcm]; exact fun x hx => hscope.importVars_none hx) (by rw [hsrcm]; exact hscope.nd)
          (by rw [hsrcm]; exact fun q hq => (hscope.norm q hq).1)
        have hstep : Step Wσ σ (modTy Wσ σ (imps ++ decls) (bodyCw pm) rm.source.body)
            (scopeState σ (importRec σ.globalEnv ims) rm.source.body) σ.globalEnv {} [] := by
          rw [hsrcm]; exact module_entry hscope hinvσ.store hinvσ.library hinvσ.global
        let rm₂ : ModuleRecord := { rm with environment := some σ.envs.size }
        let σ₂ : State := { scopeState σ (importRec σ.globalEnv ims) rm.source.body with
          modules := σ.modules.set! m rm₂ }
        have hrm₂ : σ₂.modules[m]? = some rm₂ := getElem?_set!_eq hrm
        let rm₃ : ModuleRecord := { rm₂ with status := .linked }
        let σ₃ : State := { σ₂ with modules := σ₂.modules.set! m rm₃ }
        have hnotm : m ∉ stack := by
          intro h'; exact (List.nodup_append.mp hinvσ.nodup).2.2 m h' m (by simp) rfl
        rw [run_bind, hie]
        dsimp only
        rw [run_bind, run_getModule hrm₂]
        dsimp only
        rw [ite_eq_left hdfs, hb2, idxOf_append_self hnotm, List.drop_left, List.take_left, run_bind, List.forIn_cons,
          run_bind, run_bind, run_modifyModule hrm₂]
        simp only [List.forIn_nil, run_pure]
        let X := scopeState σ (importRec σ.globalEnv ims) rm.source.body
        let W₂ := modTy Wσ σ (imps ++ decls) (bodyCw pm) rm.source.body
        obtain ⟨g, hg, hgo⟩ := hinvσ.global
        have hXg : GlobalOuter X :=
          ⟨g, by rw [show X.globalEnv = σ.globalEnv from rfl, scopeState_env?_old (Logic.lt_of_env? hg)]; exact hg, hgo⟩
        obtain ⟨h1, h2, h3, h4⟩ := typed_withModules ((σ.modules.set! m rm₂).set! m rm₃) hstep.ok
          (hinvσ.library.step hstep) (hstep.closures hinvσ.closures) hXg
        have hσ₃m : σ₃.modules[m]? = some rm₃ := getElem?_set!_eq hrm₂
        have hσ₃j : ∀ j, j ≠ m → σ₃.modules[j]? = σ.modules[j]? := fun j hj => by
          show ((σ.modules.set! m rm₂).set! m rm₃)[j]? = _
          rw [getElem?_set!_ne hj, getElem?_set!_ne hj]
        have hkeep : ∀ (k : Nat) (rk : ModuleRecord), σ.modules[k]? = some rk → rk.status = .linked →
            ∃ rk', σ₃.modules[k]? = some rk' ∧ rk'.status = .linked := by
          intro k rk hk hkl
          by_cases hkm : k = m
          · subst hkm; rw [hrm] at hk; cases hk; rw [hlkm] at hkl; cases hkl
          · exact ⟨rk, by rw [hσ₃j k hkm]; exact hk, hkl⟩
        have hW₂n : W₂.envs σ.envs.size = some (blockTy [] (imps ++ decls)) ∧
            W₂.shared σ.envs.size = blockShared (moduleOuter (bodyCw pm)) (imps ++ decls) := by
          simp only [W₂, modTy, (withFns_envs _ _ _).1, (withFns_envs _ _ _).2, StoreTy.withEnv]; simp
        have hlinkm : Linked p D W₂ σ₃ m σ.envs.size := by
          refine ⟨pm, imps ++ decls, scopeRec (importRec σ.globalEnv ims) σ.objs.size rm.source.body, hpm, hmd,
            scopeState_env?_new, rfl, rfl, rfl, hW₂n.1, hW₂n.2, fresh_nodup hscope.fresh, fun x => ?_,
            fun x vt b' hx hb' hm' => ?_, ⟨_, scopeState_env?_new, fun x hx => ?_⟩⟩
          · rw [hsrcm]; exact (hscope.rec_lookup σ.objs.size x).1
          · rw [hsrcm] at hb'; exact (hscope.rec_lookup σ.objs.size x).2 vt b' hx hb' hm'
          · rw [hsrcm]
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
            obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hq
            have h0 : (importRec σ.globalEnv ims).vars.lookup (functionDecls pm.module.body)[i'].1 = none :=
              hscope.importVars_none (List.mem_append_right _ (List.mem_map.mpr ⟨_, hq, rfl⟩))
            exact ⟨_, scopeRec_fn hscope.nd i' hi' h0, rfl⟩
        have hprom : σ₃.intrinsics.promisePrototype < σ₃.objs.size := by
          show (scopeState σ (importRec σ.globalEnv ims) rm.source.body).intrinsics.promisePrototype <
            (scopeState σ (importRec σ.globalEnv ims) rm.source.body).objs.size
          rw [hstep.preserves.intrinsics]
          exact Nat.lt_of_lt_of_le hinvσ.promise hstep.preserves.objs_size
        have hrec₃ : RecordsOf p σ₃.modules :=
          (hinvσ.records.set (r' := rm₂) hrm rfl).set (r' := rm₃)
            (show (σ.modules.set! m rm₂)[m]? = some rm₂ from hrm₂) rfl
        refine ⟨rfl, W₂, hWσ.trans hstep.ext, ⟨h1, h2, h3, h4, hrec₃,
          fun j rj hj => ?_, (List.nodup_append.mp hinvσ.nodup).1, hprom⟩, ⟨rm₃, hσ₃m, rfl⟩,
          fun j rj hj hl => ?_⟩
        · by_cases hjm : j = m
          · subst hjm
            rw [hσ₃m] at hj
            cases hj
            refine ⟨huem, .inr (.inr ⟨rfl, hnotm, σ.envs.size, rfl, hlinkm, fun k hk => ?_⟩)⟩
            cases hk with
            | refl => exact ⟨rm₃, hσ₃m, rfl⟩
            | step hpm' hq hj' hk' =>
              rw [hpm] at hpm'
              cases hpm'
              obtain ⟨rk, hrk, hrkl⟩ := hlinked _ hq _ _ hj' hk'
              exact hkeep _ _ hrk hrkl
          · rw [hσ₃j j hjm] at hj
            obtain ⟨hue', hst'⟩ := hinvσ.recs j rj hj
            refine ⟨hue', ?_⟩
            rcases hst' with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3', h4'⟩ | ⟨h1', h2', menv', h3', h4', h5'⟩
            · exact .inl ⟨h1', h2', by simpa [hjm] using h3'⟩
            · refine .inr (.inl ⟨h1', h2', ?_, h4'⟩)
              rcases List.mem_append.mp h3' with h | h
              · exact h
              · simp at h; exact absurd h hjm
            · refine .inr (.inr ⟨h1', by simpa [hjm] using h2', menv', h3',
                (h4'.preserve hstep.preserves hstep.ext).withModules _, fun k hk => ?_⟩)
              obtain ⟨rk, hrk, hrkl⟩ := h5' k hk
              exact hkeep _ _ hrk hrkl
        · obtain ⟨rj', hrj', hl'⟩ := hmono j rj hj hl
          exact hkeep _ _ hrj' hl'
    · exact absurd (hrk m hin) (Nat.lt_irrefl _)
    · simp only [hld]
      exact ⟨rfl, W, WorldExtends.refl W, hinv, ⟨r, hr, hld⟩, fun j rj h h' => ⟨rj, h, h'⟩⟩

/-! ## Evaluating a module's body -/

/-- The outcome of a computation: a normal result satisfies `Q`, a thrown value leaves a state
satisfying `E`, and other aborts are modelled. -/
def SatT {α : Type} (Q : α → State → Prop) (E : State → Prop) : Except Abort α × State → Prop
  | (.ok a, s) => Q a s
  | (.error (.throw _), s) => E s
  | (.error e, _) => Modelled e

theorem satT_bind {α β : Type} {c : M α} {d : α → M β} {s : State} {Q₁ : α → State → Prop}
    {Q : β → State → Prop} {E : State → Prop} (h : SatT Q₁ E (run c s))
    (hd : ∀ a s', Q₁ a s' → SatT Q E (run (d a) s')) : SatT Q E (run (c >>= d) s) := by
  rw [run_bind]
  rcases hr : run c s with ⟨r, s'⟩
  rw [hr] at h
  rcases r with e | a
  · cases e <;> exact h
  · exact hd a s' h

theorem satT_of_sat {α : Type} {Q : α → State → Prop} {E : State → Prop} {r : Except Abort α × State}
    (h : Sat Q r) (hthrow : ∀ v s, r = (.error (.throw v), s) → E s) : SatT Q E r := by
  rcases r with ⟨e | a, s⟩
  · cases e with
    | throw v => exact hthrow v s rfl
    | _ => exact h
  · exact h

/-- The body of a linked module of a typed program runs typed from the facts that hold in its
record: normally, initializing its declarations, or throwing. -/
theorem run_body {p : Program} {D : List (List (String × VarTy))} {i : Nat} {decls : List (String × VarTy)}
    {sig : List (String × Ty)} {pm : ProgramModule} {W : StoreTy} {s : State} {menv : EnvLoc} (k : Nat)
    (hmod : HasModule p D i decls sig) (hpm : p.modules[i]? = some pm) (hD : D[i]? = some decls)
    (hlk : Linked p D W s i menv) (hs : StoreOK W s) (hl : LibraryOK W s) (hfc : FragmentClosures s)
    (hg : GlobalOuter s) :
    SatT (fun c s' => c = .normal ∧ ∃ W', Step W s W' s' menv (Stmt.summaries pm.module.body)
        (lexNames pm.module.body) ∧ InitIn s' menv (lexNames pm.module.body))
      (fun s' => ∃ W', Step W s W' s' menv (Stmt.summaries pm.module.body) (lexNames pm.module.body))
      (run (evalStmts k menv pm.module.body) s) := by
  have hfo := hmod.fragment hpm
  obtain ⟨pm', ds, e, hpm', hds, he, heo, het, heu, hW, hsh, hnd, hnames, hmut, _⟩ := hlk
  rw [hpm] at hpm'
  cases hpm'
  cases hmod with
  | mk hpm'' hm hreq hci hce hcs himps hx hsusp hn hmu hfresh hdw hΓ hfun hbody hsig hex hexn =>
  rename_i pm'' m imps Γ Φend
  rw [hpm] at hpm''
  cases hpm''
  subst hm
  subst hΓ
  have hds' : ds = imps ++ decls := by
    simp [moduleDecls, hpm, hD, himps] at hds; exact hds.symm
  subst hds'
  obtain ⟨g, hge, hgo⟩ := hg
  have hflow := module_flow (cw := bodyCw pm) (Ψ := (Flow.declare {} ((lexicalNames pm.module.body).map (·.1))).capture
      (Stmt.summaries (pm.module.body.filter (· matches .funDecl ..))).inner)
    (fun h1 h2 h3 h4 => hs.binding h1 h2 h3 h4) hl.globalTy hl.globalShared hl.globalInit ⟨g, hge, hgo⟩
    he heo het heu hW hsh hnames hmut hfresh rfl rfl
  have ht : Typed W s menv ((moduleOuter (bodyCw pm)).extend (imps ++ decls)) []
      ((Flow.declare {} ((lexicalNames pm.module.body).map (·.1))).capture
        (Stmt.summaries (pm.module.body.filter (· matches .funDecl ..))).inner) :=
    ⟨rfl, hs, hl, hflow, (fun _ h => by cases h), hfc, (moduleOuter_WF _).extend hdw (fresh_arguments hfresh)⟩
  have hd : DeclaredIn s menv (lexNames pm.module.body) := by
    refine ⟨e, he, fun x hx => ?_⟩
    have h1 : x ∈ (scopeNames pm.module.body).map (·.1) := by
      refine ((scopeNames_perm hfo).map (·.1)).mem_iff.mpr ?_
      simp only [List.map_append, List.mem_append]
      exact .inl hx
    rw [← hn] at h1
    rw [hnames]
    exact lookup_isSome_of_mem (by simp only [List.map_append, List.mem_append]; exact .inr h1)
  have ho := safe_stmts (k := k) (fun j _ => (fragment_safe j).1) (fun j _ => (fragment_safe j).2.1) (n := k)
    (Nat.le_succ k) hfo hbody (fun _ h => h) hd ht
  rcases hr : run (evalStmts k menv pm.module.body) s with ⟨res, s₁⟩
  rw [hr] at ho
  rcases res with e' | c
  · cases e' with
    | throw v => obtain ⟨W', hst, _⟩ := ho; exact ⟨W', hst⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported _ => exact absurd ho id
  · obtain ⟨W', hst, hR, hI⟩ := ho
    cases c with
    | normal => exact ⟨rfl, W', hst, hI rfl⟩
    | brk l => obtain ⟨_, hm, _⟩ := hR; cases hm
    | cont l => obtain ⟨_, hm, _⟩ := hR; cases hm
    | ret v => exact absurd hR.2 (by simp [Ctx.extend, moduleCtx, ValueHasType])

/-! ## The promise of the evaluation -/

theorem StoreOK.objs_none_of_le {W : StoreTy} {s : State} (hs : StoreOK W s) {l : Loc}
    (hl : s.objs.size ≤ l) : W.objs l = none := by
  cases h : W.objs l with
  | none => rfl
  | some d => obtain ⟨o, ho, _⟩ := hs.objs l d h; exact absurd (Logic.lt_of_obj? ho) (by lomega)

/-- The objects of the promise capability of a module's evaluation at `n`, pending. -/
structure CapabilityAt (s : State) (n : Nat) : Prop where
  promise : s.obj? n = some (Logic.promiseObj s.intrinsics .pending)
  record : s.obj? (n + 1) = some (Logic.alreadyResolvedObj false)
  resolve : s.obj? (n + 2) = some (Logic.resolvingObj s.intrinsics (.promiseResolve n (n + 1)))
  reject : s.obj? (n + 3) = some (Logic.resolvingObj s.intrinsics (.promiseReject n (n + 1)))

/-- Settling the promise of the evaluation, which the store typing does not type, keeps the state
typed. -/
theorem settle_typed {W : StoreTy} {s : State} {n : Nat} {st : PromiseState} (hs : StoreOK W s)
    (hl : LibraryOK W s) (hfc : FragmentClosures s) (hc : CapabilityAt s n)
    (hw : W.objs n = none) (hw₁ : W.objs (n + 1) = none) (hlib : n ∉ libraryObjects s)
    (hlib₁ : n + 1 ∉ libraryObjects s) (hne : s.intrinsics.objectPrototype ≠ n)
    (hne₁ : s.intrinsics.objectPrototype ≠ n + 1) (hpp : s.intrinsics.promisePrototype < n) :
    let s₁ : State := { s with objs := s.objs.set! (n + 1) (Logic.alreadyResolvedObj true) }
    let τ : State := { s₁ with objs := s₁.objs.set! n (Logic.promiseObj s.intrinsics st) }
    StoreOK W τ ∧ LibraryOK W τ ∧ FragmentClosures τ := by
  intro s₁ τ
  have hkr : KindGrows (Logic.alreadyResolvedObj false).kind (Logic.alreadyResolvedObj true).kind :=
    .inr (.inr (.inr ⟨by simp [Logic.alreadyResolvedObj], by simp [Logic.alreadyResolvedObj],
      by simp [Logic.alreadyResolvedObj], by simp [Logic.alreadyResolvedObj]⟩))
  have hkp : KindGrows (Logic.promiseObj s.intrinsics .pending).kind (Logic.promiseObj s.intrinsics st).kind :=
    .inr (.inr (.inr ⟨by simp [Logic.promiseObj], by simp [Logic.promiseObj], by simp [Logic.promiseObj],
      by simp [Logic.promiseObj]⟩))
  have hwfr : Logic.ObjWF s (n + 1) (Logic.alreadyResolvedObj true) :=
    ⟨fun _ h => by simp [Logic.alreadyResolvedObj] at h, fun _ h => by simp [Logic.alreadyResolvedObj] at h, trivial⟩
  have hs₁ : StoreOK W s₁ :=
    setObj_storeOK hc.record hkr hs hl.toRealmOK hne₁ (fun d h => by rw [hw₁] at h; cases h) hwfr
  have hl₁ : LibraryOK W s₁ := hl.setObj_other hc.record (fun b h => by simp [Logic.alreadyResolvedObj] at h)
    (by simp [Logic.alreadyResolvedObj]) hlib₁
  have hfc₁ : FragmentClosures s₁ := (setObj_closuresFrom hc.record hkr).fragment hfc
  have hp₁ : s₁.obj? n = some (Logic.promiseObj s.intrinsics .pending) := by
    rw [setObj_obj?_ne (show n ≠ n + 1 by omega)]; exact hc.promise
  have hwfp : Logic.ObjWF s₁ n (Logic.promiseObj s.intrinsics st) :=
    ⟨fun q h => by simp [Logic.promiseObj] at h; subst h; exact hpp, fun _ h => by simp [Logic.promiseObj] at h,
      trivial⟩
  exact ⟨setObj_storeOK hp₁ hkp hs₁ hl₁.toRealmOK hne (fun d h => by rw [hw] at h; cases h) hwfp,
    hl₁.setObj_other hp₁ (fun b h => by simp [Logic.promiseObj] at h) (by simp [Logic.promiseObj]) hlib,
    (setObj_closuresFrom hp₁ hkp).fragment hfc₁⟩

/-- After the body: the module's record updated and the promise of the evaluation settled, the
state stays typed and keeps its bindings. -/
theorem finish_typed {W : StoreTy} {s₁ : State} {n : Nat} (ms : Array ModuleRecord) (st : PromiseState)
    (hs : StoreOK W s₁) (hl : LibraryOK W s₁) (hfc : FragmentClosures s₁) (hcap : CapabilityAt s₁ n)
    (hw : W.objs n = none) (hw₁ : W.objs (n + 1) = none) (hlib : ∀ l ∈ libraryObjects s₁, l < n)
    (hpp : s₁.intrinsics.promisePrototype < n) :
    let σE : State := { s₁ with modules := ms }
    let objsτ := (σE.objs.set! (n + 1) (Logic.alreadyResolvedObj true)).set! n (Logic.promiseObj s₁.intrinsics st)
    let τ : State := { σE with objs := objsτ }
    StoreOK W τ ∧ LibraryOK W τ ∧ FragmentClosures τ ∧
      ∀ env x l b, BindingAt s₁ env x l b → BindingAt τ env x l b := by
  intro σE objsτ τ
  have hg : Grows s₁ σE := ⟨fun _ => rfl, fun _ _ h => h, Nat.le_refl _, rfl, rfl, rfl⟩
  have hc : Logic.CellsWF σE :=
    ⟨fun l o h => Logic.ObjWF.mono (s := s₁) (Nat.le_refl _) (Nat.le_refl _) (hs.cells.objs l o h),
      fun e r h => Logic.EnvWF.mono (s := s₁) (Nat.le_refl _) (hs.cells.envs e r h)⟩
  have hcE : CapabilityAt σE n := ⟨hcap.promise, hcap.record, hcap.resolve, hcap.reject⟩
  have hnl : n ∉ libraryObjects σE := fun h => Nat.lt_irrefl _ (hlib n h)
  have hnl₁ : n + 1 ∉ libraryObjects σE := fun h => by have := hlib (n + 1) h; lomega
  have hop : s₁.intrinsics.objectPrototype < n := hlib _ (by simp [libraryObjects])
  obtain ⟨h₁, h₂, h₃⟩ := settle_typed (st := st) (hg.storeOK hs hc) (hl.grows hg) (fun l o c h hk => hfc l o c h hk)
    hcE hw hw₁ hnl hnl₁ (Nat.ne_of_lt hop) (show s₁.intrinsics.objectPrototype ≠ n + 1 by lomega) hpp
  refine ⟨h₁, h₂, h₃, fun env x l b hb => ?_⟩
  exact setObj_binding.mpr (setObj_binding.mpr (hg.binding hb))

/-! ## Evaluating -/

/-- A module record is linked, evaluating or evaluated. -/
def Started (st : ModuleStatus) : Prop := st = .linked ∨ st = .evaluating ∨ st = .evaluated

/-- A module record while the program evaluates: unlinked, or linked to a typed record, every
module it reaches started, and linked, evaluating on the stack `L`, or evaluated with its
declarations initialized. -/
def EvalRec (p : Program) (D : List (List (String × VarTy))) (W : StoreTy) (s : State) (L : List Nat)
    (j : Nat) (r : ModuleRecord) : Prop :=
  r.evaluationError = none ∧ r.asyncEvaluationOrder = .unset ∧
    ((r.status = .unlinked ∧ j ∉ L) ∨
     (∃ menv pm, r.environment = some menv ∧ p.modules[j]? = some pm ∧ Linked p D W s j menv ∧
       (∀ k, Reaches p j k → ∃ rk, s.modules[k]? = some rk ∧ Started rk.status) ∧
       ((r.status = .linked ∧ j ∉ L) ∨
        (r.status = .evaluating ∧ j ∈ L ∧ r.dfsAncestorIndex = r.dfsIndex ∧ r.pendingAsyncDependencies = 0) ∨
        (r.status = .evaluated ∧ j ∉ L ∧ r.cycleRoot = some j ∧ InitIn s menv (lexNames pm.module.body)))))

/-- The objects of the promise capability at `n` of the program's evaluation, which the store typing
does not type, below the state's new objects. -/
structure CapOK (n : Nat) (W : StoreTy) (s : State) : Prop where
  capability : CapabilityAt s n
  untyped : ∀ i : Nat, i < 4 → W.objs (n + i) = none
  library : ∀ l ∈ libraryObjects s, l < n
  promise : s.intrinsics.promisePrototype < n
  size : n + 4 ≤ s.objs.size

/-- The modules evaluated without throwing have their declarations initialized in typed records. -/
def EvalDone (p : Program) (D : List (List (String × VarTy))) (W : StoreTy) (s : State) : Prop :=
  ∀ j r, s.modules[j]? = some r → r.status = .evaluated → r.evaluationError = none →
    ∃ menv pm, r.environment = some menv ∧ p.modules[j]? = some pm ∧ Linked p D W s j menv ∧
      InitIn s menv (lexNames pm.module.body)

/-- A typed state while the program evaluates, with the capability of its evaluation. -/
structure EvalState (p : Program) (D : List (List (String × VarTy))) (n : Nat) (W : StoreTy) (s : State) :
    Prop where
  store : StoreOK W s
  library : LibraryOK W s
  closures : FragmentClosures s
  global : GlobalOuter s
  records : RecordsOf p s.modules
  cap : CapOK n W s

/-- A state while the program evaluates, with the stack `L` of the modules evaluating. -/
structure EvalInv (p : Program) (D : List (List (String × VarTy))) (n : Nat) (W : StoreTy) (s : State)
    (L : List Nat) : Prop extends EvalState p D n W s where
  recs : ∀ j r, s.modules[j]? = some r → EvalRec p D W s L j r
  nodup : L.Nodup
  onStack : ∀ j ∈ L, ∃ rj, s.modules[j]? = some rj ∧ rj.status = .evaluating

theorem EvalRec.done {p : Program} {D : List (List (String × VarTy))} {W : StoreTy} {s : State}
    {L : List Nat} {j : Nat} {r : ModuleRecord} (h : EvalRec p D W s L j r) (hst : r.status = .evaluated) :
    ∃ menv pm, r.environment = some menv ∧ p.modules[j]? = some pm ∧ Linked p D W s j menv ∧
      InitIn s menv (lexNames pm.module.body) := by
  obtain ⟨_, _, ⟨hun, _⟩ | ⟨menv, pm, he, hpm, hlk, _, hst'⟩⟩ := h
  · rw [hst] at hun; cases hun
  · rcases hst' with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, hi⟩
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; cases h1
    · exact ⟨menv, pm, he, hpm, hlk, hi⟩

/-- A step keeps the capability's objects. -/
theorem CapOK.step {n : Nat} {W W' : StoreTy} {s s' : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} (h : CapOK n W s) (hst : Step W s W' s' env sm inits) : CapOK n W' s' := by
  have hi : s'.intrinsics = s.intrinsics := hst.preserves.intrinsics
  have hnew : ∀ i : Nat, i < 4 → W'.objs (n + i) = none := by
    intro i hi'
    cases hw : W'.objs (n + i) with
    | none => rfl
    | some d =>
      have := (hst.newObjs _ d hw (h.untyped i hi')).1
      have := h.size
      omega
  have keep : ∀ i : Nat, i < 4 → ∀ o, s.obj? (n + i) = some o → s'.obj? (n + i) = some o := fun i hi' o ho =>
    keep_obj hst.preserves ho (fun d hd => by rw [h.untyped i hi'] at hd; cases hd)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hnew, fun l hl => ?_, by rw [hi]; exact h.promise,
    Nat.le_trans h.size hst.preserves.objs_size⟩
  · rw [hi]; exact keep 0 (by omega) _ h.capability.promise
  · exact keep 1 (by omega) _ h.capability.record
  · rw [hi]; exact keep 2 (by omega) _ h.capability.resolve
  · rw [hi]; exact keep 3 (by omega) _ h.capability.reject
  · have : libraryObjects s' = libraryObjects s := by simp [libraryObjects, hi]
    rw [this] at hl
    exact h.library l hl

theorem CapOK.withModules {n : Nat} {W : StoreTy} {s : State} (ms : Array ModuleRecord) (h : CapOK n W s) :
    CapOK n W { s with modules := ms } := by
  obtain ⟨⟨a, b, c, d⟩, e, f, g, i⟩ := h
  exact ⟨⟨a, b, c, d⟩, e, f, g, i⟩

/-- A loop whose body keeps an invariant indexed by the number of elements done, or throws. -/
theorem satT_forIn {α β : Type} (P : Nat → β → State → Prop) (E : State → Prop) :
    ∀ (l : List α) (f : α → β → M (ForInStep β)) (j : Nat),
      (∀ i (hi : i < l.length) b σ, P (j + i) b σ →
        SatT (fun r σ' => ∃ b', r = .yield b' ∧ P (j + i + 1) b' σ') E (run (f l[i] b) σ)) →
      ∀ b σ, P j b σ → SatT (fun b' σ' => P (j + l.length) b' σ') E (run (forIn l b f) σ)
  | [], f, j, _, b, σ, h => by simpa [SatT] using h
  | a :: l, f, j, hf, b, σ, h => by
    rw [List.forIn_cons]
    refine satT_bind (hf 0 (by simp) b σ (by simpa using h)) (fun r σ' hr => ?_)
    obtain ⟨b', rfl, hb'⟩ := hr
    have := satT_forIn P E l f (j + 1) (fun i hi b σ hP => by
      have h1 := hf (i + 1) (by simp; omega) b σ (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hP)
      simp only [List.getElem_cons_succ] at h1
      rwa [show j + (i + 1) + 1 = j + 1 + i + 1 by omega] at h1) b' σ' (by simpa using hb')
    rwa [show j + 1 + l.length = j + (a :: l).length by simp; omega] at this

theorem SatT.mono {α : Type} {Q Q' : α → State → Prop} {E E' : State → Prop} {r : Except Abort α × State}
    (h : SatT Q E r) (hq : ∀ a s, Q a s → Q' a s) (he : ∀ s, E s → E' s) : SatT Q' E' r := by
  rcases r with ⟨e | a, s⟩
  · cases e <;> first | exact he _ h | exact h
  · exact hq a s h

theorem GlobalOuter.preserve {W : StoreTy} {s s' : State} (h : GlobalOuter s) (hp : Preserves W s s') :
    GlobalOuter s' := by
  obtain ⟨g, hg, hgo⟩ := h
  obtain ⟨g', hg', hgo', _⟩ := hp.envs _ _ hg
  exact ⟨g', by rw [hp.globalEnv]; exact hg', by rw [hgo']; exact hgo⟩

/-- A typed step that keeps the module records keeps the records' facts. -/
theorem EvalRec.preserve {p : Program} {D : List (List (String × VarTy))} {W W' : StoreTy} {s s' : State}
    {L : List Nat} {j : Nat} {r : ModuleRecord} (h : EvalRec p D W s L j r) (hp : Preserves W s s')
    (hw : W ≼ W') : EvalRec p D W' s' L j r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨menv, pm, he, hpm, hlk, hreach, hst⟩
  · exact .inl h3
  · refine .inr ⟨menv, pm, he, hpm, hlk.preserve hp hw, fun k hk => ?_, ?_⟩
    · rw [hp.modules]; exact hreach k hk
    · rcases hst with hst | hst | ⟨a, b, c, d⟩
      · exact .inl hst
      · exact .inr (.inl hst)
      · exact .inr (.inr ⟨a, b, c, d.preserve hp⟩)

theorem EvalDone.preserve {p : Program} {D : List (List (String × VarTy))} {W W' : StoreTy} {s s' : State}
    (h : EvalDone p D W s) (hp : Preserves W s s') (hw : W ≼ W') : EvalDone p D W' s' := by
  intro j r hj hst herr
  rw [hp.modules] at hj
  obtain ⟨menv, pm, he, hpm, hlk, hi⟩ := h j r hj hst herr
  exact ⟨menv, pm, he, hpm, hlk.preserve hp hw, hi.preserve hp⟩

theorem EvalInv.done {p : Program} {D : List (List (String × VarTy))} {n : Nat} {W : StoreTy} {s : State}
    {L : List Nat} (h : EvalInv p D n W s L) : EvalDone p D W s :=
  fun j r hj hst _ => (h.recs j r hj).done hst

/-- Evaluating a started module whose rank is below that of the modules on the stack evaluates it
and the modules it reaches, keeping the stack; when it throws, the state stays typed with the
stack's modules and itself evaluating. -/
theorem eval_module {p : Program} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    (hP : HasProgram p D sigs) {n : Nat} {rank : Nat → Nat}
    (hrank : ∀ i pm, p.modules[i]? = some pm → ∀ r j, (r, j) ∈ pm.resolved → rank j < rank i) :
    ∀ fuel m stack index W s, EvalInv p D n W s stack → m < p.modules.length → (∀ j ∈ stack, rank m < rank j) →
      (∃ rm, s.modules[m]? = some rm ∧ Started rm.status) →
      SatT (fun (res : List Nat × Nat) s' => res.1 = stack ∧ ∃ W', W ≼ W' ∧ EvalInv p D n W' s' stack ∧
          (∃ rm, s'.modules[m]? = some rm ∧ rm.status = .evaluated ∧ rm.cycleRoot = some m) ∧
          ∀ (j : Nat) (rj : ModuleRecord), s.modules[j]? = some rj → Started rj.status →
            ∃ rj', s'.modules[j]? = some rj' ∧ Started rj'.status)
        (fun s' => ∃ W', W ≼ W' ∧ EvalState p D n W' s' ∧ EvalDone p D W' s' ∧
          ∀ j ∈ stack ++ [m], ∃ rj, s'.modules[j]? = some rj ∧ rj.status = .evaluating)
        (run (innerModuleEvaluation fuel m stack index) s)
  | 0, _, _, _, _, _, _, _, _, _ => by simp [innerModuleEvaluation, SatT, Modelled]
  | fuel + 1, m, stack, index, W, s, hinv, hm, hrk, hstarted => by
    obtain ⟨r, hr, hrs⟩ := hstarted
    unfold innerModuleEvaluation
    rw [run_bind, run_getModule hr]
    dsimp only
    obtain ⟨herr, hasync, hst⟩ := hinv.recs m r hr
    rcases hst with ⟨hun, _⟩ | ⟨menv, pm, henv, hpm, hlk, hreach, hst⟩
    · rcases hrs with h | h | h <;> rw [hun] at h <;> cases h
    rcases hst with ⟨hld, hnot⟩ | ⟨hev, hin, _⟩ | ⟨hdone, hnot, hroot, _⟩
    · simp only [hld, Bool.false_eq_true, ↓reduceIte]
      rw [run_bind, run_modifyModule hr]
      dsimp only
      let r₁ : ModuleRecord :=
        { r with status := .evaluating, dfsIndex := index, dfsAncestorIndex := index, pendingAsyncDependencies := 0 }
      let s₁ : State := { s with modules := s.modules.set! m r₁ }
      have hr₁ : s₁.modules[m]? = some r₁ := getElem?_set!_eq hr
      have hs₁j : ∀ j, j ≠ m → s₁.modules[j]? = s.modules[j]? := fun j hj => getElem?_set!_ne hj
      have hstart₁ : ∀ (k : Nat) (rk : ModuleRecord), s.modules[k]? = some rk → Started rk.status →
          ∃ rk', s₁.modules[k]? = some rk' ∧ Started rk'.status := by
        intro k rk hk hks
        by_cases hkm : k = m
        · subst hkm; exact ⟨r₁, hr₁, .inr (.inl rfl)⟩
        · exact ⟨rk, by rw [hs₁j k hkm]; exact hk, hks⟩
      have hinv₁ : EvalInv p D n W s₁ (stack ++ [m]) := by
        obtain ⟨h1, h2, h3, h4⟩ := typed_withModules (s.modules.set! m r₁) hinv.store hinv.library hinv.closures
          hinv.global
        refine ⟨⟨h1, h2, h3, h4, hinv.records.set hr rfl, hinv.cap.withModules _⟩, fun j rj hj => ?_,
          List.nodup_append.mpr ⟨hinv.nodup, by simp, fun a ha b hb => by simp at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩,
          fun j hj => ?_⟩
        · by_cases hjm : j = m
          · subst hjm
            rw [hr₁] at hj
            cases hj
            refine ⟨herr, hasync, .inr ⟨menv, pm, henv, hpm, hlk.withModules _, fun k hk => ?_,
              .inr (.inl ⟨rfl, by simp, rfl, rfl⟩)⟩⟩
            obtain ⟨rk, hrk, hrks⟩ := hreach k hk
            exact hstart₁ k rk hrk hrks
          · rw [hs₁j j hjm] at hj
            obtain ⟨e1, e2, e3⟩ := hinv.recs j rj hj
            refine ⟨e1, e2, ?_⟩
            rcases e3 with ⟨h1', h2'⟩ | ⟨menv', pm', he', hpm', hlk', hreach', hst'⟩
            · exact .inl ⟨h1', by simp [h2', hjm]⟩
            · refine .inr ⟨menv', pm', he', hpm', hlk'.withModules _, fun k hk => ?_, ?_⟩
              · obtain ⟨rk, hrk, hrks⟩ := hreach' k hk
                exact hstart₁ k rk hrk hrks
              · rcases hst' with ⟨a, b⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
                · exact .inl ⟨a, by simp [b, hjm]⟩
                · exact .inr (.inl ⟨a, List.mem_append_left _ b, c, d⟩)
                · exact .inr (.inr ⟨a, by simp [b, hjm], c, d⟩)
        · rcases List.mem_append.mp hj with hj | hj
          · obtain ⟨rj, hrj, hrjs⟩ := hinv.onStack j hj
            have hjm : j ≠ m := fun h => hnot (h ▸ hj)
            exact ⟨rj, by rw [hs₁j j hjm]; exact hrj, hrjs⟩
          · simp at hj; subst hj; exact ⟨r₁, hr₁, rfl⟩
      obtain ⟨hsrc, hld'⟩ := hinv.records.get hr hpm
      obtain ⟨decls, sig, hD, _, hmod⟩ := hP.modules m pm hpm
      have hreq : ∀ q ∈ pm.module.requests, ∃ j, pm.resolved.lookup q = some j ∧ j < p.modules.length := by
        cases hmod with | mk hpm' hm' hreq => rw [hpm] at hpm'; cases hpm'; subst hm'; exact hreq
      let P : Nat → Nat × List Nat → State → Prop := fun _ b σ => b.2 = stack ++ [m] ∧ ∃ Wσ, W ≼ Wσ ∧
        EvalInv p D n Wσ σ (stack ++ [m]) ∧
        ∀ (j : Nat) (rj : ModuleRecord), s.modules[j]? = some rj → Started rj.status →
          ∃ rj', σ.modules[j]? = some rj' ∧ Started rj'.status
      refine satT_bind (satT_forIn P _ r.source.requests _ 0 (fun i hi b σ hP => ?_) (index + 1, stack ++ [m]) s₁
        ⟨rfl, W, WorldExtends.refl W, hinv₁, hstart₁⟩) (fun b σ hP => ?_)
      · obtain ⟨hb2, Wσ, hWσ, hinvσ, hmono⟩ := hP
        have hq : r.source.requests[i] ∈ pm.module.requests := hsrc ▸ List.getElem_mem hi
        obtain ⟨j, hj, hjn⟩ := hreq _ hq
        have hj' : r.loaded.lookup r.source.requests[i] = some j := by rw [hld']; exact hj
        have hrkj : rank j < rank m := hrank m pm hpm _ j (lookup_mem_beq hj)
        rw [run_bind, show run (importedModule r r.source.requests[i]) σ = (.ok j, σ) by
          simp [importedModule, ModuleRecord.importedModule?, hj']]
        dsimp only
        rw [hb2]
        obtain ⟨rmσ, hrmσ⟩ := hinvσ.records.exists hpm
        obtain ⟨_, _, hstm⟩ := hinvσ.recs m rmσ hrmσ
        have hjs : ∃ rj, σ.modules[j]? = some rj ∧ Started rj.status := by
          rcases hstm with ⟨_, hn⟩ | ⟨_, _, _, _, _, hreach', _⟩
          · exact absurd (by simp : m ∈ stack ++ [m]) hn
          · exact hreach' j (.step hpm hq hj (.refl j))
        refine satT_bind ((eval_module hP hrank fuel j (stack ++ [m]) b.1 Wσ σ hinvσ hjn (fun x hx => ?_) hjs).mono
          (fun a s' h => h) (fun s' ⟨W', hW', hes, hed, hev⟩ =>
            ⟨W', hWσ.trans hW', hes, hed, fun x hx => hev x (List.mem_append_left _ hx)⟩)) (fun x σ' hx => ?_)
        · rcases List.mem_append.mp hx with hx | hx
          · exact Nat.lt_trans hrkj (hrk x hx)
          · simp at hx; subst hx; exact hrkj
        · obtain ⟨hx1, W', hW', hinv', ⟨rj, hrj, hrjev, hrjroot⟩, hmono'⟩ := hx
          obtain ⟨herrj, hasyncj, _⟩ := hinv'.recs j rj hrj
          rw [run_bind, run_getModule hrj]
          simp only [hrjev, hrjroot, Bool.false_eq_true, ↓reduceIte]
          rw [run_bind, run_getModule hrj]
          simp only [herrj]
          rw [run_bind, run_getModule hrj]
          simp only [hasyncj, Bool.false_eq_true, ↓reduceIte, run_pure]
          refine ⟨_, rfl, hx1, W', hWσ.trans hW', hinv', fun j₀ rj₀ h₀ hs₀ => ?_⟩
          obtain ⟨rj', hrj', hs'⟩ := hmono j₀ rj₀ h₀ hs₀
          exact hmono' _ _ hrj' hs'
      · obtain ⟨hb2, Wσ, hWσ, hinvσ, hmono⟩ := hP
        obtain ⟨rm, hrm⟩ := hinvσ.records.exists hpm
        obtain ⟨hsrcm, _⟩ := hinvσ.records.get hrm hpm
        obtain ⟨herrm, hasyncm, hstm⟩ := hinvσ.recs m rm hrm
        obtain ⟨menvσ, hlkσ, henvσ, hevm, hdfs, hpend⟩ : ∃ menvσ, Linked p D Wσ σ m menvσ ∧
            rm.environment = some menvσ ∧ rm.status = .evaluating ∧ rm.dfsAncestorIndex = rm.dfsIndex ∧
            rm.pendingAsyncDependencies = 0 := by
          rcases hstm with ⟨_, hn⟩ | ⟨menvσ, _, he, _, hlk', _, hst'⟩
          · exact absurd (by simp : m ∈ stack ++ [m]) hn
          · rcases hst' with ⟨_, hn⟩ | ⟨a, _, c, d⟩ | ⟨_, hn, _⟩
            · exact absurd (by simp : m ∈ stack ++ [m]) hn
            · exact ⟨menvσ, hlk', he, a, c, d⟩
            · exact absurd (by simp : m ∈ stack ++ [m]) hn
        have hsusp : Stmt.listSuspends pm.module.body = false := by
          cases hmod with | mk hpm' hm' _ _ _ _ _ _ hsusp => rw [hpm] at hpm'; cases hpm'; subst hm'; exact hsusp
        have hnotm : m ∉ stack := hnot
        rw [run_bind, run_getModule hrm]
        simp only [hpend, hsrcm, hsusp, Nat.lt_irrefl, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        rcases fuel with _ | f
        · simp [executeModule, SatT, Modelled]
        refine satT_bind (Q₁ := fun _ s₂ => ∃ W₂, Step Wσ σ W₂ s₂ menvσ (Stmt.summaries pm.module.body)
            (lexNames pm.module.body) ∧ InitIn s₂ menvσ (lexNames pm.module.body)) ?_ (fun _ s₂ hs₂ => ?_)
        · unfold executeModule
          rw [run_bind, run_getModule hrm]
          simp only [henvσ, hsrcm]
          refine satT_bind ((run_body f hmod hpm hD hlkσ hinvσ.store hinvσ.library hinvσ.closures
            hinvσ.global).mono (fun c s₂ h => h) (fun s₂ ⟨W₂, hst⟩ =>
              ⟨W₂, hWσ.trans hst.ext, ⟨hst.ok, hinvσ.library.step hst, hst.closures hinvσ.closures,
                hinvσ.global.preserve hst.preserves, by rw [hst.preserves.modules]; exact hinvσ.records,
                hinvσ.cap.step hst⟩, hinvσ.done.preserve hst.preserves hst.ext,
                fun j hj => by rw [hst.preserves.modules]; exact hinvσ.onStack j hj⟩)) (fun c s₂ hc => ?_)
          obtain ⟨rfl, W₂, hst, hI⟩ := hc
          exact ⟨W₂, hst, hI⟩
        · obtain ⟨W₂, hst, hI⟩ := hs₂
          have hmod₂ : s₂.modules = σ.modules := hst.preserves.modules
          have hrm₂ : s₂.modules[m]? = some rm := by rw [hmod₂]; exact hrm
          rw [run_bind, run_getModule hrm₂]
          dsimp only
          let rm₃ : ModuleRecord := { rm with status := .evaluated, cycleRoot := some m, asyncEvaluationOrder := .unset }
          let s₃ : State := { s₂ with modules := s₂.modules.set! m rm₃ }
          rw [ite_eq_left hdfs, hb2, idxOf_append_self hnotm, List.drop_left, List.take_left, run_bind, List.forIn_cons,
            run_bind, run_bind, run_modifyModule hrm₂]
          simp only [hasyncm, List.forIn_nil, run_pure, ↓reduceIte]
          have hs₃m : s₃.modules[m]? = some rm₃ := getElem?_set!_eq hrm₂
          have hs₃j : ∀ j, j ≠ m → s₃.modules[j]? = σ.modules[j]? := fun j hj => by
            show (s₂.modules.set! m rm₃)[j]? = _
            rw [getElem?_set!_ne hj, hmod₂]
          have hstart : ∀ (k : Nat) (rk : ModuleRecord), σ.modules[k]? = some rk → Started rk.status →
              ∃ rk', s₃.modules[k]? = some rk' ∧ Started rk'.status := by
            intro k rk hk hks
            by_cases hkm : k = m
            · subst hkm; exact ⟨rm₃, hs₃m, .inr (.inr rfl)⟩
            · exact ⟨rk, by rw [hs₃j k hkm]; exact hk, hks⟩
          obtain ⟨h1, h2, h3, h4⟩ := typed_withModules (s₂.modules.set! m rm₃) hst.ok (hinvσ.library.step hst)
            (hst.closures hinvσ.closures) (hinvσ.global.preserve hst.preserves)
          have hrec₃ : RecordsOf p s₃.modules := by
            show RecordsOf p (s₂.modules.set! m rm₃)
            rw [hmod₂]; exact hinvσ.records.set hrm rfl
          refine ⟨rfl, W₂, hWσ.trans hst.ext, ⟨⟨h1, h2, h3, h4, hrec₃, (hinvσ.cap.step hst).withModules _⟩,
            fun j rj hj => ?_, (List.nodup_append.mp hinvσ.nodup).1, fun j hj => ?_⟩, ⟨rm₃, hs₃m, rfl, rfl⟩,
            fun j rj hj hjs => ?_⟩
          · by_cases hjm : j = m
            · subst hjm
              rw [hs₃m] at hj
              obtain rfl := (Option.some.inj hj).symm
              obtain ⟨_, _, hstm'⟩ := hinvσ.recs j rm hrm
              have hreachσ : ∀ k, Reaches p j k → ∃ rk, σ.modules[k]? = some rk ∧ Started rk.status := by
                rcases hstm' with ⟨_, hn⟩ | ⟨_, _, _, _, _, hr', _⟩
                · exact absurd (by simp : j ∈ stack ++ [j]) hn
                · exact hr'
              refine ⟨herrm, rfl, .inr ⟨menvσ, pm, henvσ, hpm, (hlkσ.preserve hst.preserves hst.ext).withModules _,
                fun k hk => ?_, .inr (.inr ⟨rfl, hnotm, rfl, hI⟩)⟩⟩
              obtain ⟨rk, hrk, hrks⟩ := hreachσ k hk
              exact hstart k rk hrk hrks
            · rw [hs₃j j hjm] at hj
              obtain ⟨e1, e2, e3⟩ := hinvσ.recs j rj hj
              refine ⟨e1, e2, ?_⟩
              rcases e3 with ⟨a, b⟩ | ⟨menv', pm', he', hpm', hlk', hreach', hst'⟩
              · exact .inl ⟨a, fun h => b (List.mem_append_left _ h)⟩
              · refine .inr ⟨menv', pm', he', hpm', (hlk'.preserve hst.preserves hst.ext).withModules _,
                  fun k hk => ?_, ?_⟩
                · obtain ⟨rk, hrk, hrks⟩ := hreach' k hk
                  exact hstart k rk hrk hrks
                · rcases hst' with ⟨a, b⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
                  · exact .inl ⟨a, fun h => b (List.mem_append_left _ h)⟩
                  · refine .inr (.inl ⟨a, ?_, c, d⟩)
                    rcases List.mem_append.mp b with b | b
                    · exact b
                    · simp at b; exact absurd b hjm
                  · have d' : InitIn s₂ menv' (lexNames pm'.module.body) := d.preserve hst.preserves
                    exact .inr (.inr ⟨a, fun h => b (List.mem_append_left _ h), c, d'⟩)
          · obtain ⟨rj, hrj, hrjs⟩ := hinvσ.onStack j (List.mem_append_left _ hj)
            have hjm : j ≠ m := fun h => hnotm (h ▸ hj)
            exact ⟨rj, by rw [hs₃j j hjm]; exact hrj, hrjs⟩
          · obtain ⟨rj', hrj', hs'⟩ := hmono j rj hj hjs
            exact hstart _ _ hrj' hs'
    · exact absurd (hrk m hin) (Nat.lt_irrefl _)
    · simp only [hdone, herr]
      exact ⟨rfl, W, WorldExtends.refl W, hinv, ⟨r, hr, hdone, hroot⟩, fun j rj h h' => ⟨rj, h, h'⟩⟩

/-! ## Programs -/

theorem initial_globalOuter : GlobalOuter initialState := by
  have h : ((initialState.env? initialState.globalEnv).map fun g => g.outer.isNone) = some true := by
    decide +kernel
  obtain ⟨g, hg, hgo⟩ := Option.map_eq_some_iff.mp h
  exact ⟨g, hg, Option.isNone_iff_eq_none.mp hgo⟩

/-- A loop over the module records' indices whose body reads a record and may modify it keeps the
records' number. -/
theorem sat_modules_loop {f : Nat → PUnit → M (ForInStep PUnit)} {n : Nat}
    (hf : ∀ i σ, i < n → σ.modules.size = n →
      Sat (fun r σ' => r = .yield ⟨⟩ ∧ σ'.modules.size = n) (run (f i ⟨⟩) σ)) (σ : State)
    (hσ : σ.modules.size = n) :
    Sat (fun _ σ' => σ'.modules.size = n) (run (forIn (List.range n) ⟨⟩ f) σ) := by
  have := sat_forIn (fun _ _ σ => σ.modules.size = n) (List.range n) f 0 (fun i hi b σ hσ => ?_) ⟨⟩ σ hσ
  · exact this
  · cases b
    have hi' : i < n := by simpa using hi
    refine (hf _ σ (by simpa using hi') hσ) |> fun h => ?_
    simp only [List.getElem_range] at h ⊢
    rcases hr : run (f i ⟨⟩) σ with ⟨e | r, σ'⟩
    · rw [hr] at h; exact h
    · rw [hr] at h; obtain ⟨rfl, h'⟩ := h; exact ⟨⟨⟩, rfl, h'⟩

/-- Link of the entry module of a typed program links it, or throws. -/
theorem link_program {p : Program} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    (hP : HasProgram p D sigs) (hrr : ReexportsRequested p) {rank : Nat → Nat}
    (hrank : ∀ i pm, p.modules[i]? = some pm → ∀ r j, (r, j) ∈ pm.resolved → rank j < rank i) (fuel : Nat)
    {W : StoreTy} {s : State} (hinv : LinkInv p D W s []) (h0 : 0 < p.modules.length) :
    Sat (fun _ s' => ∃ W', W ≼ W' ∧ LinkInv p D W' s' [] ∧ ∃ r₀, s'.modules[0]? = some r₀ ∧ r₀.status = .linked)
      (run (link fuel 0) s) := by
  have hl := link_module hP hrr hrank fuel 0 [] 0 W s hinv h0 (fun _ h => by cases h)
  unfold link Builtins.Promise.catchThrow
  rw [run_bind, Logic.run_tryCatch, Logic.run_map]
  rcases hr : run (innerModuleLinking fuel 0 [] 0) s with ⟨e | a, s'⟩ <;> rw [hr] at hl
  · cases e with
    | throw v =>
      simp only [run_pure]
      rw [run_bind, Logic.run_get]
      dsimp only
      refine sat_bind (sat_modules_loop (n := s'.modules.size) (fun i σ hi hσ => ?_) s' rfl) (fun _ σ _ => trivial)
      rw [run_bind, run_getModule (Array.getElem?_eq_getElem (by omega))]
      dsimp only
      split
      · simp only [↓reduceIte]
        rw [run_bind, run_modifyModule (Array.getElem?_eq_getElem (by omega))]
        exact ⟨rfl, by simp [hσ]⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, run_pure]
        exact ⟨rfl, hσ⟩
    | _ => simp [Sat, Modelled] at hl ⊢
  · obtain ⟨_, W', hW', hinv', hm0, _⟩ := hl
    exact ⟨W', hW', hinv', hm0⟩

/-- The promise capability of a program's evaluation keeps the state typed, its objects untyped. -/
theorem capability_typed {W : StoreTy} {σ : State} (hs : StoreOK W σ) (hl : LibraryOK W σ)
    (hfc : FragmentClosures σ) (hpp : σ.intrinsics.promisePrototype < σ.objs.size) :
    StoreOK W (Logic.capabilityState σ) ∧ LibraryOK W (Logic.capabilityState σ) ∧
      FragmentClosures (Logic.capabilityState σ) ∧ CapOK σ.objs.size W (Logic.capabilityState σ) := by
  let X := σ
  have hfp : X.intrinsics.functionPrototype < X.objs.size := hl.functionPrototype_lt
  let t₁ : State := { X with objs := X.objs.push (Logic.promiseObj X.intrinsics .pending) }
  let t₂ : State := { t₁ with objs := t₁.objs.push (Logic.alreadyResolvedObj false) }
  let t₃ : State := { t₂ with objs := t₂.objs.push (Logic.resolvingObj X.intrinsics
    (.promiseResolve X.objs.size (X.objs.size + 1))) }
  let t₄ : State := { t₃ with objs := t₃.objs.push (Logic.resolvingObj X.intrinsics
    (.promiseReject X.objs.size (X.objs.size + 1))) }
  have hgρ : Grows X t₄ :=
    ((Grows.push X _).trans (Grows.push t₁ _)).trans ((Grows.push t₂ _).trans (Grows.push t₃ _))
  have hresolving : ∀ (t : State) (c : BuiltinClosure) (l : Loc), X.objs.size < l →
      Logic.ObjWF t l (Logic.resolvingObj X.intrinsics c) := by
    intro t c l hl'
    refine ⟨fun q hq => ?_, fun kp hkp => ?_, trivial⟩
    · simp only [Logic.resolvingObj, Option.some.injEq] at hq; subst hq; exact Nat.lt_trans hfp hl'
    · simp only [Logic.resolvingObj, List.mem_cons, List.mem_nil_iff, or_false] at hkp
      rcases hkp with rfl | rfl <;> trivial
  have hc₁ : Logic.CellsWF t₁ := hs.cells.pushObj ⟨fun q hq => by
    simp only [Logic.promiseObj, Option.some.injEq] at hq; subst hq; exact hpp,
    fun _ h => by simp [Logic.promiseObj] at h, trivial⟩
  have hc₂ : Logic.CellsWF t₂ := hc₁.pushObj ⟨fun q hq => by simp [Logic.alreadyResolvedObj] at hq,
    fun _ h => by simp [Logic.alreadyResolvedObj] at h, trivial⟩
  have hc₃ : Logic.CellsWF t₃ := hc₂.pushObj (hresolving _ _ _ (by simp only [t₂, t₁, Array.size_push]; omega))
  have hc₄ : Logic.CellsWF t₄ := hc₃.pushObj (hresolving _ _ _ (by simp only [t₃, t₂, t₁, Array.size_push]; omega))
  have hclρ : ClosuresFrom X t₄ := by
    have h₁ := ClosuresFrom.push X (Logic.promiseObj X.intrinsics .pending) (fun c h => by simp [Logic.promiseObj] at h)
    have h₂ := ClosuresFrom.push t₁ (Logic.alreadyResolvedObj false) (fun c h => by simp [Logic.alreadyResolvedObj] at h)
    have h₃ := ClosuresFrom.push t₂ (Logic.resolvingObj X.intrinsics (.promiseResolve X.objs.size (X.objs.size + 1)))
      (fun c h => by simp [Logic.resolvingObj] at h)
    have h₄ := ClosuresFrom.push t₃ (Logic.resolvingObj X.intrinsics (.promiseReject X.objs.size (X.objs.size + 1)))
      (fun c h => by simp [Logic.resolvingObj] at h)
    intro l o c h hc
    obtain ⟨o₃, h₃', hc₃⟩ := h₄ l o c h hc
    obtain ⟨o₂, h₂', hc₂⟩ := h₃ l o₃ c h₃' hc₃
    obtain ⟨o₁, h₁', hc₁⟩ := h₂ l o₂ c h₂' hc₂
    exact h₁ l o₁ c h₁' hc₁
  have hcap : CapabilityAt t₄ X.objs.size := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [t₄, t₃, t₂, t₁, State.obj?, Array.getElem?_push, Array.size_push]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left trivial]
    · rw [ite_eq_right (by omega), ite_eq_left trivial]
    · rw [ite_eq_left trivial]
  have hlib₀ : ∀ l ∈ libraryObjects σ, l < σ.objs.size := by
    intro l hl'
    simp only [libraryObjects, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨o, ho, _⟩ := hl.objectProto; exact Logic.lt_of_obj? ho
    · obtain ⟨o, ho, _⟩ := hl.arrayProto; exact Logic.lt_of_obj? ho
    · obtain ⟨o, ho, _⟩ := hl.stringProto; exact Logic.lt_of_obj? ho
    · obtain ⟨o, ho, _⟩ := hl.arrayIterProto; exact Logic.lt_of_obj? ho
    · obtain ⟨o, ho, _⟩ := hl.iterProto; exact Logic.lt_of_obj? ho
    · obtain ⟨o, ho, _⟩ := hl.stringIterProto; exact Logic.lt_of_obj? ho
  exact ⟨hgρ.storeOK hs hc₄, hl.grows hgρ, hclρ.fragment hfc,
    ⟨hcap, fun i _ => hs.objs_none_of_le (by omega), fun l hl' => hlib₀ l hl', hpp,
      by simp [Logic.capabilityState]⟩⟩

/-- The local exports of a module evaluated without throwing hold values of their types. -/
theorem exports_typed {p : Program} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    (hP : HasProgram p D sigs) {W : StoreTy} {s : State} (hs : StoreOK W s) {i : Nat} {pm : ProgramModule}
    {sig : List (String × Ty)} {menv : EnvLoc} (hpm : p.modules[i]? = some pm) (hsig : sigs[i]? = some sig)
    (hlk : Linked p D W s i menv) (hI : InitIn s menv (lexNames pm.module.body)) :
    ∀ e l t, (e, l) ∈ pm.module.exports → (e, t) ∈ sig →
      ∃ b v, BindingAt s menv l menv b ∧ b.value = some v ∧ ValueHasType W v t := by
  intro e l t hel het
  obtain ⟨decls, sig', hD, hsig', hmod⟩ := hP.modules i pm hpm
  rw [hsig] at hsig'
  cases hsig'
  have hfo := hmod.fragment hpm
  obtain ⟨pm', ds, er, hpm', hds, her, _, _, _, hW, _, hnd, hnames, _, hfn⟩ := hlk
  rw [hpm] at hpm'
  cases hpm'
  cases hmod with
  | mk hpm'' hm hreq hci hce hcs himps hx hsusp hn hmu hfresh hdw hΓ hfun hbody hsig hex hexn =>
  rename_i pm'' m imps Γ Φend
  rw [hpm] at hpm''
  cases hpm''
  subst hm
  have hds' : ds = imps ++ decls := by
    simp [moduleDecls, hpm, hD, himps] at hds; exact hds.symm
  subst hds'
  subst hsig
  obtain ⟨⟨e', l'⟩, hel', heq⟩ := List.mem_map.mp het
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hll : l' = l := nodup_keys_eq hexn hel' hel
  subst hll
  obtain ⟨vt, hvt⟩ : ∃ vt, decls.lookup l' = some vt := Option.isSome_iff_exists.mp (List.all_eq_true.mp hex _ hel')
  rw [hvt]
  have hmemd : (l', vt) ∈ imps ++ decls := List.mem_append_right _ (lookup_mem hvt)
  have hdl := nodup_mem_lookup hnd hmemd
  -- the export's binding is initialized
  have hlm : l' ∈ (lexicalNames pm.module.body).map (·.1) ∨ l' ∈ (functionDecls pm.module.body).map (·.1) := by
    have h1 : l' ∈ (scopeNames pm.module.body).map (·.1) := by
      rw [← hn]; exact List.mem_map.mpr ⟨_, lookup_mem hvt, rfl⟩
    have h2 := ((scopeNames_perm hfo).map (·.1)).mem_iff.mp h1
    simp only [List.map_append, List.mem_append, List.map_map, Function.comp_def] at h2
    exact h2
  obtain ⟨e₁, he₁, hx₁⟩ : InitIn s menv [l'] := by
    rcases hlm with h | h
    · obtain ⟨e₁, he₁, hx⟩ := hI; exact ⟨e₁, he₁, fun y hy => by simp at hy; subst hy; exact hx _ h⟩
    · obtain ⟨e₁, he₁, hx⟩ := hfn; exact ⟨e₁, he₁, fun y hy => by simp at hy; subst hy; exact hx _ h⟩
  obtain ⟨b, hb, hbv⟩ := hx₁ l' (by simp)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hbv
  refine ⟨b, v, ⟨.here he₁ (by simp [hb]), e₁, he₁, hb⟩, hv, ?_⟩
  have := hs.binding ⟨.here he₁ (by simp [hb]), e₁, he₁, hb⟩ hW (blockTy_mem hdl) (bindingValue_of_value hv)
  simpa using this

/-- The outcome of a program's evaluation in a typed state: its entry module evaluated unless it
threw, and the modules evaluated without throwing binding their exports to values of their types. -/
def ProgramState (p : Program) (sigs : List (List (String × Ty))) (s' : State) : Prop :=
  ∃ W, StoreOK W s' ∧ LibraryOK W s' ∧ FragmentClosures s' ∧
    ((s'.modules[0]?).bind (·.evaluationError) = none → (s'.modules[0]?).map (·.status) = some .evaluated) ∧
    ∀ (i : Nat) (pm : ProgramModule) (sig : List (String × Ty)) (r : ModuleRecord), p.modules[i]? = some pm →
      sigs[i]? = some sig → s'.modules[i]? = some r → r.status = .evaluated → r.evaluationError = none →
      ∃ menv, r.environment = some menv ∧ ∀ e l t, (e, l) ∈ pm.module.exports → (e, t) ∈ sig →
        ∃ b v, BindingAt s' menv l menv b ∧ b.value = some v ∧ ValueHasType W v t

/-- Settling the capability of the evaluation after it, from a state where the modules evaluated
without throwing are done, leaves a typed state with their exports. -/
theorem settle_program {p : Program} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    (hP : HasProgram p D sigs) {n : Nat} {W : StoreTy} {σ : State} (ms : Array ModuleRecord) (st : PromiseState)
    (hes : EvalState p D n W σ)
    (hdone : ∀ (j : Nat) (r : ModuleRecord), ms[j]? = some r → r.status = .evaluated → r.evaluationError = none →
      σ.modules[j]? = some r)
    (hd : EvalDone p D W σ)
    (h0 : (ms[0]?).bind (·.evaluationError) = none → (ms[0]?).map (·.status) = some .evaluated) :
    ProgramState p sigs { ({ σ with modules := ms } : State) with
      objs := (σ.objs.set! (n + 1) (Logic.alreadyResolvedObj true)).set! n (Logic.promiseObj σ.intrinsics st) } := by
  obtain ⟨h1, h2, h3, hbind⟩ := finish_typed (n := n) ms st hes.store hes.library hes.closures hes.cap.capability
    (hes.cap.untyped 0 (by omega)) (hes.cap.untyped 1 (by omega)) hes.cap.library hes.cap.promise
  refine ⟨W, h1, h2, h3, h0, fun i pm sig r hpm hsig hr hst herr => ?_⟩
  obtain ⟨menv, pm', he, hpm', hlk, hI⟩ := hd i r (hdone i r hr hst herr) hst herr
  rw [hpm] at hpm'
  cases hpm'
  refine ⟨menv, he, fun e l t hel het => ?_⟩
  obtain ⟨b, v, hb, hv, hvt⟩ := exports_typed hP hes.store hpm hsig hlk hI e l t hel het
  exact ⟨b, v, hbind _ _ _ _ hb, hv, hvt⟩

/-- Evaluate of the linked entry module of a typed program leaves a typed state with its modules'
exports. -/
theorem evaluate_program {p : Program} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    (hP : HasProgram p D sigs) {rank : Nat → Nat}
    (hrank : ∀ i pm, p.modules[i]? = some pm → ∀ r j, (r, j) ∈ pm.resolved → rank j < rank i) (fuel : Nat)
    {W : StoreTy} {σ : State} (hinv : LinkInv p D W σ []) {r₀ : ModuleRecord} (hr₀ : σ.modules[0]? = some r₀)
    (hl₀ : r₀.status = .linked) (h0 : 0 < p.modules.length) :
    Sat (fun _ s' => ProgramState p sigs s') (run (evaluate fuel 0) σ) := by
  obtain ⟨⟨herr, hasync, hcap0, _⟩, hst⟩ := hinv.recs 0 r₀ hr₀
  unfold evaluate
  rw [run_bind, run_getModule hr₀]
  simp only [hl₀, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind, run_pure]
  dsimp only
  rw [run_bind, run_getModule hr₀]
  simp only [hcap0]
  rw [run_bind, Logic.run_newIntrinsicPromiseCapability]
  dsimp only
  let n := σ.objs.size
  let r₀' : ModuleRecord := { r₀ with topLevelCapability := some (Logic.capabilityAt σ.objs.size) }
  let ρ : State := { Logic.capabilityState σ with modules := (Logic.capabilityState σ).modules.set! 0 r₀' }
  rw [run_bind, run_modifyModule (show (Logic.capabilityState σ).modules[0]? = some r₀ from hr₀)]
  dsimp only
  obtain ⟨hc1, hc2, hc3, hcap⟩ := capability_typed hinv.store hinv.library hinv.closures hinv.promise
  have hgrow : Grows σ (Logic.capabilityState σ) := by
    have h1 := Grows.push σ (Logic.promiseObj σ.intrinsics .pending)
    have h2 := Grows.push { σ with objs := σ.objs.push (Logic.promiseObj σ.intrinsics .pending) }
      (Logic.alreadyResolvedObj false)
    exact (h1.trans h2).trans ((Grows.push _ _).trans (Grows.push _ _))
  have hpres : Preserves W σ (Logic.capabilityState σ) := hgrow.preserves W
  obtain ⟨g, hg, hgo⟩ := hinv.global
  obtain ⟨h1, h2, h3, h4⟩ := typed_withModules ((Logic.capabilityState σ).modules.set! 0 r₀') hc1 hc2 hc3
    ⟨g, by rw [show (Logic.capabilityState σ).globalEnv = σ.globalEnv from rfl, hgrow.envs]; exact hg, hgo⟩
  have hρ0 : ρ.modules[0]? = some r₀' := getElem?_set!_eq (show (Logic.capabilityState σ).modules[0]? = some r₀ from hr₀)
  have hρj : ∀ j, j ≠ 0 → ρ.modules[j]? = σ.modules[j]? := fun j hj => getElem?_set!_ne hj
  have hstatus : ∀ (k : Nat) (rk : ModuleRecord), σ.modules[k]? = some rk → rk.status = .linked →
      ∃ rk', ρ.modules[k]? = some rk' ∧ Started rk'.status := by
    intro k rk hk hkl
    by_cases hk0 : k = 0
    · subst hk0; rw [hr₀] at hk; cases hk; exact ⟨r₀', hρ0, .inl hkl⟩
    · exact ⟨rk, by rw [hρj k hk0]; exact hk, .inl hkl⟩
  have hinvρ : EvalInv p D n W ρ [] := by
    refine ⟨⟨h1, h2, h3, h4, (show RecordsOf p (Logic.capabilityState σ).modules from hinv.records).set
      (show (Logic.capabilityState σ).modules[0]? = some r₀ from hr₀) rfl, hcap.withModules _⟩, fun j rj hj => ?_,
      List.nodup_nil,
      fun _ h => by cases h⟩
    have hrj : ∃ rj₀, σ.modules[j]? = some rj₀ ∧ (rj₀ = rj ∨ (rj₀ = r₀ ∧ rj = r₀')) := by
      by_cases hj0 : j = 0
      · subst hj0; rw [hρ0] at hj; cases hj; exact ⟨r₀, hr₀, .inr ⟨rfl, rfl⟩⟩
      · rw [hρj j hj0] at hj; exact ⟨rj, hj, .inl rfl⟩
    obtain ⟨rj₀, hrj₀, hrjeq⟩ := hrj
    obtain ⟨⟨herrj, hasyncj, _⟩, hstj⟩ := hinv.recs j rj₀ hrj₀
    have hsame : rj.evaluationError = rj₀.evaluationError ∧ rj.asyncEvaluationOrder = rj₀.asyncEvaluationOrder ∧
        rj.status = rj₀.status ∧ rj.environment = rj₀.environment := by
      rcases hrjeq with rfl | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨by rw [hsame.1]; exact herrj, by rw [hsame.2.1]; exact hasyncj, ?_⟩
    rcases hstj with ⟨a, _, c⟩ | ⟨_, _, c, _⟩ | ⟨a, _, menv, he, hlk, hreach⟩
    · exact .inl ⟨by rw [hsame.2.2.1]; exact a, c⟩
    · cases c
    · have hjn : j < p.modules.length := by rw [← hinv.records.size]; exact (Array.getElem?_eq_some_iff.mp hrj₀).1
      refine .inr ⟨menv, _, by rw [hsame.2.2.2]; exact he, List.getElem?_eq_getElem hjn,
        (hlk.preserve hpres (WorldExtends.refl W)).withModules _, fun k hk => ?_, .inl ⟨by rw [hsame.2.2.1]; exact a, by simp⟩⟩
      obtain ⟨rk, hrk, hrkl⟩ := hreach k hk
      exact hstatus k rk hrk hrkl
  rcases fuel with _ | f
  · simp [innerModuleEvaluation, Builtins.Promise.catchThrow, run_bind, Logic.run_tryCatch, Sat,
      Modelled]
  have he := eval_module hP hrank (f + 1) 0 [] 0 W ρ hinvρ h0 (fun _ h => by cases h) ⟨r₀', hρ0, .inl hl₀⟩
  unfold Builtins.Promise.catchThrow
  rw [run_bind, Logic.run_tryCatch, Logic.run_map]
  rcases hres : run (innerModuleEvaluation (f + 1) 0 [] 0) ρ with ⟨e | a, σ'⟩ <;> rw [hres] at he
  · cases e with
    | throw v =>
      obtain ⟨W', _, hes, hdone, hev⟩ := he
      obtain ⟨r0, hr0, hr0e⟩ := hev 0 (by simp)
      simp only [run_pure]
      rw [run_bind, Logic.run_get]
      dsimp only
      let P : Nat → PUnit → State → Prop := fun i _ σ'' => (∃ ms, σ'' = { σ' with modules := ms }) ∧
        σ''.modules.size = σ'.modules.size ∧
        (∀ (j : Nat) (r'' : ModuleRecord), σ''.modules[j]? = some r'' →
          σ'.modules[j]? = some r'' ∨ r''.evaluationError = some v) ∧
        (0 < i → ∃ r0', σ''.modules[0]? = some r0' ∧ r0'.evaluationError = some v)
      refine sat_bind (sat_forIn P (List.range σ'.modules.size) _ 0 (fun i hi b σ'' hP => ?_) ⟨⟩ σ'
        ⟨⟨σ'.modules, rfl⟩, rfl, fun j r h => .inl h, fun h => absurd h (Nat.lt_irrefl 0)⟩) (fun _ σ'' hP => ?_)
      · obtain ⟨⟨ms, rfl⟩, hsz, hrel, h0'⟩ := hP
        have hi' : i < σ'.modules.size := by simpa using hi
        simp only [List.getElem_range, Nat.zero_add] at hi ⊢
        have hri : ms[i]? = some ms[i] := Array.getElem?_eq_getElem (by simp at hsz; omega)
        rw [run_bind, run_getModule hri]
        dsimp only
        split
        · rename_i hevi
          simp only [↓reduceIte]
          rw [run_bind, run_modifyModule hri]
          refine ⟨⟨⟩, rfl, ⟨_, rfl⟩, by simp [hsz], fun j r h => ?_, fun _ => ?_⟩
          · by_cases hji : j = i
            · subst hji
              rw [getElem?_set!_eq hri] at h
              cases h
              exact .inr rfl
            · rw [getElem?_set!_ne hji] at h
              exact hrel j r h
          · by_cases hi0 : i = 0
            · subst hi0; exact ⟨_, getElem?_set!_eq hri, rfl⟩
            · obtain ⟨r0', h0r, h0e⟩ := h0' (by omega)
              exact ⟨r0', by rw [getElem?_set!_ne (Ne.symm hi0)]; exact h0r, h0e⟩
        · rename_i hnevi
          simp only [Bool.false_eq_true, ↓reduceIte, run_pure]
          refine ⟨⟨⟩, rfl, ⟨ms, rfl⟩, hsz, hrel, fun _ => ?_⟩
          by_cases hi0 : i = 0
          · subst hi0
            rcases hrel 0 _ hri with h | h
            · rw [hr0] at h; cases h; simp [hr0e] at hnevi
            · exact ⟨_, hri, h⟩
          · exact h0' (by omega)
      · obtain ⟨⟨ms, rfl⟩, _, hrel, h0'⟩ := hP
        have hc := hes.cap.capability
        rw [run_bind, show (Logic.capabilityAt σ.objs.size).reject = .object (σ.objs.size + 3) from rfl,
          Logic.run_reject_capability (s := { σ' with modules := ms }) hc.promise hc.record hc.reject]
        refine settle_program (σ := σ') hP ms (.rejected v) hes (fun j r h hst herr => ?_) hdone (fun h => ?_)
        · rcases hrel j r h with h' | h'
          · exact h'
          · rw [herr] at h'; cases h'
        · obtain ⟨r0', h0r, h0e⟩ := h0' (by simp only [List.length_range, Nat.zero_add]; rw [hes.records.size]; exact h0)
          simp [h0r, h0e] at h
    | outOfFuel => simp [Sat, Modelled]
    | limit _ => simp [Sat, Modelled]
    | unsupported _ => exact absurd he id
  · obtain ⟨_, W', _, hinv', ⟨rm, hrm, hev, _⟩, _⟩ := he
    dsimp only
    rw [run_bind, run_getModule hrm]
    simp only [hev, ↓reduceIte]
    have hc := hinv'.cap.capability
    rw [run_bind, show (Logic.capabilityAt σ.objs.size).resolve = .object (σ.objs.size + 2) from rfl,
      Logic.run_resolve_capability hc.promise hc.record hc.resolve]
    exact settle_program hP σ'.modules (.fulfilled .undefined) hinv'.toEvalState (fun j r h _ _ => h) hinv'.done
      (fun _ => by simp [hrm, hev])

/-- A typed program evaluates, from the initial realm, to exports of their types, in a state whose
closures run functions of the fragment. -/
theorem typed_programSafety {p : Program} {D : List (List (String × VarTy))} {sigs : List (List (String × Ty))}
    (hP : HasProgram p D sigs) (k : Nat) :
    ProgramOutcome p sigs ((evalProgram k p).run initialState) ∧
      ∀ v s', (evalProgram k p).run initialState = (.ok v, s') → FragmentClosures s' := by
  obtain ⟨rank, hrank⟩ := hP.acyclic
  have hrr : ReexportsRequested p := fun m pm hpm => by
    obtain ⟨_, _, _, _, hmod⟩ := hP.modules m pm hpm
    cases hmod with
    | mk hpm' hm' _ _ hce hcs => rw [hpm] at hpm'; cases hpm'; subst hm'; exact ⟨hce, hcs⟩
  have h0 : 0 < p.modules.length := List.length_pos_iff.mpr hP.entry
  obtain ⟨hs₀, hl₀, hfc₀⟩ := initial_realm
  have hg₀ := initial_globalOuter
  have hpp₀ : initialState.intrinsics.promisePrototype < initialState.objs.size :=
    Logic.world_initialState.realm.promisePrototype
  generalize initialState = s₀ at hs₀ hl₀ hfc₀ hg₀ hpp₀ ⊢
  obtain ⟨h1, h2, h3, h4⟩ := typed_withModules p.records hs₀ hl₀ hfc₀ hg₀
  have hinv₀ : LinkInv p D (realmStoreTy s₀) { s₀ with modules := p.records } [] := by
    refine ⟨h1, h2, h3, h4, Program.records_static p, fun j r hj => ?_, List.nodup_nil, hpp₀⟩
    rw [show ({ s₀ with modules := p.records } : State).modules = p.records from rfl,
      p.records_getElem?] at hj
    obtain ⟨pm, _, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, rfl, by simp⟩⟩
  have hsat : Sat (fun _ s' => ProgramState p sigs s') ((evalProgram k p).run s₀) := by
    show Sat _ (run (evalProgram k p) s₀)
    unfold evalProgram loadProgram
    rw [run_bind, Logic.run_modify]
    dsimp only
    exact sat_bind (link_program hP hrr hrank k hinv₀ h0)
      (fun _ σ ⟨_, _, hinv', r₀, hr₀, hl₀'⟩ => evaluate_program hP hrank k hinv' hr₀ hl₀' h0)
  rcases hr : (evalProgram k p).run s₀ with ⟨e | v, s'⟩ <;> rw [hr] at hsat
  · cases e with
    | throw _ => exact ⟨trivial, fun _ _ h => by cases h⟩
    | outOfFuel => exact ⟨trivial, fun _ _ h => by cases h⟩
    | limit _ => exact ⟨trivial, fun _ _ h => by cases h⟩
    | unsupported _ => exact absurd hsat id
  · obtain ⟨W, hs, hl, hfc, he, hex⟩ := hsat
    exact ⟨⟨W, hs, hl, he, hex⟩, fun _ _ h => by cases h; exact hfc⟩

/-- Every program all of whose modules the checker accepts evaluates, from the initial realm, for
any fuel, without reaching an unmodelled case, to exports of their types. -/
theorem programSafety : ProgramSafety := fun _ _ _ hP k => (typed_programSafety hP k).1

end JS.Types
