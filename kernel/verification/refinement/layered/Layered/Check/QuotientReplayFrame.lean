import Layered.Check.EnvOKSteps
import Layered.Check.QuotientCalls
import Layered.Check.CheckEq
import Layered.Check.KnownResolutions
import Layered.Check.Unwind

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem quotient_checker_terms {ctx : synthetic.Context} {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {ck : check.Checker}
    (call : check.Checker.new cfg t ev ctx s params = Result.ok ck) :
    ck.en.t = t := by
  unfold check.Checker.new check.Checker.with_safety at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨en, made, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  exact (engine_new_fields made).1

private theorem quotient_checker_result_terms {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    (call : check.Checker.into_parts ck = Result.ok (t, s)) : t = ck.en.t := by
  unfold check.Checker.into_parts nbe.Engine.into_parts at call
  exact (Prod.mk.inj (Result.ok_injective call)).1.symm

private theorem quotient_eq_terms {ctx : synthetic.Context} {cfg : limits.Config} {t t' start : term.Terms} {e : env.Environment}
    {eq eu param a b : U32} {former ctor : env.Decl} {s : nbe.Store} {params : alloc.vec.Vec U32}
    {ck checked : check.Checker} {rest : nbe.Store}
    (store : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (read : ∀ key row, env.Environment.get e key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell t.scope) row.ty T)
    (family : env.Environment.get e a = Result.ok (.Ok former))
    (constructor : env.Environment.get e b = Result.ok (.Ok ctor))
    (level : term.Terms.level t (.Param param) = Result.ok (eu, start))
    (fresh : check.Checker.new cfg start e ctx s params = Result.ok ck)
    (accepted : quotient.check_eq ck eq eu former ctor = Result.ok (.Ok (), checked))
    (returned : check.Checker.into_parts checked = Result.ok (t', rest)) :
    StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      TermArenasExtend t.scope t'.scope ∧ ArenaExtends t.u.levels t'.u.levels := by
  obtain ⟨step, store', wf', inst', levels', paramCell⟩ := terms_level_ok store levels inst level
  have scope : start.scope = t.scope := congrArg (·.scope) step
  have terms := quotient_checker_terms fresh
  obtain ⟨_, familyTy⟩ := read a former family
  obtain ⟨_, ctorTy⟩ := read b ctor constructor
  have eval : LvlEval (arenaCell ck.en.t.u.levels) eu (.param param) := by
    rw [terms]
    exact .param paramCell
  have keys : ck.en.t.scope = t.scope := (congrArg (·.scope) terms).trans scope
  obtain ⟨_, _, _, growNodes, growLevels, checkedStore, checkedWF, checkedInst⟩ :=
    check_eq_sound (terms ▸ store') (terms ▸ wf') (terms ▸ inst') (keys ▸ familyTy) (keys ▸ ctorTy) eval accepted
  rw [quotient_checker_result_terms returned]
  exact ⟨checkedStore, checkedWF, checkedInst, keys ▸ growNodes,
    levels'.trans (terms ▸ growLevels)⟩

open Lean.Parser.Tactic in
local macro "accept_quotient_guard " h:ident r:ident " unless " p:term : tactic => `(tactic|
  (by_cases wrong : $p = true
   · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at $h:ident
     obtain ⟨_, _, rejected⟩ := bind_eq_ok $h
     exact ($r (Result.ok_injective rejected).symm).elim
   rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at $h:ident))

/-- The sort-check tail of `check_primitive`, from the term store the equality check leaves. -/
private theorem quotient_primitive_finish {cfg : limits.Config} {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk u v : U32} {eq : Option U32} {T : RawTerm}
    (type : RawTermDenotes (termCell input.t.scope) d.ty T)
    (start : term.Terms)
    (startStore : StoreOK start.u.levels start.scope) (startWF : LevelArenaWF start.u.levels)
    (startInst : InstOK start)
    (nodes : TermArenasExtend input.t.scope start.scope)
    (levels : ArenaExtends input.t.u.levels start.u.levels)
    (ran : (do
      let (taken, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault start
      let st ← nbe.Store.Insts.CoreDefaultDefault.default
      let ps ← alloc.vec.CloneVec.clone core.clone.CloneU32 d.params
      let ck ← check.Checker.new cfg taken input.env (liveContext input.views.current_opaque) st ps
      let key ← lift (core.option.Option.unwrap_or eq 0#u32)
      let (verdict, checked) ← quotient.check_quotient_type ck d kind quot mk key u v
      let (returned, _) ← check.Checker.into_parts checked
      Result.ok (verdict, { input with t := returned })) = .ok (.Ok (), output)) :
    ∃ (sourceLevel targetLevel : U32) (start : term.Terms) (s : nbe.Store) (ps : alloc.vec.Vec U32)
      (base stage checked : check.Checker) (l : U32),
      T = quotSigRaw kind quot mk (eq.getD 0#u32) sourceLevel targetLevel ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new cfg start input.env (liveContext input.views.current_opaque) s ps = Result.ok base ∧
      Grown base stage ∧ ScopeOnly base.en.t stage.en.t ∧ stage.en.locals.val ≠ [] ∧
      StoreOK stage.en.t.u.levels stage.en.t.scope ∧ LevelArenaWF stage.en.t.u.levels ∧ InstOK stage.en.t ∧
      TermArenasExtend input.t.scope stage.en.t.scope ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      RawTermDenotes (termCell stage.en.t.scope) d.ty T ∧
      check.Checker.infer_sort stage d.ty true = Result.ok (.Ok l, checked) ∧ output.t = checked.en.t := by
  obtain ⟨⟨taken, _⟩, take, ran⟩ := bind_eq_ok ran
  obtain ⟨st, defaulted, ran⟩ := bind_eq_ok ran
  obtain ⟨ps, _, ran⟩ := bind_eq_ok ran
  obtain ⟨base, opened, ran⟩ := bind_eq_ok ran
  obtain ⟨key, selectedKey, ran⟩ := bind_eq_ok ran
  have keyEq : key = eq.getD 0#u32 := by
    cases eq <;> exact (Result.ok_injective selectedKey).symm
  subst key
  obtain ⟨⟨verdict, checked⟩, compared, ran⟩ := bind_eq_ok ran
  obtain ⟨⟨returned, _⟩, parts, ran⟩ := bind_eq_ok ran
  obtain ⟨rfl, state⟩ := Prod.mk.inj (Result.ok_injective ran)
  have takenEq := take_terms take
  subst taken
  have baseTerms := quotient_checker_terms opened
  obtain ⟨signature, stage, l, grew, localNonempty, nodeGrowth, scopeOnly, storeAt, typeAt, accepted⟩ :=
    check_quotient_type_sig (baseTerms ▸ startStore)
      (baseTerms ▸ type.mono nodes.cells) compared
  have universesKept : stage.en.t.u = start.u := scopeOnly.u.trans (congrArg (·.u) baseTerms)
  refine ⟨u, v, start, st, ps, base, stage, checked, l, signature, defaulted, opened, grew, scopeOnly, localNonempty,
    storeAt, universesKept.symm ▸ startWF, (baseTerms ▸ startInst).scope_grow scopeOnly nodeGrowth,
    nodes.trans (baseTerms ▸ nodeGrowth), ?_, typeAt, accepted, ?_⟩
  · rw [universesKept]
    exact levels
  · rw [← state]
    exact quotient_checker_result_terms parts

#decompose quotient.check_primitive QPrim.split
  afterLets (branch 1 (afterLets (branch 0 (afterLets (branch 0 (letAt 0 (full))))))) => QPrim.eqGate

/-- The optional equality check of `check_primitive`: when it does not reject, it keeps the term
store's physical facts and continues with its terms. -/
private theorem quotient_eq_gate_accept {cfg : limits.Config} {input : parse.Input} {t₁ : term.Terms} {eq : U32}
    {eqGate : term.Terms × Option U32 ⊕ core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input}
    (store₁ : StoreOK t₁.u.levels t₁.scope) (wf₁ : LevelArenaWF t₁.u.levels) (inst₁ : InstOK t₁)
    (scope₁ : t₁.scope = input.t.scope)
    (rows : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    (eqRun : QPrim.eqGate cfg input (some eq) t₁ = Result.ok eqGate)
    (rejects : ∀ {err : error_ast.Error error.Diagnostic} {state : parse.Input},
      eqGate = .inr (.Err err, state) → False) :
    ∃ t₄, eqGate = .inl (t₄, some eq) ∧ StoreOK t₄.u.levels t₄.scope ∧ LevelArenaWF t₄.u.levels ∧
      InstOK t₄ ∧ TermArenasExtend t₁.scope t₄.scope ∧ ArenaExtends t₁.u.levels t₄.u.levels := by
  unfold QPrim.eqGate at eqRun
  obtain ⟨rEq, eqGet, eqRun⟩ := bind_eq_ok eqRun
  cases rEq with
  | Err err => exact (rejects (Result.ok_injective eqRun).symm).elim
  | Ok info =>
  cases infoKind : info.kind <;> simp only [infoKind] at eqRun
  all_goals try (obtain ⟨_, _, fail⟩ := bind_eq_ok eqRun; exact (rejects (Result.ok_injective fail).symm).elim)
  rename_i np ni ctors recursive reflexive nst all res idx
  split at eqRun
  case h_2 => obtain ⟨_, _, fail⟩ := bind_eq_ok eqRun; exact (rejects (Result.ok_injective fail).symm).elim
  rename_i nParams
  split at eqRun
  case h_2 => obtain ⟨_, _, fail⟩ := bind_eq_ok eqRun; exact (rejects (Result.ok_injective fail).symm).elim
  rename_i nIndices
  obtain ⟨_, _, eqRun⟩ := bind_eq_ok eqRun
  obtain ⟨wrongFamily, _, eqRun⟩ := bind_eq_ok eqRun
  accept_quotient_guard eqRun rejects unless wrongFamily
  accept_quotient_guard eqRun rejects unless (nst != 0#usize)
  accept_quotient_guard eqRun rejects unless (alloc.vec.Vec.len info.params != 1#usize)
  accept_quotient_guard eqRun rejects unless (alloc.vec.Vec.len ctors != 1#usize)
  obtain ⟨ctorKey, _, eqRun⟩ := bind_eq_ok eqRun
  obtain ⟨rCtor, ctorGet, eqRun⟩ := bind_eq_ok eqRun
  cases rCtor with
  | Err err => exact (rejects (Result.ok_injective eqRun).symm).elim
  | Ok constructor =>
  obtain ⟨⟨copy, good⟩, shape, next⟩ := bind_eq_ok eqRun
  change (if good then (if info.unsafe_ then _ else _) else _) = _ at next
  have copyEq : copy = constructor := by
    cases constructor.kind <;> simp only at shape
    unwind shape
    all_goals cases Result.ok_injective shape; rfl
  rw [copyEq] at next
  cases good with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at next
    obtain ⟨_, _, fail⟩ := bind_eq_ok next
    exact (rejects (Result.ok_injective fail).symm).elim
  | true =>
  simp only [↓reduceIte] at next
  accept_quotient_guard next rejects unless info.unsafe_
  accept_quotient_guard next rejects unless info.«partial»
  accept_quotient_guard next rejects unless constructor.unsafe_
  accept_quotient_guard next rejects unless constructor.«partial»
  obtain ⟨ep, _, next⟩ := bind_eq_ok next
  obtain ⟨⟨eu, t₂⟩, levelEq, next⟩ := bind_eq_ok next
  simp only [input_live_context, bind_ok] at next
  obtain ⟨⟨tArg, _⟩, takeEq, next⟩ := bind_eq_ok next
  obtain ⟨stEq, _, next⟩ := bind_eq_ok next
  obtain ⟨psEq, _, next⟩ := bind_eq_ok next
  obtain ⟨eqck, openEq, next⟩ := bind_eq_ok next
  obtain ⟨⟨verdictEq, eqDone⟩, eqCheck, next⟩ := bind_eq_ok next
  obtain ⟨⟨t₄, _⟩, eqParts, next⟩ := bind_eq_ok next
  cases verdictEq with
  | Err err => exact (rejects (Result.ok_injective next).symm).elim
  | Ok good =>
  cases good
  have eqGrowth := quotient_eq_terms store₁ wf₁ inst₁
    (fun key row hit => by
      obtain ⟨tm, read⟩ := rows key row hit
      exact ⟨tm, scope₁.symm ▸ read⟩)
    eqGet ctorGet levelEq ((take_terms takeEq) ▸ openEq) eqCheck eqParts
  exact ⟨t₄, (Result.ok_injective next).symm, eqGrowth⟩


-- The equality check inlines its nested row and safety guards.
/-- A successful primitive check reaches the signature's actual sort checker
with intact physical stores, including after the optional equality check. -/
private theorem quotient_primitive_sort_trace {cfg : limits.Config} {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32}
    (run : quotient.check_primitive cfg input d kind quot mk eq = Result.ok (.Ok (), output))
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (termCell input.t.scope) d.ty T) :
    ∃ (u v : U32) (start : term.Terms) (s : nbe.Store) (ps : alloc.vec.Vec U32)
      (base stage checked : check.Checker) (l : U32),
      T = quotSigRaw kind quot mk (eq.getD 0#u32) u v ∧
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new cfg start input.env (liveContext input.views.current_opaque) s ps = Result.ok base ∧
      Grown base stage ∧ ScopeOnly base.en.t stage.en.t ∧ stage.en.locals.val ≠ [] ∧
      StoreOK stage.en.t.u.levels stage.en.t.scope ∧ LevelArenaWF stage.en.t.u.levels ∧ InstOK stage.en.t ∧
      TermArenasExtend input.t.scope stage.en.t.scope ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      RawTermDenotes (termCell stage.en.t.scope) d.ty T ∧
      check.Checker.infer_sort stage d.ty true = Result.ok (.Ok l, checked) ∧ output.t = checked.en.t := by
  rw [QPrim.split] at run
  obtain ⟨_, _, prim⟩ := bind_eq_ok run
  obtain ⟨count, _, prim⟩ := bind_eq_ok prim
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at prim
    obtain ⟨_, _, prim⟩ := bind_eq_ok prim
    cases (Prod.mk.inj (Result.ok_injective prim)).1
  rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at prim
  obtain ⟨p, _, prim⟩ := bind_eq_ok prim
  obtain ⟨⟨u, t₀⟩, levelP, prim⟩ := bind_eq_ok prim
  obtain ⟨⟨t₁, v⟩, rest, prim⟩ := bind_eq_ok prim
  obtain ⟨terms₀, store₀, wf₀, inst₀, levels₀, _⟩ := terms_level_ok store levels inst levelP
  obtain ⟨scope₁, store₁, wf₁, inst₁, levels₁⟩ :
      t₁.scope = input.t.scope ∧ StoreOK t₁.u.levels t₁.scope ∧ LevelArenaWF t₁.u.levels ∧
        InstOK t₁ ∧ ArenaExtends input.t.u.levels t₁.u.levels := by
    split at rest
    · obtain ⟨p, _, rest⟩ := bind_eq_ok rest
      obtain ⟨⟨lv, next⟩, levelV, rest⟩ := bind_eq_ok rest
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective rest)
      obtain ⟨shape, storeV, wfV, instV, levelsV, _⟩ := terms_level_ok store₀ wf₀ inst₀ levelV
      exact ⟨by rw [shape, terms₀], storeV, wfV, instV, levels₀.trans levelsV⟩
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective rest)
      exact ⟨by rw [terms₀], store₀, wf₀, inst₀, levels₀⟩
  obtain ⟨_, _, prim⟩ := bind_eq_ok prim
  obtain ⟨familyGate, familyRun, prim⟩ := bind_eq_ok prim
  cases familyGate with
  | inr rejected =>
    cases Result.ok_injective prim
    unwind familyRun
    all_goals cases Result.ok_injective familyRun
  | inl _ =>
  iterate 2 obtain ⟨_, _, prim⟩ := bind_eq_ok prim
  obtain ⟨mkGate, mkRun, prim⟩ := bind_eq_ok prim
  cases mkGate with
  | inr rejected =>
    cases Result.ok_injective prim
    unwind mkRun
    all_goals cases Result.ok_injective mkRun
  | inl _ =>
  obtain ⟨eqGate, eqRun, cont⟩ := bind_eq_ok prim
  clear prim
  have rejects {err : error_ast.Error error.Diagnostic} {state : parse.Input}
      (bad : eqGate = .inr (.Err err, state)) : False := by
    rw [bad] at cont
    cases (Prod.mk.inj (Result.ok_injective cont)).1
  cases eq with
  | none =>
    unfold QPrim.eqGate at eqRun
    have gate : eqGate = .inl (t₁, none) := (Result.ok_injective eqRun).symm
    rw [gate] at cont
    simp only [input_live_context, bind_ok] at cont
    exact quotient_primitive_finish type t₁ store₁ wf₁ inst₁ (scope₁.symm ▸ TermArenasExtend.refl _) levels₁ cont
  | some eq =>
    obtain ⟨t₄, gate, store₄, wf₄, inst₄, scope₄, levels₄⟩ :=
      quotient_eq_gate_accept store₁ wf₁ inst₁ scope₁ rows eqRun rejects
    rw [gate] at cont
    simp only [input_live_context, bind_ok] at cont
    exact quotient_primitive_finish type t₄ store₄ wf₄ inst₄ (scope₁.symm ▸ scope₄)
      (levels₁.trans levels₄) cont

/-- A successful primitive check reaches the signature's actual sort checker
with intact physical stores, including after the optional equality check. -/
theorem quotient_primitive_sort_entry {cfg : limits.Config} {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk : U32} {eq : Option U32}
    (run : quotient.check_primitive cfg input d kind quot mk eq = Result.ok (.Ok (), output))
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (termCell input.t.scope) d.ty T) :
    ∃ start s ps base stage checked l,
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new cfg start input.env (liveContext input.views.current_opaque) s ps = Result.ok base ∧
      Grown base stage ∧ ScopeOnly base.en.t stage.en.t ∧ stage.en.locals.val ≠ [] ∧
      StoreOK stage.en.t.u.levels stage.en.t.scope ∧ LevelArenaWF stage.en.t.u.levels ∧ InstOK stage.en.t ∧
      TermArenasExtend input.t.scope stage.en.t.scope ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      RawTermDenotes (termCell stage.en.t.scope) d.ty T ∧
      check.Checker.infer_sort stage d.ty true = Result.ok (.Ok l, checked) ∧ output.t = checked.en.t := by
  obtain ⟨_, _, start, s, ps, base, stage, checked, l, _, rest⟩ :=
    quotient_primitive_sort_trace run store levels inst rows type
  exact ⟨start, s, ps, base, stage, checked, l, rest⟩

/-- The replay wrapper can intern a spelling before checking an eliminator.
That step keeps the declaration reads and the same term operands. -/
theorem replayed_quotient_sort_entry {cfg : limits.Config} {input output : parse.Input} {d : env.Decl} {display : U32}
    {prior : U32 → Option env.Decl}
    (call : quotientReplayedAt cfg input d display = Result.ok (.Ok (), output))
    (table : EnvRows input.env prior)
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, prior key = some row →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    {T : RawTerm} (type : RawTermDenotes (termCell input.t.scope) d.ty T) :
    ∃ e start s ps base stage checked l,
      nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s ∧
      check.Checker.new cfg start e (liveContext input.views.current_opaque) s ps = Result.ok base ∧
      Grown base stage ∧ ScopeOnly base.en.t stage.en.t ∧ stage.en.locals.val ≠ [] ∧
      StoreOK stage.en.t.u.levels stage.en.t.scope ∧ LevelArenaWF stage.en.t.u.levels ∧ InstOK stage.en.t ∧
      TermArenasExtend input.t.scope stage.en.t.scope ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      RawTermDenotes (termCell stage.en.t.scope) d.ty T ∧
      check.Checker.infer_sort stage d.ty true = Result.ok (.Ok l, checked) ∧ output.t = checked.en.t := by
  obtain ⟨_, _, _, _, e, _, _, _, _, _, _, _, named, _, primitive, _⟩ := quotient_replayed_calls call
  have namedTable : EnvRows e prior := by
    rcases named with ⟨_, _, nameAt, _⟩ | ⟨_, _, rfl, _⟩
    · exact table.kept (name_kept nameAt)
    · exact table
  obtain ⟨start, s, ps, base, stage, checked, l, facts⟩ :=
    quotient_primitive_sort_entry primitive store levels inst
      (fun key row found => rows key row ((env_get_rows namedTable key row).mp found)) type
  exact ⟨e, start, s, ps, base, stage, checked, l, facts⟩

private theorem accepted_verdict {T : Type} {en en' : nbe.Engine} {v : T}
    {r : core.result.Result T nbe.Fail}
    (call : nbe.diagnostic.verdict en r = Result.ok (.Ok v, en')) :
    r = .Ok v ∧ en' = en := by
  unfold nbe.diagnostic.verdict at call
  cases r with
  | Ok found =>
    obtain ⟨eq, same⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨congrArg core.result.Result.Ok (core.result.Result.Ok.inj eq), same.symm⟩
  | Err err =>
    unwind call
    all_goals have bad := (Prod.mk.inj (Result.ok_injective call)).1
    all_goals cases bad

private theorem accepted_sort_whnf {en en' : nbe.Engine} {value : nbe.V} {level : U32}
    (call : nbe.Engine.sort_level en value = Result.ok (.Ok level, en')) :
    ∃ whnf, nbe.Engine.whnf en value = Result.ok (.Ok whnf, en') := by
  rw [nbe.Engine.sort_level.eq_def] at call
  obtain ⟨⟨r, normalized⟩, whnf, call⟩ := bind_eq_ok call
  cases r with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok found =>
    peel call as ⟨view, readView⟩
    peel call as ⟨cell, readCell⟩
    cases cell
    all_goals first
      | (cases Result.ok_injective call; exact ⟨found, whnf⟩)
      | (obtain ⟨_, _, call⟩ := bind_eq_ok call
         cases (Prod.mk.inj (Result.ok_injective call)).1)

/-- Successful sort inference runs inference and weak-head normalization before
its final universe writes. The accepted diagnostic conversions retain their engines. -/
theorem infer_sort_level_steps {ck checked : check.Checker} {e l : U32}
    (call : check.Checker.infer_sort ck e true = Result.ok (.Ok l, checked)) :
    ∃ (inferred normalized : nbe.Engine) (type whnf : nbe.V),
      nbe.Engine.infer ck.en true nbe.ROOT e = Result.ok (.Ok type, inferred) ∧
      nbe.Engine.whnf inferred type = Result.ok (.Ok whnf, normalized) ∧
      LevelSteps normalized.t checked.en.t := by
  unfold check.Checker.infer_sort at call
  obtain ⟨⟨r, inferred⟩, infer, call⟩ := bind_eq_ok call
  cases r with
  | Err _ =>
    cases (Prod.mk.inj (Result.ok_injective call)).1
  | Ok type =>
    obtain ⟨⟨r, normalized⟩, sort, call⟩ := bind_eq_ok call
    obtain ⟨mapped, mapAt, call⟩ := bind_eq_ok call
    unfold core.result.Result.map_err at mapAt
    cases r with
    | Err err =>
      obtain ⟨_, _, mapAt⟩ := bind_eq_ok mapAt
      cases Result.ok_injective mapAt
      cases (Prod.mk.inj (Result.ok_injective call)).1
    | Ok lv =>
      cases Result.ok_injective mapAt
      obtain ⟨⟨_, exported⟩, exportAt, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      unfold nbe.Engine.infer_term at infer
      obtain ⟨⟨observed, engine⟩, ran, accepted⟩ := bind_eq_ok infer
      obtain ⟨rfl, rfl⟩ := accepted_verdict accepted
      unfold nbe.Engine.level_of_sort at sort
      obtain ⟨⟨observed, engine⟩, found, accepted⟩ := bind_eq_ok sort
      obtain ⟨rfl, rfl⟩ := accepted_verdict accepted
      obtain ⟨whnf, head⟩ := accepted_sort_whnf found
      obtain ⟨t, terms, steps⟩ := export_level_frame _ _ _ exportAt
      have exportedEq : exported = { normalized with t } := terms
      subst exported
      exact ⟨inferred, normalized, type, whnf, ran, head, steps⟩

/-- The accepted primitive's raw signature and the sort check in the actual checker world. -/
theorem quotient_primitive_infer {cfg : limits.Config} {input output : parse.Input} {d : env.Decl} {kind : Str}
    {quot mk : U32} {eq : Option U32} {rows : U32 → Option env.Decl}
    (run : quotient.check_primitive cfg input d kind quot mk eq = .ok (.Ok (), output))
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t) (envOK : EnvOK input.t input.env synthetic.Context.LIVE rows)
    (closed : TermClosed input.t d.ty) :
    ∃ (stage : check.Checker) (Δ : Ctx) (τ : CVal) (u : Lvl) (ul vl : U32),
      let W := { engineWorld stage.en with authorized := fun _ => False }
      stage.en.env = input.env ∧
      TermArenasExtend input.t.scope stage.en.t.scope ∧
      ArenaExtends input.t.u.levels stage.en.t.u.levels ∧
      WorldMatches W stage.en ∧
      RawTermDenotes (termCell stage.en.t.scope) d.ty (quotSigRaw kind quot mk (eq.getD 0#u32) ul vl) ∧
      Derives W Δ (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ (.whnf τ (.sort u)) := by
  obtain ⟨term, raw, bound⟩ := closed
  have declared : ∀ key row, env.Environment.get input.env key = .ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T := by
    intro key row found
    obtain ⟨tm, read, _⟩ := envOK.tyClosed key row ((env_get_rows envOK.table key row).mp found)
    exact ⟨tm, read⟩
  obtain ⟨ul, vl, start, st, ps, base, stage, checked, l, signature, defaulted, opened, grew, _, _, storeAt, wfAt, _,
    growTerms, growLevels, rawAt, inferred, _⟩ := quotient_primitive_sort_trace run store levels inst declared raw
  have init := opened
  unfold check.Checker.new check.Checker.with_safety at init
  obtain ⟨_, _, init⟩ := bind_eq_ok init
  obtain ⟨baseEngine, made, init⟩ := bind_eq_ok init
  have baseEq : base.en = baseEngine := by rw [← Result.ok_injective init]
  obtain ⟨_, envEq, ctxEq, known, packEmpty, extraEmpty, _, _, _, _, _, _⟩ := engine_new_fields made
  obtain ⟨t, locals, binders, _, stageEq, _⟩ := grew
  have enEq : stage.en = { baseEngine with t, locals, local_binders := binders } := by
    rw [stageEq, baseEq]
  have atEnv : stage.en.env = input.env := by rw [enEq]; exact envEq
  have atCtx : stage.en.context = liveContext input.views.current_opaque := by rw [enEq]; exact ctxEq
  have atKnown : nbe.Known.new input.env synthetic.Context.LIVE = .ok stage.en.known := by
    rw [enEq]
    exact known
  have packed : stage.en.packed.val = [] := by rw [enEq]; exact packEmpty
  have extra : stage.en.extra.val = [] := by rw [enEq]; exact extraEmpty
  have overlay : NodeOverlayOK stage.en := by
    constructor <;> intro i x hc <;> simp [packed, extra] at hc
  have metadata := engine_new_declMetaAgrees envOK.table envOK.quotKind made
  have metaAt : DeclMetaAgrees stage.en.decl_meta stage.en.env := by rw [enEq]; exact metadata
  let W := { engineWorld stage.en with authorized := fun _ => False }
  have world : WorldMatches W stage.en := by
    apply engineWorld_matches_with_authorization storeAt wfAt overlay metaAt
    · rw [atEnv, atCtx]
      have grown := envOK.grow growTerms levels.mem wfAt.mem growLevels
      exact { grown with reservedNamed := grown.reservedNamed }
    · rw [atEnv, atCtx]
      exact knownOK_live atKnown
    · intro _ forbidden
      exact forbidden.elim
  obtain ⟨_, context, inv, _, _, _, _, _, _, _, _⟩ :=
    checker_with_safety_grown_inv (store_default_inv (W := W) defaulted).1 opened
  have shape : stage.en = { base.en with t, locals, local_binders := binders } := by rw [stageEq]
  have stageInv := inv t locals binders (shape ▸ world)
  rw [← shape] at stageInv
  have noFree : ¬ HasFree W d.ty := by
    intro free
    have occurs := hasFree_raw (nodes := termCell stage.en.t.scope) (fun _ _ h => h) free rawAt
    omega
  obtain ⟨_, _, _, _, _, _, τ, u, Δ, _, _, _, _, _, _, typeAt, sortAt⟩ :=
    infer_sort_closed_sound W stageInv noFree inferred
  exact ⟨stage, Δ, τ, u, ul, vl, atEnv, growTerms, growLevels, world, signature ▸ rawAt, typeAt, sortAt⟩

end Layered.Check
