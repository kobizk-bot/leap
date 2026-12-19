import Layered.Check.EnvOKSteps
import Layered.Check.QuotientCalls
import Layered.Check.CheckEq
import Layered.Check.InternName
import Layered.Check.KnownResolutions
import Layered.Check.QuotientPrimitiveFrame
import Layered.Check.PackageContext

/-!
# Declaring a Quotient Primitive Is Sound

An accepted `quotient::declare` installs a safe primitive named after its kind,
with one universe parameter (two for `Quot.lift`), whose type, in the input's term store, is the
canonical quotient signature for its kind over its own name or the resolved family and the names of `Quot.mk` and `Eq`. The
primitives it depends on are installed and safe, and `Eq` is an inductive with the canonical type
whose single constructor has the canonical `Eq.refl` type. The environment invariant holds of the
new environment. Both checkers start from private default stores. The package store is preserved, and in every world matching the signature checker the type infers to a sort.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

private theorem quotient_name_of {x : Str}
    (hx : x = toStr "Quot" ∨ x = toStr "Quot.mk" ∨ x = toStr "Quot.lift" ∨ x = toStr "Quot.ind") :
    builtins.quotient_name x = Result.ok true := by
  unfold builtins.quotient_name
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok]
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- `Checker::new` over a term store and environment, without overlays. -/
private theorem checker_new_fields {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    {cfg : limits.Config} {t : term.Terms} {ev : env.Environment} {s : nbe.Store}
    {params : alloc.vec.Vec U32} {ck : check.Checker}
    (h : check.Checker.new cfg t ev (liveContext mask) s params = Result.ok ck) :
    ck.en.t = t ∧ ck.en.env = ev ∧ ck.en.context = liveContext mask ∧
      KnownOK ev synthetic.Context.LIVE ck.en.known ∧
      nbe.Known.new ev synthetic.Context.LIVE = Result.ok ck.en.known ∧
      ck.en.packed.val = [] ∧ ck.en.extra.val = [] ∧
      ck.en.locals.val = [] ∧ ck.en.s.verdict_known = ck.en.known ∧
      (s.verdict_known = ck.en.known → ck.en.s.native = s.native) ∧
      (s.verdict_known ≠ ck.en.known → ck.en.s.native.contents.entries = []) := by
  unfold check.Checker.new check.Checker.with_safety at h
  obtain ⟨s1, hctx1, h⟩ := bind_eq_ok h
  obtain ⟨en, hen, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨ht, hev, hctx, hkn, hn, hm, hl, _, hKey, hKeep, hClear, _⟩ := engine_new_fields hen
  unfold nbe.Store.new_local_context at hctx1
  iterate 3 obtain ⟨_, _, hctx1⟩ := bind_eq_ok hctx1
  cases Result.ok_injective hctx1
  exact ⟨ht, hev, hctx, knownOK_live hkn, hkn, hn, hm, hl, hKey, hKeep, hClear⟩

/-- The private checker of a quotient primitive starts with no native verdicts. -/
private theorem checker_new_default_native {mask : Option (alloc.sync.Arc synthetic.OpaqueMask)}
    {cfg : limits.Config} {t : term.Terms} {ev : env.Environment}
    {s : nbe.Store} {params : alloc.vec.Vec U32} {ck : check.Checker}
    (hs : nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s)
    (h : check.Checker.new cfg t ev (liveContext mask) s params = Result.ok ck) :
    ck.en.s.native.contents.entries = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, keep, clear⟩ := checker_new_fields h
  by_cases same : s.verdict_known = ck.en.known
  · rw [keep same]
    exact (Layered.Nbe.store_default_spec hs).2.2.1
  · exact clear same

theorem primitive_name_text {kind out : Str}
    (run : quotient.primitive_name kind = .ok (.Ok out)) :
    (kind = toStr "type" ∧ out = toStr "Quot") ∨
    (kind = toStr "ctor" ∧ out = toStr "Quot.mk") ∨
    (kind = toStr "lift" ∧ out = toStr "Quot.lift") ∨
    (kind = toStr "ind" ∧ out = toStr "Quot.ind") := by
  unfold quotient.primitive_name at run
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at run
  by_cases ty : kind = toStr "type"
  · simp only [ty, decide_true, ↓reduceIte] at run
    cases Result.ok_injective run
    exact .inl ⟨ty, rfl⟩
  simp only [ty, decide_false, Bool.false_eq_true, ↓reduceIte] at run
  by_cases ctor : kind = toStr "ctor"
  · simp only [ctor, decide_true, ↓reduceIte] at run
    cases Result.ok_injective run
    exact .inr (.inl ⟨ctor, rfl⟩)
  simp only [ctor, decide_false, Bool.false_eq_true, ↓reduceIte] at run
  by_cases isLift : kind = toStr "lift"
  · simp only [isLift, decide_true, ↓reduceIte] at run
    cases Result.ok_injective run
    exact .inr (.inr (.inl ⟨isLift, rfl⟩))
  simp only [isLift, decide_false, Bool.false_eq_true, ↓reduceIte] at run
  by_cases ind : kind = toStr "ind"
  · simp only [ind, decide_true, ↓reduceIte] at run
    cases Result.ok_injective run
    exact .inr (.inr (.inr ⟨ind, rfl⟩))
  simp only [ind, decide_false, Bool.false_eq_true, ↓reduceIte] at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  cases Result.ok_injective run

/-- The reserved quotient check leaves the term store untouched. -/
theorem builtins_validate_quotient {ctx : synthetic.Context} {t : term.Terms} {ev : env.Environment} {d : env.Decl} {nm : Str}
    {k : String}
    (read : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord ev.names (UScalar.cast .Usize d.name) = .ok nm)
    (spelling : nm = toStr "Quot" ∨ nm = toStr "Quot.mk" ∨ nm = toStr "Quot.lift" ∨ nm = toStr "Quot.ind")
    (kind : d.kind = .Quot k) (safe : d.unsafe_ = false ∧ d.«partial» = false) :
    builtins.validate t ev ctx d = .ok (.Ok (), t) := by
  unfold builtins.validate
  simp only [env.Environment.impl.names, lift, bind_ok, alloc.sync.Arc.as_ref, read,
    quotient_name_of spelling, reserved_shape_quot spelling, safe.1, safe.2, kind, Bool.false_eq_true, ↓reduceIte]

private abbrev QuotVerdict := core.result.Result Unit (error_ast.Error error.Diagnostic)

private theorem primitive_prior_row {inp : parse.Input} {t : term.Terms} {n : U32}
    {rows : U32 → Option env.Decl} {text : String} {msg : Str} {test : Bool}
    (table : EnvRows inp.env rows) (fits : text.toByteArray.size ≤ U32.max)
    (run : (if test then do
        let result ← env.Environment.get inp.env n
        match result with
        | .Ok row =>
          let (copy, same) ←
            match row.kind with
            | .Quot k => do
              let good ← alloc.string.String.Insts.CoreCmpPartialEqStr.eq k (toStr text)
              if good then Result.ok (row, true) else Result.ok (row, false)
            | _ => Result.ok (row, false)
          if same then
            if copy.unsafe_ then do
              let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str msg
              Result.ok (.inr (.Err e, { inp with t }))
            else if copy.«partial» then do
              let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str msg
              Result.ok (.inr (.Err e, { inp with t }))
            else Result.ok (.inl ())
          else do
            let e ← core.convert.IntoFrom.into error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str msg
            Result.ok (.inr (.Err e, { inp with t }))
        | .Err e => Result.ok (.inr (.Err e, { inp with t }))
      else Result.ok (.inl ()) : Result (Sum Unit (QuotVerdict × parse.Input))) = .ok (.inl ())) :
    test = true → ∃ d, rows n = some d ∧ d.kind = .Quot text ∧ d.unsafe_ = false ∧ d.«partial» = false := by
  intro yes
  subst test
  simp only [↓reduceIte] at run
  obtain ⟨result, got, run⟩ := bind_eq_ok run
  cases result with
  | Err _ => cases Result.ok_injective run
  | Ok row =>
    obtain ⟨⟨copy, same⟩, shape, step⟩ := bind_eq_ok run
    change (if same then (if copy.unsafe_ then _ else _) else _) = _ at step
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
    have fields : copy = row ∧ row.kind = .Quot text := by
      cases hk : row.kind <;> simp only [hk] at shape
      all_goals try (cases Result.ok_injective shape)
      rename_i k
      obtain ⟨sameText, cmp, shape⟩ := bind_eq_ok shape
      cases sameText
      · simp only [Bool.false_eq_true, ↓reduceIte] at shape
        cases Result.ok_injective shape
      simp only [↓reduceIte] at shape
      cases Result.ok_injective shape
      unfold alloc.string.String.Insts.CoreCmpPartialEqStr.eq at cmp
      obtain ⟨bytes, encoded, cmp⟩ := bind_eq_ok cmp
      exact ⟨rfl, congrArg env.Kind.Quot ((strOfString_eq_toStr encoded fits).mp
        (of_decide_eq_true (Result.ok_injective cmp)))⟩
    obtain ⟨copyEq, kind⟩ := fields
    rw [copyEq] at step
    simp only [↓reduceIte] at step
    cases safe : row.unsafe_
    case true =>
      simp only [safe, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
    simp only [safe, Bool.false_eq_true, ↓reduceIte] at step
    cases total : row.«partial»
    case true =>
      simp only [total, ↓reduceIte] at step
      obtain ⟨_, _, step⟩ := bind_eq_ok step
      cases Result.ok_injective step
    exact ⟨row, (env_get_rows table _ _).mp got, kind, safe, total⟩

private theorem parts_terms {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    (run : check.Checker.into_parts ck = .ok (t, s)) : t = ck.en.t := by
  unfold check.Checker.into_parts nbe.Engine.into_parts at run
  exact (Prod.mk.inj (Result.ok_injective run)).1.symm

private theorem primitive_vec_index {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α}
    (run : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok x) :
    v.val[i.val]? = some x := by
  rw [alloc.vec.Vec.index_slice_index] at run
  unfold alloc.vec.Vec.index_usize at run
  rw [alloc.vec.Vec.getElem?_Nat_eq] at run
  cases h : v.val[i.val]? with
  | none => rw [h] at run; exact (vis_not_ok run).elim
  | some y => rw [h] at run; cases Result.ok_injective run; rfl

private theorem primitive_term_state {t t' : term.Terms} {l : U32} {p : U32}
    (storeOK : StoreOK t.u.levels t.scope) (wf : LevelArenaWF t.u.levels) (inst : InstOK t)
    (run : t.level (.Param p) = .ok (l, t')) :
    t'.scope = t.scope ∧ StoreOK t'.u.levels t'.scope ∧ LevelArenaWF t'.u.levels ∧ InstOK t' ∧
      ArenaExtends t.u.levels t'.u.levels ∧ arenaCell t'.u.levels l.val = some (.Param p) := by
  obtain ⟨eq, rest⟩ := terms_level_ok storeOK wf inst run
  exact ⟨by rw [eq], rest⟩

private theorem primitive_index_single {ps : alloc.vec.Vec U32} {p : U32}
    (len : ps.val.length = 1)
    (idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) ps 0#usize = .ok p) :
    ps.val = [p] := by
  obtain ⟨x, showPS⟩ := List.length_eq_one_iff.mp len
  have atHead := primitive_vec_index idx
  change ps.val[0]? = some p at atHead
  rw [showPS, List.getElem?_cons_zero] at atHead
  rw [showPS, Option.some.inj atHead]

private theorem primitive_universes {t t₀ t₁ : term.Terms} {u v first : U32} {ps : alloc.vec.Vec U32}
    {count : Usize} {kind : Str}
    (storeOK : StoreOK t.u.levels t.scope) (wf : LevelArenaWF t.u.levels) (inst : InstOK t)
    (cnt : count = if kind = toStr "lift" then 2#usize else 1#usize)
    (idx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) ps 0#usize = .ok first)
    (got : t.level (.Param first) = .ok (u, t₀))
    (rest : (if count = 2#usize then do
        let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) ps 1#usize
        let (l, next) ← t₀.level (.Param p)
        Result.ok (next, l)
      else Result.ok (t₀, 0#u32)) = .ok (t₁, v)) :
    t₁.scope = t.scope ∧ StoreOK t₁.u.levels t₁.scope ∧ LevelArenaWF t₁.u.levels ∧ InstOK t₁ ∧
    ArenaExtends t.u.levels t₁.u.levels ∧
    arenaCell t₁.u.levels u.val = ps.val[0]?.map level_ast.Univ.Param ∧
    (kind = toStr "lift" → arenaCell t₁.u.levels v.val = ps.val[1]?.map level_ast.Univ.Param) := by
  obtain ⟨hs, hOk, hw, hi, hx, hc⟩ := primitive_term_state storeOK wf inst got
  have atFirst := primitive_vec_index idx
  change ps.val[0]? = some first at atFirst
  by_cases liftKind : kind = toStr "lift"
  · simp only [cnt, liftKind, ↓reduceIte] at rest
    obtain ⟨p, readP, rest⟩ := bind_eq_ok rest
    obtain ⟨⟨l, next⟩, gotV, rest⟩ := bind_eq_ok rest
    cases Result.ok_injective rest
    obtain ⟨scopeV, okV, wfV, instV, extV, cellV⟩ := primitive_term_state hOk hw hi gotV
    have atSecond := primitive_vec_index readP
    change ps.val[1]? = some p at atSecond
    exact ⟨scopeV.trans hs, okV, wfV, instV, hx.trans extV,
      by rw [atFirst]; exact extV _ _ hc, fun _ => by rw [atSecond]; exact cellV⟩
  · have one : count = 1#usize := by simp only [cnt, liftKind, ↓reduceIte]
    have no : count ≠ 2#usize := by rw [one]; decide
    simp only [no, ↓reduceIte] at rest
    cases Result.ok_injective rest
    exact ⟨hs, hOk, hw, hi, hx, by rw [atFirst]; exact hc, fun h => (liftKind h).elim⟩

private theorem checked_type_no_free {ck : check.Checker} {W : Layered.Nbe.World} {e : U32}
    (storeOK : StoreOK ck.en.t.u.levels ck.en.t.scope) (overlay : ck.en.packed.val = [])
    (seen : WorldMatches W ck.en) (closed : TermClosed ck.en.t e) : ¬ HasFree W e := by
  obtain ⟨raw, read, zero⟩ := closed
  have present : ∃ cell, termCell ck.en.t.scope e.val = some cell := by
    cases read <;> exact ⟨_, ‹_›⟩
  obtain ⟨cell, atCell⟩ := present
  rw [termCell_eq] at atCell
  cases atPacked : arenaCell ck.en.t.scope.packed e.val with
  | none => simp [atPacked] at atCell
  | some p =>
    have hp : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord ck.en.t.scope.packed
        (UScalar.cast .Usize e) = .ok p :=
      arena_index_of_cell (by rwa [cast_usize_val])
    let vw : nbe.View := ⟨ck.en.t, ck.en.s, ck.en.packed, ck.en.extra, ck.en.decl_meta, ck.en.env, ck.en.known⟩
    have readPacked : nbe.View.impl.packed vw e = .ok p := by
      unfold nbe.View.impl.packed scope_backend.Storage.packed_ref
      simp only [vw, lift, bind_ok]
      have vac : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope_backend.PackedNode)
          ck.en.packed (UScalar.cast .Usize e) = .ok none := by
        change Result.ok (ck.en.packed.val[(UScalar.cast .Usize e).val]?) = _
        rw [overlay]
        rfl
      rw [vac, bind_ok]
      exact hp
    have cached := storeOK.terms.cells e p raw atPacked read
    have inline : inlineFree p < scope_backend.FREE_SAT := by
      by_contra no
      obtain ⟨_, _, val, sat⟩ := cached.freeSat no
      omega
    have hf : scope_backend.PackedNode.has_free p = .ok false := by
      have eq : inlineFree p = 0#u8 := UScalar.eq_of_val_eq ((cached.freeInline inline).trans zero)
      unfold scope_backend.PackedNode.has_free
      simp only [lift, bind_ok]
      change Result.ok (inlineFree p != 0#u8) = _
      rw [eq]
      rfl
    exact seen.packedHasFreeFalse vw e p rfl readPacked hf

#decompose quotient.check_primitive QDecl.split
  afterLets (branch 1 (afterLets (branch 0 (afterLets (branch 0 (afterLets (full))))))) => QDecl.final
  afterLets (branch 1 (afterLets (branch 0 (afterLets (branch 0 (full)))))) => QDecl.rest

/-- A successful primitive check sees safe prerequisite rows in the input table. -/
theorem quotient_primitive_prerequisites {cfg : limits.Config} {inp out : parse.Input} {d : env.Decl} {kind : Str}
    {quot mk : U32} {eq : Option U32} {rows : U32 → Option env.Decl}
    (table : EnvRows inp.env rows)
    (run : quotient.check_primitive cfg inp d kind quot mk eq = .ok (.Ok (), out)) :
    (kind ≠ toStr "type" → ∃ q, rows quot = some q ∧ q.kind = .Quot "type" ∧
      q.unsafe_ = false ∧ q.«partial» = false) ∧
    ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ q, rows mk = some q ∧ q.kind = .Quot "ctor" ∧
      q.unsafe_ = false ∧ q.«partial» = false) := by
  unfold quotient.check_primitive at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨count, _, run⟩ := bind_eq_ok run
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at run
    obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at run
  iterate 2 obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, prim⟩ := bind_eq_ok run
  obtain ⟨isMember, memberTest, prim⟩ := bind_eq_ok prim
  obtain ⟨familyGate, familyRun, prim⟩ := bind_eq_ok prim
  have requiredQ : kind ≠ toStr "type" → ∃ q, rows quot = some q ∧ q.kind = .Quot "type" ∧
      q.unsafe_ = false ∧ q.«partial» = false := by
    cases familyGate with
    | inr rejected =>
      cases Result.ok_injective prim
      unwind familyRun
      all_goals cases Result.ok_injective familyRun
    | inl value =>
      cases value
      intro notType
      have yes : isMember = true := by
        simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
          Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok, notType, decide_false] at memberTest
        exact (Result.ok_injective memberTest).symm
      exact primitive_prior_row (inp := inp) (msg := toStr "quotient package requires the primitive Quot type") table (lit_fits "type" (by decide)) familyRun yes
  cases familyGate with
  | inr rejected =>
    cases Result.ok_injective prim
    unwind familyRun
    all_goals cases Result.ok_injective familyRun
  | inl _ =>
  obtain ⟨liftAgain, liftAgainTest, prim⟩ := bind_eq_ok prim
  obtain ⟨isElim, elimTest, prim⟩ := bind_eq_ok prim
  obtain ⟨mkGate, mkRun, prim⟩ := bind_eq_ok prim
  have requiredMk : (kind = toStr "lift" ∨ kind = toStr "ind") →
      ∃ q, rows mk = some q ∧ q.kind = .Quot "ctor" ∧ q.unsafe_ = false ∧ q.«partial» = false := by
    cases mkGate with
    | inr rejected =>
      cases Result.ok_injective prim
      unwind mkRun
      all_goals cases Result.ok_injective mkRun
    | inl value =>
      cases value
      intro asElim
      have yes : isElim = true := by
        rw [str_eq_ok liftAgainTest] at elimTest
        rcases asElim with rfl | rfl
        · simp only [decide_true, ↓reduceIte] at elimTest
          exact (Result.ok_injective elimTest).symm
        · by_cases eq : toStr "ind" = toStr "lift"
          · simp only [eq, decide_true, ↓reduceIte] at elimTest
            exact (Result.ok_injective elimTest).symm
          · simp only [eq, decide_false, Bool.false_eq_true, ↓reduceIte,
              Str.Insts.CoreCmpPartialEqStr.eq, decide_true, bind_ok] at elimTest
            exact (Result.ok_injective elimTest).symm
      exact primitive_prior_row (inp := inp) (msg := toStr "quotient eliminators require the primitive Quot.mk constructor") table (lit_fits "ctor" (by decide)) mkRun yes
  exact ⟨requiredQ, requiredMk⟩

private theorem quotient_declare_eq_finish {cfg : limits.Config}
    {inp : parse.Input}
    {inp' : parse.Input}
    {d : env.Decl}
    {kind : Str}
    {rows : U32 → Option env.Decl}
    (hlw : LevelArenaWF inp.t.u.levels)
    {quot : U32}
    {mk : U32}
    {eq : U32}
    {eA : env.Environment}
    {eB : env.Environment}
    {e3 : env.Environment}
    {checked : parse.Input}
    (family : kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env ∨ kind ≠ toStr "type" ∧ inp.env.name (toStr "Quot") = .ok (quot, eA))
    (nameMk : eA.name (toStr "Quot.mk") = .ok (mk, eB))
    (nameEq : eB.name (toStr "Eq") = .ok (eq, e3))
    (qname : kind = toStr "type" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot") ∨
      kind = toStr "ctor" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.mk") ∨
        kind = toStr "lift" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.lift") ∨
          kind = toStr "ind" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.ind"))
    (startEnv : EnvOK inp.t eA synthetic.Context.LIVE rows ∧ DeclsKept inp.env eA ∧ NamesGrow inp.env eA ∧ NamesKeep inp.env eA)
    (hE3 : EnvOK inp.t e3 synthetic.Context.LIVE rows)
    (requiredQ : kind ≠ toStr "type" → ∃ q, rows quot = some q ∧ q.kind = env.Kind.Quot "type" ∧ q.unsafe_ = false ∧ q.«partial» = false)
    (requiredMk : kind = toStr "lift" ∨ kind = toStr "ind" →
      ∃ q, rows mk = some q ∧ q.kind = env.Kind.Quot "ctor" ∧ q.unsafe_ = false ∧ q.«partial» = false)
    (keeps : NamesKeep inp.env e3)
    (safe : d.unsafe_ = false ∧ d.«partial» = false)
    (absent : rows d.name = none)
    (namesOut : inp'.env.names = e3.names)
    (mapOut : inp'.env.name_map = e3.name_map)
    (keysOut : inp'.env.name_keys = e3.name_keys)
    (package : inp'.package_verdicts = inp.package_verdicts)
    (termsOut : inp'.t = checked.t)
    (closed : TermClosed inp.t d.ty)
    (hEOut : EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)))
    (len : d.params.val.length = if kind = toStr "lift" then 2 else 1)
    {p : U32}
    (readP : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) d.params 0#usize = .ok p)
    {u : U32}
    {t₁ : term.Terms}
    {v : UScalar UScalarTy.U32}
    (scope₁ : t₁.scope = inp.t.scope)
    (store₁ : StoreOK t₁.u.levels t₁.scope)
    (wf₁ : LevelArenaWF t₁.u.levels)
    (inst₁ : InstOK t₁)
    (levels₁ : ArenaExtends inp.t.u.levels t₁.u.levels)
    (levelU : arenaCell t₁.u.levels (u.val) = Option.map level_ast.Univ.Param d.params.val[0]?)
    (levelV : kind = toStr "lift" → arenaCell t₁.u.levels v.val = Option.map level_ast.Univ.Param d.params.val[1]?)
    {eqGate : term.Terms × Option U32 ⊕ core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input}
    (cont : QDecl.final cfg
        { inp with env := e3 }
        d kind quot mk u v eqGate =
      .ok (core.result.Result.Ok (), checked))
    (rejects : ∀ {err : error_ast.Error error.Diagnostic} {out : parse.Input},
      eqGate = Sum.inr (core.result.Result.Err err, out) → False)
    {info : env.Decl}
    (eqGet : e3.get eq = .ok (core.result.Result.Ok info))
    {np : Usize}
    {ni : Usize}
    {ctors : alloc.vec.Vec U32}
    {recursive : Bool}
    {reflexive : Bool}
    {nst : Usize}
    {all : alloc.vec.Vec U32}
    {res : U32}
    {idx : U32}
    (infoKind : info.kind = env.Kind.Inductive np ni ctors recursive reflexive nst all res idx)
    (nParams : np.val = 2)
    (nIndices : ni.val = 1)
    (badParams : ¬(info.params.len != 1#usize) = true)
    (badCtors : ¬(ctors.len != 1#usize) = true)
    {ctorKey : U32}
    (ctorIndex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) ctors 0#usize = .ok ctorKey)
    {constructor : env.Decl}
    (ctorGet : e3.get ctorKey = .ok (core.result.Result.Ok constructor))
    (next : (do
        let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) info.params 0#usize
        let (eu, t2) ← t₁.level (level_ast.Univ.Param i7)
        let (t3, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault t2
        let s4 ← nbe.Store.Insts.CoreDefaultDefault.default
        let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 info.params
        let eqcheck ← check.Checker.new cfg t3 e3 (liveContext inp.views.current_opaque) s4 v1
        let (r2, eqcheck1) ← quotient.check_eq eqcheck eq eu info constructor
        let (t4, _) ← eqcheck1.into_parts
        match r2 with
          | core.result.Result.Ok _ => .ok (Sum.inl (t4, some eq))
          | core.result.Result.Err _ =>
            «ok»
              (Sum.inr
                (r2,
                  { inp with t := t4, env := e3 }))) =
      .ok eqGate) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      inp'.package_verdicts = inp.package_verdicts ∧ ck6.en.s.native.contents.entries = [] ∧
      ((kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env) ∨
       (kind ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kind = toStr "type" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot")) ∨
       (kind = toStr "ctor" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.mk")) ∨
       (kind = toStr "lift" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.lift")) ∨
       (kind = toStr "ind" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.ind"))) ∧
      d.params.val.length = (if kind = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param ∧
      (kind = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (termCell inp.t.scope) d.ty (quotSigRaw kind quot mk eq u v) ∧
      (kind ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (termCell inp.t.scope) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (termCell inp.t.scope) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
      rows d.name = none ∧ inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
        inp'.env.name_keys = e3.name_keys ∧
        DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
        EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
        ck6.en.env = e3 ∧ ck6.en.context = liveContext inp.views.current_opaque ∧
        StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
        NodeOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
        TermArenasExtend inp.t.scope ck6.en.t.scope ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
        ∀ (W : World), WorldMatches W ck6.en →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = 0 ∧ Δ0.params = d.params.val ∧
          Δ0.unsafe_ = false ∧ Δ0.partial_ = false ∧
          Derives W Δ0 (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u')) := by
  obtain ⟨ep, paramIndex, next⟩ := bind_eq_ok next
  obtain ⟨⟨eu, t₂⟩, levelEq, next⟩ := bind_eq_ok next
  obtain ⟨⟨tArg, _⟩, takeEq, next⟩ := bind_eq_ok next
  obtain ⟨stEq, defaultEq, next⟩ := bind_eq_ok next
  obtain ⟨psEq, cloneEq, next⟩ := bind_eq_ok next
  obtain ⟨eqck, openEq, next⟩ := bind_eq_ok next
  obtain ⟨⟨verdictEq, eqDone⟩, eqCheck, next⟩ := bind_eq_ok next
  obtain ⟨⟨t₄, _⟩, eqParts, next⟩ := bind_eq_ok next
  cases verdictEq with
  | Err err => exact (rejects (Result.ok_injective next).symm).elim
  | Ok good =>
  cases good
  have gate : eqGate = .inl (t₄, some eq) := (Result.ok_injective next).symm
  rw [gate] at cont
  unfold QDecl.final at cont
  simp only [input_live_context, bind_ok] at cont
  change (do
    let (t5, _) ← core.mem.take term.Terms.Insts.CoreDefaultDefault t₄
    let st ← nbe.Store.Insts.CoreDefaultDefault.default
    let ps ← alloc.vec.CloneVec.clone core.clone.CloneU32 d.params
    let ck ← check.Checker.new cfg t5 e3 (liveContext inp.views.current_opaque) st ps
    let eqKey ← lift (core.option.Option.unwrap_or (some eq) 0#u32)
    let (verdict, checked) ← quotient.check_quotient_type ck d kind quot mk eqKey u v
    let (t6, _) ← check.Checker.into_parts checked
    Result.ok (verdict, {{inp with env := e3} with t := t6})) = .ok (.Ok (), checked) at cont
  simp only [lift] at cont
  obtain ⟨⟨t5, _⟩, take, cont⟩ := bind_eq_ok cont
  obtain ⟨st, defaulted, cont⟩ := bind_eq_ok cont
  obtain ⟨ps, clone, cont⟩ := bind_eq_ok cont
  obtain ⟨ck, opened, cont⟩ := bind_eq_ok cont
  simp only [bind_tc_ok] at cont
  obtain ⟨⟨verdict, fin⟩, checkTy, cont⟩ := bind_eq_ok cont
  obtain ⟨⟨t6, _⟩, parts, cont⟩ := bind_eq_ok cont
  obtain ⟨rfl, eqOut⟩ := Prod.mk.inj (Result.ok_injective cont)
  have initialEq := take_terms takeEq
  have initial := take_terms take
  subst tArg t5
  obtain ⟨scope₂, store₂, wf₂, inst₂, levels₂, levelParam⟩ := primitive_term_state store₁ wf₁ inst₁ levelEq
  have lookupEq := (env_get_rows hE3.table _ _).mp eqGet
  have lookupCtor := (env_get_rows hE3.table _ _).mp ctorGet
  obtain ⟨rawEq, readEq, closedEq⟩ := hE3.tyClosed _ _ lookupEq
  obtain ⟨rawCtor, readCtor, closedCtor⟩ := hE3.tyClosed _ _ lookupCtor
  obtain ⟨eqStart, _, _, _, _, _, _, _, _⟩ := checker_new_fields openEq
  have startScope : eqck.en.t.scope = inp.t.scope := by rw [eqStart, scope₂, scope₁]
  have paramEval : LvlEval (arenaCell eqck.en.t.u.levels) eu (.param ep) := by
    rw [eqStart]
    exact .param levelParam
  obtain ⟨rawEqType, reflType, _, eqNodes, eqLevels, eqStore, eqWF, eqInst⟩ :=
    check_eq_sound (eqStart ▸ store₂) (eqStart ▸ wf₂) (eqStart ▸ inst₂)
      (startScope ▸ readEq) (startScope ▸ readCtor) paramEval eqCheck
  have eqTerms := parts_terms eqParts
  subst t₄
  obtain ⟨started, evEq, ctxEq, knownOK, known, packEmpty, extraEmpty, _, _, _, _⟩ := checker_new_fields opened
  obtain ⟨rawTy, readTy, closedTy⟩ := closed
  have nodesStart : TermArenasExtend inp.t.scope ck.en.t.scope := by rw [started, ← startScope]; exact eqNodes
  obtain ⟨signature, ck6, sort, grew, localNonempty, nodes, scopeOnly, store6, read6, inf⟩ :=
    check_quotient_type_sig (started ▸ eqStore) (readTy.mono nodesStart.cells) checkTy
  have levelsStart : ArenaExtends inp.t.u.levels ck.en.t.u.levels := by
    rw [started]
    exact levels₁.trans (levels₂.trans (eqStart ▸ eqLevels))
  have lu : arenaCell ck.en.t.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param := by
    rw [started]
    cases h0 : d.params.val[0]? with
    | none =>
      have find := primitive_vec_index readP
      change d.params.val[0]? = some p at find
      rw [h0] at find
      cases find
    | some p0 =>
      exact eqLevels _ _ (by rw [eqStart]; exact levels₂ _ _ (by simpa only [h0, Option.map_some] using levelU))
  have lv (lift : kind = toStr "lift") : arenaCell ck.en.t.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param := by
    rw [started]
    obtain ⟨p, atV⟩ : ∃ p, d.params.val[1]? = some p := by
      rw [List.getElem?_eq_getElem (by simp [len, lift])]
      exact ⟨_, rfl⟩
    rw [atV]
    exact eqLevels _ _ (by rw [eqStart]; exact levels₂ _ _ (by simpa only [atV, Option.map_some] using levelV lift))
  have param := primitive_index_single (by simpa using badParams) paramIndex
  have ctorsOne := primitive_index_single (by simpa using badCtors) ctorIndex
  have eU : arenaCell ck.en.t.u.levels eu.val = info.params.val[0]?.map level_ast.Univ.Param := by
    rw [param, started]
    exact eqLevels _ _ (by rw [eqStart]; exact levelParam)
  have liftedLevels : ck6.en.t.u = ck.en.t.u := scopeOnly.u
  have nodes6 := nodesStart.trans nodes
  have levels6 : ArenaExtends inp.t.u.levels ck6.en.t.u.levels := by rw [liftedLevels]; exact levelsStart
  have wf6 : LevelArenaWF ck6.en.t.u.levels := by rw [liftedLevels, started]; exact eqWF
  have instStart : InstOK ck.en.t := by rw [started]; exact eqInst
  have inst6 := instStart.scope_grow scopeOnly nodes
  have flags : RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) constructor.params.val
      (info.params.val.map Lvl.param)) rawCtor (eqReflRaw eq eu) := by
    rw [liftedLevels, started, param]
    exact reflType
  obtain ⟨t6Start, locals6, binders6, _, def6, _⟩ := grew
  have defs6 := congrArg check.Checker.en def6
  change ck6.en = { ck.en with t := t6Start, locals := locals6, local_binders := binders6 } at defs6
  have sameEnv : ck6.en.env = e3 := by rw [defs6]; exact evEq
  have sameCtx : ck6.en.context = liveContext inp.views.current_opaque := by rw [defs6]; exact ctxEq
  have sameKnown : ck6.en.known = ck.en.known := by rw [defs6]
  have pack6 : ck6.en.packed.val = [] := by rw [defs6]; exact packEmpty
  have extra6 : ck6.en.extra.val = [] := by rw [defs6]; exact extraEmpty
  have overlay : NodeOverlayOK ck6.en := by
    constructor <;> intro i x hc <;> simp [pack6, extra6] at hc
  have native0 := checker_new_default_native defaulted opened
  have noNative : ck6.en.s.native.contents.entries = [] := by rw [defs6]; exact native0
  refine ⟨quot, mk, eq, u, v, eA, eB, e3, ck6, package, noNative, family, nameMk, nameEq, qname,
    len, liftedLevels.symm ▸ lu, (fun lift => liftedLevels.symm ▸ lv lift), signature ▸ readTy, requiredQ, requiredMk,
    ⟨info, constructor, ctorKey, eu, rawCtor, lookupEq, ⟨np, ni, ctors, recursive, reflexive, nst,
      all, res, idx, infoKind, nParams, nIndices, ctorsOne⟩, by simpa using badParams, lookupCtor,
      liftedLevels.symm ▸ eU, rawEqType ▸ readEq, readCtor, flags⟩, safe.1, safe.2, hEOut,
    absent, namesOut, mapOut, keysOut, (startEnv.2.1.trans (name_kept nameMk)).trans (name_kept nameEq),
    (startEnv.2.2.1.trans (name_grow nameMk)).trans (name_grow nameEq), keeps,
    hE3.grow nodes6 hlw.mem wf6.mem levels6, sameKnown.symm ▸ knownOK, sameKnown.symm ▸ known,
    sameEnv, sameCtx, store6, wf6, overlay, localNonempty, nodes6, levels6, ?_⟩
  intro W agrees
  have initialInv := (store_default_inv (W := W) (env := e3) defaulted).1
  obtain ⟨_, Δ, inv, _, _, depth, psEq, unsafety, partial_, _, _⟩ :=
    checker_with_safety_grown_inv (cfg := cfg) initialInv opened
  have closed6 : TermClosed ck6.en.t d.ty := ⟨rawTy, read6, closedTy⟩
  have noFree := checked_type_no_free store6 pack6 agrees closed6
  have grownMatch : WorldMatches W { ck.en with t := t6Start, locals := locals6, local_binders := binders6 } := by
    rw [← defs6]
    exact agrees
  have inv6 := inv t6Start locals6 binders6 grownMatch
  rw [← defs6] at inv6
  obtain ⟨_, en1, after, hp, ls, finEq, τ, u', Δ0, locals0, depth0, params0, _, unsafe0, partial0, dInfer, dWhnf⟩ :=
    infer_sort_closed_sound W inv6 noFree inf
  have ls' : LevelSteps ck6.en.t after := by rw [hp.sameT] at ls; exact ls
  obtain ⟨scopeOut, okOut, wfOut, instOut, levelOut⟩ := ls'.ok store6 wf6 inst6
  have tAfter : t6 = after := (parts_terms parts).trans (congrArg (fun c : check.Checker => c.en.t) finEq)
  have finalTerm : inp'.t = after := by rw [termsOut, ← eqOut]; exact tAfter
  have nodesOut : TermArenasExtend inp.t.scope inp'.t.scope := by rw [finalTerm, scopeOut]; exact nodes6
  have cloned : ps.val = d.params.val := by
    rw [vec_clone_ok (inst := core.clone.CloneU32) (fun _ => rfl) d.params] at clone
    cases Result.ok_injective clone
    rfl
  exact ⟨⟨hEOut.grow nodesOut hlw.mem (finalTerm.symm ▸ wfOut.mem) (finalTerm.symm ▸ levels6.trans levelOut),
    finalTerm.symm ▸ okOut, finalTerm.symm ▸ wfOut, finalTerm.symm ▸ instOut, nodesOut,
    finalTerm.symm ▸ levels6.trans levelOut, finalTerm.symm ▸ levelOut⟩,
    τ, u', Δ0, locals0, depth0.trans depth, params0.trans (psEq.trans cloned), unsafe0.trans unsafety,
    partial0.trans partial_, dInfer, dWhnf⟩

private theorem quotient_declare_eq_tail {cfg : limits.Config}
    {inp : parse.Input}
    {inp' : parse.Input}
    {d : env.Decl}
    {kind : Str}
    {rows : U32 → Option env.Decl}
    (hlw : LevelArenaWF inp.t.u.levels)
    {quot : U32}
    {mk : U32}
    {eq : U32}
    {eA : env.Environment}
    {eB : env.Environment}
    {e3 : env.Environment}
    {checked : parse.Input}
    (family : kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env ∨ kind ≠ toStr "type" ∧ inp.env.name (toStr "Quot") = .ok (quot, eA))
    (nameMk : eA.name (toStr "Quot.mk") = .ok (mk, eB))
    (nameEq : eB.name (toStr "Eq") = .ok (eq, e3))
    (qname : kind = toStr "type" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot") ∨
      kind = toStr "ctor" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.mk") ∨
        kind = toStr "lift" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.lift") ∨
          kind = toStr "ind" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.ind"))
    (startEnv : EnvOK inp.t eA synthetic.Context.LIVE rows ∧ DeclsKept inp.env eA ∧ NamesGrow inp.env eA ∧ NamesKeep inp.env eA)
    (hE3 : EnvOK inp.t e3 synthetic.Context.LIVE rows)
    (requiredQ : kind ≠ toStr "type" → ∃ q, rows quot = some q ∧ q.kind = env.Kind.Quot "type" ∧ q.unsafe_ = false ∧ q.«partial» = false)
    (requiredMk : kind = toStr "lift" ∨ kind = toStr "ind" →
      ∃ q, rows mk = some q ∧ q.kind = env.Kind.Quot "ctor" ∧ q.unsafe_ = false ∧ q.«partial» = false)
    (keeps : NamesKeep inp.env e3)
    (safe : d.unsafe_ = false ∧ d.«partial» = false)
    (absent : rows d.name = none)
    (namesOut : inp'.env.names = e3.names)
    (mapOut : inp'.env.name_map = e3.name_map)
    (keysOut : inp'.env.name_keys = e3.name_keys)
    (package : inp'.package_verdicts = inp.package_verdicts)
    (termsOut : inp'.t = checked.t)
    (closed : TermClosed inp.t d.ty)
    (hEOut : EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)))
    (len : d.params.val.length = if kind = toStr "lift" then 2 else 1)
    {p : U32}
    (readP : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) d.params 0#usize = .ok p)
    {u : U32}
    {t₁ : term.Terms}
    {v : UScalar UScalarTy.U32}
    (scope₁ : t₁.scope = inp.t.scope)
    (store₁ : StoreOK t₁.u.levels t₁.scope)
    (wf₁ : LevelArenaWF t₁.u.levels)
    (inst₁ : InstOK t₁)
    (levels₁ : ArenaExtends inp.t.u.levels t₁.u.levels)
    (levelU : arenaCell t₁.u.levels (u.val) = Option.map level_ast.Univ.Param d.params.val[0]?)
    (levelV : kind = toStr "lift" → arenaCell t₁.u.levels v.val = Option.map level_ast.Univ.Param d.params.val[1]?)
    (prim : QDecl.rest cfg
        { inp with env := e3 }
        d kind quot mk (some eq) u t₁ v =
      .ok (core.result.Result.Ok (), checked)) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      inp'.package_verdicts = inp.package_verdicts ∧ ck6.en.s.native.contents.entries = [] ∧
      ((kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env) ∨
       (kind ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kind = toStr "type" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot")) ∨
       (kind = toStr "ctor" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.mk")) ∨
       (kind = toStr "lift" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.lift")) ∨
       (kind = toStr "ind" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.ind"))) ∧
      d.params.val.length = (if kind = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param ∧
      (kind = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (termCell inp.t.scope) d.ty (quotSigRaw kind quot mk eq u v) ∧
      (kind ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (termCell inp.t.scope) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (termCell inp.t.scope) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
      rows d.name = none ∧ inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
        inp'.env.name_keys = e3.name_keys ∧
        DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
        EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
        ck6.en.env = e3 ∧ ck6.en.context = liveContext inp.views.current_opaque ∧
        StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
        NodeOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
        TermArenasExtend inp.t.scope ck6.en.t.scope ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
        ∀ (W : World), WorldMatches W ck6.en →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = 0 ∧ Δ0.params = d.params.val ∧
          Δ0.unsafe_ = false ∧ Δ0.partial_ = false ∧
          Derives W Δ0 (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u')) := by
  unfold QDecl.rest at prim
  obtain ⟨eqGate, eqRun, cont⟩ := bind_eq_ok prim
  clear prim
  have rejects {err : error_ast.Error error.Diagnostic} {out : parse.Input} (bad : eqGate = .inr (.Err err, out)) : False := by
    rw [bad] at cont
    cases (Prod.mk.inj (Result.ok_injective cont)).1
  dsimp only at eqRun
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
  by_cases badFamily : wrongFamily = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true badFamily)] at eqRun
    obtain ⟨_, _, fail⟩ := bind_eq_ok eqRun
    exact (rejects (Result.ok_injective fail).symm).elim
  rw [ite_eq_right_of_eq_false _ _ (eq_false badFamily)] at eqRun
  by_cases badNest : (nst != 0#usize) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true badNest)] at eqRun
    obtain ⟨_, _, fail⟩ := bind_eq_ok eqRun
    exact (rejects (Result.ok_injective fail).symm).elim
  rw [ite_eq_right_of_eq_false _ _ (eq_false badNest)] at eqRun
  by_cases badParams : (alloc.vec.Vec.len info.params != 1#usize) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true badParams)] at eqRun
    obtain ⟨_, _, fail⟩ := bind_eq_ok eqRun
    exact (rejects (Result.ok_injective fail).symm).elim
  rw [ite_eq_right_of_eq_false _ _ (eq_false badParams)] at eqRun
  by_cases badCtors : (alloc.vec.Vec.len ctors != 1#usize) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true badCtors)] at eqRun
    obtain ⟨_, _, fail⟩ := bind_eq_ok eqRun
    exact (rejects (Result.ok_injective fail).symm).elim
  rw [ite_eq_right_of_eq_false _ _ (eq_false badCtors)] at eqRun
  obtain ⟨ctorKey, ctorIndex, eqRun⟩ := bind_eq_ok eqRun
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
  by_cases unsafeEq : info.unsafe_ = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true unsafeEq)] at next
    obtain ⟨_, _, fail⟩ := bind_eq_ok next
    exact (rejects (Result.ok_injective fail).symm).elim
  rw [ite_eq_right_of_eq_false _ _ (eq_false unsafeEq)] at next
  by_cases partialEq : info.«partial» = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true partialEq)] at next
    obtain ⟨_, _, fail⟩ := bind_eq_ok next
    exact (rejects (Result.ok_injective fail).symm).elim
  rw [ite_eq_right_of_eq_false _ _ (eq_false partialEq)] at next
  by_cases unsafeCtor : constructor.unsafe_ = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true unsafeCtor)] at next
    obtain ⟨_, _, fail⟩ := bind_eq_ok next
    exact (rejects (Result.ok_injective fail).symm).elim
  rw [ite_eq_right_of_eq_false _ _ (eq_false unsafeCtor)] at next
  by_cases partialCtor : constructor.«partial» = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true partialCtor)] at next
    obtain ⟨_, _, fail⟩ := bind_eq_ok next
    exact (rejects (Result.ok_injective fail).symm).elim
  rw [ite_eq_right_of_eq_false _ _ (eq_false partialCtor)] at next
  simp only [input_live_context, bind_ok] at next
  exact quotient_declare_eq_finish hlw family nameMk nameEq qname startEnv hE3 requiredQ requiredMk
    keeps safe absent namesOut mapOut keysOut package termsOut closed hEOut len readP scope₁ store₁
    wf₁ inst₁ levels₁ levelU levelV cont rejects eqGet infoKind nParams nIndices badParams badCtors
    ctorIndex ctorGet next

private theorem quotient_declare_primitive_tail {cfg : limits.Config}
    {inp : parse.Input}
    {inp' : parse.Input}
    {d : env.Decl}
    {kind : Str}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    {quot : U32}
    {mk : U32}
    {eq : U32}
    {eA : env.Environment}
    {eB : env.Environment}
    {e3 : env.Environment}
    {checked : parse.Input}
    (family : kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env ∨ kind ≠ toStr "type" ∧ inp.env.name (toStr "Quot") = .ok (quot, eA))
    (nameMk : eA.name (toStr "Quot.mk") = .ok (mk, eB))
    (nameEq : eB.name (toStr "Eq") = .ok (eq, e3))
    (primitive : quotient.check_primitive cfg
        { inp with env := e3 }
        d kind quot mk (some eq) =
      .ok (core.result.Result.Ok (), checked))
    (qname : kind = toStr "type" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot") ∨
      kind = toStr "ctor" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.mk") ∨
        kind = toStr "lift" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.lift") ∨
          kind = toStr "ind" ∧ arenaCell inp.env.names (d.name.val) = some (toStr "Quot.ind"))
    (startEnv : EnvOK inp.t eA synthetic.Context.LIVE rows ∧ DeclsKept inp.env eA ∧ NamesGrow inp.env eA ∧ NamesKeep inp.env eA)
    (hE3 : EnvOK inp.t e3 synthetic.Context.LIVE rows)
    (requiredQ : kind ≠ toStr "type" → ∃ q, rows quot = some q ∧ q.kind = env.Kind.Quot "type" ∧ q.unsafe_ = false ∧ q.«partial» = false)
    (requiredMk : kind = toStr "lift" ∨ kind = toStr "ind" →
      ∃ q, rows mk = some q ∧ q.kind = env.Kind.Quot "ctor" ∧ q.unsafe_ = false ∧ q.«partial» = false)
    (keeps : NamesKeep inp.env e3)
    (safe : d.unsafe_ = false ∧ d.«partial» = false)
    (absent : rows d.name = none)
    (namesOut : inp'.env.names = e3.names)
    (mapOut : inp'.env.name_map = e3.name_map)
    (keysOut : inp'.env.name_keys = e3.name_keys)
    (package : inp'.package_verdicts = inp.package_verdicts)
    (termsOut : inp'.t = checked.t)
    (closed : TermClosed inp.t d.ty)
    (hEOut : EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d))) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      inp'.package_verdicts = inp.package_verdicts ∧ ck6.en.s.native.contents.entries = [] ∧
      ((kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env) ∨
       (kind ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kind = toStr "type" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot")) ∨
       (kind = toStr "ctor" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.mk")) ∨
       (kind = toStr "lift" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.lift")) ∨
       (kind = toStr "ind" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.ind"))) ∧
      d.params.val.length = (if kind = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param ∧
      (kind = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (termCell inp.t.scope) d.ty (quotSigRaw kind quot mk eq u v) ∧
      (kind ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (termCell inp.t.scope) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (termCell inp.t.scope) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
      rows d.name = none ∧ inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
        inp'.env.name_keys = e3.name_keys ∧
        DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
        EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
        ck6.en.env = e3 ∧ ck6.en.context = liveContext inp.views.current_opaque ∧
        StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
        NodeOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
        TermArenasExtend inp.t.scope ck6.en.t.scope ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
        ∀ (W : World), WorldMatches W ck6.en →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = 0 ∧ Δ0.params = d.params.val ∧
          Δ0.unsafe_ = false ∧ Δ0.partial_ = false ∧
          Derives W Δ0 (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u')) := by
  rw [QDecl.split] at primitive
  obtain ⟨isLift, liftTest, prim⟩ := bind_eq_ok primitive
  obtain ⟨count, countTest, prim⟩ := bind_eq_ok prim
  have liftCase := str_eq_ok liftTest
  have arity : count = if kind = toStr "lift" then 2#usize else 1#usize := by
    rw [liftCase] at countTest
    by_cases atLift : kind = toStr "lift"
    · simp only [atLift, decide_true, ↓reduceIte] at countTest ⊢
      exact (Result.ok_injective countTest).symm
    · simp only [atLift, decide_false, Bool.false_eq_true, ↓reduceIte] at countTest ⊢
      exact (Result.ok_injective countTest).symm
  by_cases wrong : (alloc.vec.Vec.len d.params != count) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true wrong)] at prim
    obtain ⟨_, _, prim⟩ := bind_eq_ok prim
    cases (Prod.mk.inj (Result.ok_injective prim)).1
  rw [ite_eq_right_of_eq_false _ _ (eq_false wrong)] at prim
  have len : d.params.val.length = (if kind = toStr "lift" then 2 else 1) := by
    have rawLen : d.params.val.length = count.val := by simpa using wrong
    rw [rawLen, arity]
    split <;> rfl
  obtain ⟨p, readP, prim⟩ := bind_eq_ok prim
  obtain ⟨⟨u, t₀⟩, levelP, prim⟩ := bind_eq_ok prim
  obtain ⟨⟨t₁, v⟩, rest, prim⟩ := bind_eq_ok prim
  obtain ⟨scope₁, store₁, wf₁, inst₁, levels₁, levelU, levelV⟩ :=
    primitive_universes hok hlw hinst arity readP levelP rest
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
  dsimp only at prim
  exact quotient_declare_eq_tail hlw family nameMk nameEq qname startEnv hE3 requiredQ requiredMk
    keeps safe absent namesOut mapOut keysOut package termsOut closed hEOut len readP scope₁
    store₁ wf₁ inst₁ levels₁ levelU levelV prim

theorem quotient_declare_sound {cfg : limits.Config} {inp inp' : parse.Input} {d : env.Decl} {kind : Str} {k : String}
    {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hE : EnvOK inp.t inp.env synthetic.Context.LIVE rows) (hk : d.kind = .Quot k)
    (hks : ∃ x, StdModel.strOfString k = Result.ok x)
    (hroot : inp.root = false)
    (h : quotientDeclareAt cfg inp d kind = Result.ok (.Ok (), inp')) :
    ∃ (quot mk eq u v : U32) (eA eB e3 : env.Environment) (ck6 : check.Checker),
      inp'.package_verdicts = inp.package_verdicts ∧ ck6.en.s.native.contents.entries = [] ∧
      ((kind = toStr "type" ∧ quot = d.name ∧ eA = inp.env) ∨
       (kind ≠ toStr "type" ∧ env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA))) ∧
      env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
      env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3) ∧
      ((kind = toStr "type" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot")) ∨
       (kind = toStr "ctor" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.mk")) ∨
       (kind = toStr "lift" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.lift")) ∨
       (kind = toStr "ind" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.ind"))) ∧
      d.params.val.length = (if kind = toStr "lift" then 2 else 1) ∧
      arenaCell ck6.en.t.u.levels u.val = d.params.val[0]?.map level_ast.Univ.Param ∧
      (kind = toStr "lift" → arenaCell ck6.en.t.u.levels v.val = d.params.val[1]?.map level_ast.Univ.Param) ∧
      RawTermDenotes (termCell inp.t.scope) d.ty (quotSigRaw kind quot mk eq u v) ∧
      (kind ≠ toStr "type" → ∃ dq, rows quot = some dq ∧ dq.kind = .Quot "type" ∧ dq.unsafe_ = false ∧
        dq.«partial» = false) ∧
      ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, rows mk = some dm ∧ dm.kind = .Quot "ctor" ∧
        dm.unsafe_ = false ∧ dm.«partial» = false) ∧
      (∃ (eqi eqc : env.Decl) (c eu : U32) (TC : RawTerm),
        rows eq = some eqi ∧
        (∃ np ni ctors rc rf ns al rs ix, eqi.kind = .Inductive np ni ctors rc rf ns al rs ix ∧
          np.val = 2 ∧ ni.val = 1 ∧ ctors.val = [c]) ∧
        eqi.params.val.length = 1 ∧ rows c = some eqc ∧
        arenaCell ck6.en.t.u.levels eu.val = eqi.params.val[0]?.map level_ast.Univ.Param ∧
        RawTermDenotes (termCell inp.t.scope) eqi.ty (eqTypeRaw eu) ∧
        RawTermDenotes (termCell inp.t.scope) eqc.ty TC ∧
        RawLvlMap (LevelSubst (arenaCell ck6.en.t.u.levels) eqc.params.val (eqi.params.val.map Lvl.param)) TC
          (eqReflRaw eq eu)) ∧
      d.unsafe_ = false ∧ d.«partial» = false ∧
      EnvOK inp.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
      rows d.name = none ∧ inp'.env.names = e3.names ∧ inp'.env.name_map = e3.name_map ∧
        inp'.env.name_keys = e3.name_keys ∧
        DeclsKept inp.env e3 ∧ NamesGrow inp.env e3 ∧ NamesKeep inp.env e3 ∧
        EnvOK ck6.en.t e3 synthetic.Context.LIVE rows ∧ KnownOK e3 synthetic.Context.LIVE ck6.en.known ∧
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known ∧
        ck6.en.env = e3 ∧ ck6.en.context = liveContext inp.views.current_opaque ∧
        StoreOK ck6.en.t.u.levels ck6.en.t.scope ∧ LevelArenaWF ck6.en.t.u.levels ∧
        NodeOverlayOK ck6.en ∧ ck6.en.locals.val ≠ [] ∧
        TermArenasExtend inp.t.scope ck6.en.t.scope ∧ ArenaExtends inp.t.u.levels ck6.en.t.u.levels ∧
        ∀ (W : World), WorldMatches W ck6.en →
        (EnvOK inp'.t inp'.env synthetic.Context.LIVE (Function.update rows d.name (some d)) ∧
          StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
          TermArenasExtend inp.t.scope inp'.t.scope ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
          ArenaExtends ck6.en.t.u.levels inp'.t.u.levels) ∧
        ∃ τ u', ∃ Δ0 : Ctx, (∀ i, Δ0.locals i = none) ∧ Δ0.depth = 0 ∧ Δ0.params = d.params.val ∧
          Δ0.unsafe_ = false ∧ Δ0.partial_ = false ∧
          Derives W Δ0 (.infer .full CEnv.empty d.ty τ) ∧ Derives W Δ0 (.whnf τ (.sort u')) := by
  obtain ⟨nm, quot, mk, eq, _, eA, eB, e3, checked, tv, closedRun, named, atName, family, nameMk,
    nameEq, _, _, _, _, _, primitive, _, validated, installed⟩ := quotient_declare_nonroot_calls hroot h
  have shapes := primitive_name_text named
  have spelling : nm = toStr "Quot" ∨ nm = toStr "Quot.mk" ∨ nm = toStr "Quot.lift" ∨ nm = toStr "Quot.ind" := by
    rcases shapes with ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ | ⟨_, same⟩ <;> simp [same]
  have nameCell := arenaCell_of_index atName
  rw [cast_usize_val] at nameCell
  have qname : (kind = toStr "type" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot")) ∨
      (kind = toStr "ctor" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.mk")) ∨
      (kind = toStr "lift" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.lift")) ∨
      (kind = toStr "ind" ∧ arenaCell inp.env.names d.name.val = some (toStr "Quot.ind")) := by
    rw [nameCell]
    rcases shapes with a | b | c | d
    · exact .inl ⟨a.1, congrArg some a.2⟩
    · exact .inr (.inl ⟨b.1, congrArg some b.2⟩)
    · exact .inr (.inr (.inl ⟨c.1, congrArg some c.2⟩))
    · exact .inr (.inr (.inr ⟨d.1, congrArg some d.2⟩))
  have startEnv : EnvOK inp.t eA synthetic.Context.LIVE rows ∧ DeclsKept inp.env eA ∧
      NamesGrow inp.env eA ∧ NamesKeep inp.env eA := by
    rcases family with ⟨_, _, rfl⟩ | ⟨_, call⟩
    · exact ⟨hE, DeclsKept.refl _, NamesGrow.refl _, NamesKeep.refl _⟩
    · exact ⟨hE.name call, name_kept call, name_grow call, name_keep call⟩
  have hE3 := (startEnv.1.name nameMk).name nameEq
  obtain ⟨requiredQ, requiredMk⟩ := quotient_primitive_prerequisites (inp := {inp with env := e3}) hE3.table primitive
  have keeps := (startEnv.2.2.2.trans (name_keep nameMk)).trans (name_keep nameEq)
  obtain ⟨_, kept⟩ := keeps hE.namesWF
  have keepsFields := quotient_primitive_frame primitive
  have checkedEnv : checked.env = e3 := by rw [keepsFields]
  have envIndex : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord e3.names (UScalar.cast .Usize d.name) = .ok nm :=
    arena_index_of_cell (by rw [cast_usize_val]; exact kept _ _ nameCell)
  have safe : d.unsafe_ = false ∧ d.«partial» = false := by
    unfold builtins.validate at validated
    rw [checkedEnv] at validated
    simp only [env.Environment.impl.names, lift, bind_ok, alloc.sync.Arc.as_ref, envIndex,
      quotient_name_of spelling, reserved_shape_quot spelling, ↓reduceIte] at validated
    cases u : d.unsafe_
    case true =>
      simp only [u, ↓reduceIte] at validated
      unwind validated
      cases (Prod.mk.inj (Result.ok_injective validated)).1
    simp only [u, Bool.false_eq_true, ↓reduceIte] at validated
    cases p : d.«partial»
    case true =>
      simp only [p, ↓reduceIte] at validated
      unwind validated
      cases (Prod.mk.inj (Result.ok_injective validated)).1
    exact ⟨rfl, rfl⟩
  have validTerms : tv = checked.t := by
    unfold builtins.validate at validated
    rw [checkedEnv] at validated
    simp only [env.Environment.impl.names, lift, bind_ok, alloc.sync.Arc.as_ref, envIndex,
      quotient_name_of spelling, reserved_shape_quot spelling, safe.1, safe.2, hk, Bool.false_eq_true,
      ↓reduceIte] at validated
    exact (Prod.mk.inj (Result.ok_injective validated)).2.symm
  have installRun : parse.Input.insert_decl {checked with t := tv} d = .ok (.Ok (), inp') := by
    unfold parse.Input.insert_decl
    simp only [lift, bind_ok]
    exact installed
  have envInsert := insert_decl_env installRun
  rw [checkedEnv] at envInsert
  obtain ⟨absent, _, namesOut, mapOut, keysOut, _⟩ := env_insert_rows hE3.table envInsert
  have outFields := (insert_decl_frame installRun).1
  have package : inp'.package_verdicts = inp.package_verdicts := by rw [outFields, keepsFields]
  have termsOut : inp'.t = checked.t := by rw [outFields]; exact validTerms
  have closed := (check_closed_ok hok closedRun).toTermClosed
  have hEOut := hE3.insert_quot envInsert hk closed safe (hE3.namesWF.some_lt (kept _ _ nameCell)) hks
  clear validated installed outFields
  exact quotient_declare_primitive_tail hok hlw hinst family nameMk nameEq primitive qname startEnv
    hE3 requiredQ requiredMk keeps safe absent namesOut mapOut keysOut package termsOut closed hEOut


end Layered.Check
