import Layered.Stateful.RegionBounds
import LeapRefinement.Fixpoint
import Layered.Stateful.Phys
import Layered.Nbe.Physical.EngineTermsFrame
import Layered.Nbe.LookupPeelBE

/-!
# Term handles the evaluator keeps in range

Every value slot, local, frozen view and pending failure of an `nbe::Engine` holds only term handles
of its term store. The evaluator keeps this while it runs: the generated mutual fixpoint and its
helpers are covered component by component, as for the term-field frames of
`Layered.Nbe.Physical.EngineTermsFrame`. The carriers are chosen by type (`KeepsPhys`): engines,
stores, values, packed cells, frozen slices, types, pi views, evaluations and failures. A raw `U32`
carries no obligation; a handle the evaluator writes is in range because it was read successfully
from the store, or because it is a child of a cell that was.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Check Leap.Refinement.Fixpoint

namespace Layered.Stateful

/-! ### Pure physical `Store`, `Engine`, `Error`, and `Failure` predicates -/

/-- Every term handle a value holds (a string literal, a closure's domain and body, a typed
lambda's body) is below `N`. -/
def ValTermsIn (N : Nat) : nbe.Val → Prop
  | .Str e => e.val < N
  | .Lam d _ b => d.val < N ∧ b.val < N
  | .Pi d _ b => d.val < N ∧ b.val < N
  | .LamType _ _ b => b.val < N
  | _ => True

theorem ValTermsIn.mono {N N' : Nat} {v : nbe.Val} (h : ValTermsIn N v) (hle : N ≤ N') :
    ValTermsIn N' v := by
  cases v <;> simp only [ValTermsIn] at h ⊢ <;> omega

/-- Name-blind term-handle bound on `nbe::Store`: every term handle held by a value slot or by a
local's value is a valid handle into the term store `sc`. -/
def StoreTermsIn (s : nbe.Store) (sc : scope_backend.Storage) : Prop :=
  (∀ (i : Nat) (slot : nbe.Slot), s.vals.val[i]? = some slot → ValTermsIn (termLen sc) slot.val) ∧
  (∀ (i : Nat) (li : nbe.LocalInfo), s.locals.val[i]? = some li →
    ∀ v, li.value = some v → v.val < termLen sc)

theorem StoreTermsIn.mono {s : nbe.Store} {sc sc' : scope_backend.Storage} (h : StoreTermsIn s sc)
    (hle : termLen sc ≤ termLen sc') : StoreTermsIn s sc' :=
  ⟨fun i slot hi => (h.1 i slot hi).mono hle, fun i li hi v hv => by have := h.2 i li hi v hv; omega⟩

/-- Name-boundedness half of `StorePhysOK`: every `Name` handle inside `s.u.levels` or `s.vals`'s
`Head::{Const, Proj}` is interned in `names`. -/
structure StoreNamesOK (s : nbe.Store)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  lvlNames : ∀ i u, arenaCell s.u.levels i = some u → UnivNamesIn (arenaLen names) u
  valNames : ∀ (i : Nat) (slot : nbe.Slot), s.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ => n.val < arenaLen names
    | _ => True

/-- Pure physical invariant of an `nbe::Store` relative to `(sc, names)`.
Factors into the name-blind handle bound `StoreTermsIn` and the name bound `StoreNamesOK`. -/
structure StorePhysOK (s : nbe.Store) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  termsIn : StoreTermsIn s sc
  names : StoreNamesOK s names

/-- Every resolved `Option Name` inside a `nbe::Known` is below `arenaLen names`. -/
def KnownNamesIn (k : nbe.Known) (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ n, k.nat = some n → n.val < arenaLen names) ∧
  (∀ n, k.nat_zero = some n → n.val < arenaLen names) ∧
  (∀ n, k.nat_succ = some n → n.val < arenaLen names) ∧
  (∀ n, k.string = some n → n.val < arenaLen names) ∧
  (∀ n, k.string_of_list = some n → n.val < arenaLen names) ∧
  (∀ n, k.char_ = some n → n.val < arenaLen names) ∧
  (∀ n, k.char_of_nat = some n → n.val < arenaLen names) ∧
  (∀ n, k.list = some n → n.val < arenaLen names) ∧
  (∀ n, k.list_nil = some n → n.val < arenaLen names) ∧
  (∀ n, k.list_cons = some n → n.val < arenaLen names) ∧
  (∀ n, k.bool_true = some n → n.val < arenaLen names) ∧
  (∀ n, k.bool_false = some n → n.val < arenaLen names) ∧
  (∀ n, k.eager_reduce = some n → n.val < arenaLen names) ∧
  (∀ n, k.and = some n → n.val < arenaLen names)

/-- Every resolved `Option Name` inside a `synthetic::Context` is interned in `names`. -/
def ContextNamesIn (ctx : synthetic.Context)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  (∀ o ∈ ctx.names.val, ∀ n, o = some n → n.val < arenaLen names) ∧
  KnownNamesIn ctx.known names

/-- Every local declaration registered on `Engine.locals` holds in-range expression handles. -/
def LocalsIn (locals : alloc.vec.Vec (U32 × Option U32))
    (sc : scope_backend.Storage) : Prop :=
  ∀ p ∈ locals.val, p.1.val < termLen sc ∧ ∀ v, p.2 = some v → v.val < termLen sc

/-- Extract the optional `error.Storage` attached to an `error_ast.Error error.Diagnostic`. -/
def errorStorage (err : error_ast.Error error.Diagnostic) : Option error.Storage :=
  match err with
  | .Invalid d | .Unsupported d | .Internal d => d.storage

/-- Every error whose `Diagnostic.storage` was attached carries well-formed, name-bounded terms. -/
def ErrorPhysOK (err : error_ast.Error error.Diagnostic)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  ∀ st, errorStorage err = some st → TermsPhysOK st.terms ∧ TermNamesIn st.terms names

/-- An error no `attach` has run on yet. -/
def ErrorNoStorage (err : error_ast.Error error.Diagnostic) : Prop :=
  errorStorage err = none

/-- Name-blind expression handle bound on a diagnostic expression. -/
def DiagExprSourceIn (de : nbe.diagnostic.DiagnosticExpr)
    (sc : scope_backend.Storage) : Prop :=
  match de with
  | .Source _ e => e.val < termLen sc
  | _ => True

/-- Name-boundedness half of a diagnostic expression. -/
def DiagExprProjIn (de : nbe.diagnostic.DiagnosticExpr)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match de with
  | .Projection _ n _ => n.val < arenaLen names
  | _ => True

/-- Name-blind half of a `DiagnosticKind`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle is `< termLen sc`, and every carried error has no storage yet. -/
def DiagKindExprPhysOK (kind : nbe.diagnostic.DiagnosticKind)
    (sc : scope_backend.Storage) : Prop :=
  match kind with
  | .Mismatch m => m.e.val < termLen sc ∧ m.a.val < termLen sc
  | .FunExpected de err | .InvalidProj de err => DiagExprSourceIn de sc ∧ ErrorNoStorage err
  | .TypeExpected de | .AppTypeMismatch de _ _ => DiagExprSourceIn de sc
  | .LetTypeMismatch e _ _ => e.val < termLen sc
  | .ExprTypeMismatch _ _ => True

/-- Name-bounded half of a `DiagnosticKind`: every `Projection` name is interned in `names`. -/
def DiagKindNamesOK (kind : nbe.diagnostic.DiagnosticKind)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match kind with
  | .FunExpected de _ | .InvalidProj de _ | .TypeExpected de | .AppTypeMismatch de _ _ =>
    DiagExprProjIn de names
  | _ => True

/-- Name-blind half of `FailurePhysOK`: every `Source`/`Mismatch`/`LetTypeMismatch` expression
handle and every binder's source expression (`source_binder`) is `< termLen sc`, and every carried
error has no storage yet. -/
def FailureExprPhysOK (f : nbe.Failure) (sc : scope_backend.Storage) : Prop :=
  match f with
  | .Error err => ErrorNoStorage err
  | .Diagnostic pd =>
    DiagKindExprPhysOK pd.kind sc ∧ ∀ b ∈ pd.binders.val, ∀ e, b.2.2 = some e → e.val < termLen sc

/-- Name-bounded half of `FailurePhysOK`: every `Projection` name inside `pd` is interned in
`names`. -/
def FailureNamesOK (f : nbe.Failure)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop :=
  match f with
  | .Error _ => True
  | .Diagnostic pd => DiagKindNamesOK pd.kind names

/-- Full failure invariant pairing `FailureExprPhysOK` and `FailureNamesOK`. -/
structure FailurePhysOK (f : nbe.Failure) (sc : scope_backend.Storage)
    (names : verified_arena.Arena (alloc.sync.Arc Str)) : Prop where
  expr : FailureExprPhysOK f sc
  names : FailureNamesOK f names

/-- The term handles a packed cell holds in its own fields are below `N`: both children of an
application or binder, the type of a `let`, and the structure of a projection. -/
def PackedChildrenIn (N : Nat) (p : scope_backend.PackedNode) : Prop :=
  (p.kind = .App → p.a.val < N ∧ p.b.val < N) ∧ (p.kind = .Lam → p.a.val < N ∧ p.b.val < N) ∧
  (p.kind = .Pi → p.a.val < N ∧ p.b.val < N) ∧ (p.kind = .Let → p.a.val < N) ∧
  (p.kind = .Proj → p.a.val < N)

private theorem raw_child_lt {s : scope_backend.Storage} (hw : ArenaWF s.packed) {c : U32}
    {r : RawTerm} (h : RawTermDenotes (termCell s) c r) : c.val < termLen s := by
  obtain ⟨x, hx⟩ := rawTermDenotes_cell h
  exact termCell_some_lt hw hx

private def nodeChildrenIn (n : Nat) : expr_ast.Node → Prop
  | .App a b | .Lam a b | .Pi a b => a.val < n ∧ b.val < n
  | .Let a _ _ | .Proj _ _ a => a.val < n
  | _ => True

private theorem decodedChildren {s : scope_backend.Storage} (hw : ArenaWF s.packed) {e : U32}
    {r : RawTerm} (h : RawTermDenotes (termCell s) e r) :
    ∃ node, termCell s e.val = some node ∧ nodeChildrenIn (termLen s) node := by
  cases h with
  | app hn ha hb | lam hn ha hb | pi hn ha hb =>
    exact ⟨_, hn, raw_child_lt hw ha, raw_child_lt hw hb⟩
  | letE hn ha _ _ | proj hn ha => exact ⟨_, hn, raw_child_lt hw ha⟩
  | _ => rename_i hn; exact ⟨_, hn, True.intro⟩

theorem packedChildrenIn_of_cell {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (hok : TermStoreOK L s) {i : Nat} {p : scope_backend.PackedNode} (h : arenaCell s.packed i = some p) :
    PackedChildrenIn (termLen s) p := by
  have hi : i < termLen s := ArenaWF.some_lt hok.store.packed h
  have hb := hok.store.packedBound
  have hk32 : i < 2 ^ UScalarTy.U32.numBits := by
    have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits, UScalarTy.numBits]
    have : termLen s = arenaLen s.packed := rfl
    omega
  have hval : (UScalar.ofNatCore i hk32 : U32).val = i := UScalar.ofNatCore_val_eq hk32
  obtain ⟨raw, hraw⟩ := hok.decodes (UScalar.ofNatCore i hk32) (by rw [hval]; exact hi)
  obtain ⟨node, hn, children⟩ := decodedChildren hok.store.packed hraw
  rw [hval] at hn
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  all_goals
    simp only [termCell, h, hk, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
      Option.bind_eq_some_iff] at hn
    first
    | subst node; exact children
    | obtain ⟨_, _, _, _, _, _, rfl⟩ := hn; exact children

/-- The evaluator-state half of the name-blind engine invariant, relative to the term store `t`. -/
def EngineCore (t : term.Terms) (en : nbe.Engine) : Prop :=
  StoreTermsIn en.s t.scope ∧ LocalsIn en.locals t.scope ∧
  en.packed.val <+: arenaVals t.scope.packed ∧ en.extra.val <+: arenaVals t.scope.extra ∧
  ∀ f, en.failure = some f → FailureExprPhysOK f t.scope

end Layered.Stateful

open Layered.Stateful

/-- What a value of the carrier type keeps in range of the term store `t`. -/
class KeepsPhys (α : Type) where
  keeps : term.Terms → α → Prop

instance (priority := low) physUntracked {α : Type} : KeepsPhys α := ⟨fun _ _ => True⟩
instance : KeepsPhys nbe.Engine := ⟨fun t en => en.t = t ∧ EngineCore t en⟩
instance : KeepsPhys term.Terms := ⟨fun t out => out = t⟩
instance : KeepsPhys nbe.Store := ⟨fun t s => StoreTermsIn s t.scope⟩
instance : KeepsPhys nbe.Val := ⟨fun t v => ValTermsIn (termLen t.scope) v⟩
instance : KeepsPhys scope_backend.PackedNode :=
  ⟨fun t p => (∃ i, arenaCell t.scope.packed i = some p) ∧ PackedChildrenIn (termLen t.scope) p⟩
instance : KeepsPhys (alloc.vec.Vec (U32 × Option U32)) := ⟨fun t v => LocalsIn v t.scope⟩
instance : KeepsPhys nbe.diagnostic.DiagnosticKind := ⟨fun t k => DiagKindExprPhysOK k t.scope⟩
instance : KeepsPhys nbe.diagnostic.PendingDiagnostic := ⟨fun t pd => DiagKindExprPhysOK pd.kind t.scope⟩
instance : KeepsPhys nbe.diagnostic.DiagnosticExpr := ⟨fun t de => DiagExprSourceIn de t.scope⟩
instance : KeepsPhys (Slice scope_backend.PackedNode) := ⟨fun t sl => sl.val <+: arenaVals t.scope.packed⟩
instance : KeepsPhys (Slice (Std.Array U32 2#usize)) := ⟨fun t sl => sl.val <+: arenaVals t.scope.extra⟩
instance : KeepsPhys nbe.Failure := ⟨fun t f => FailureExprPhysOK f t.scope⟩
instance : KeepsPhys (error_ast.Error error.Diagnostic) := ⟨fun _ e => ErrorNoStorage e⟩
instance : KeepsPhys error.Diagnostic := ⟨fun _ d => d.storage = none⟩
instance : KeepsPhys nbe.View :=
  ⟨fun t v => v.t = t ∧ StoreTermsIn v.s t.scope ∧ v.packed.val <+: arenaVals t.scope.packed ∧
    v.extra.val <+: arenaVals t.scope.extra⟩
instance : KeepsPhys nbe.Ty := ⟨fun t ty => match ty with
  | .Term _ e => e.val < termLen t.scope
  | .Value _ => True⟩
instance : KeepsPhys nbe.Pi := ⟨fun t p => match p with
  | .Term _ d b => d.val < termLen t.scope ∧ b.val < termLen t.scope
  | .Closure _ _ b => b.val < termLen t.scope
  | .Value _ => True⟩
instance : KeepsPhys nbe.reduction.ReductionCheckpoint :=
  ⟨fun t cp => ∀ (i : Nat) (slot : nbe.Slot), cp.vals.val[i]? = some slot → ValTermsIn (termLen t.scope) slot.val⟩
instance : KeepsPhys nbe.reduction.Evaluation := ⟨fun t ev => ev.expr.val < termLen t.scope⟩
/-- A conversion closure keeps its engine; a function rebuilding it from a kept closure keeps it too. -/
instance : KeepsPhys nbe.Engine.conv_lambdas.closure := ⟨fun t c => KeepsPhys.keeps t c.2.2.1⟩
instance : KeepsPhys nbe.Engine.conv_pis.closure := ⟨fun t c => KeepsPhys.keeps t c.2.2.1⟩
instance : KeepsPhys nbe.Engine.conv_structure_eta.closure := ⟨fun t c => KeepsPhys.keeps t c.2.2.2.2.2.1⟩
instance : KeepsPhys (nbe.Engine.conv_lambdas.closure → nbe.Engine.conv_lambdas.closure) :=
  ⟨fun t f => ∀ c, KeepsPhys.keeps t c → KeepsPhys.keeps t (f c)⟩
instance : KeepsPhys (nbe.Engine.conv_pis.closure → nbe.Engine.conv_pis.closure) :=
  ⟨fun t f => ∀ c, KeepsPhys.keeps t c → KeepsPhys.keeps t (f c)⟩
instance : KeepsPhys (nbe.Engine.conv_structure_eta.closure → nbe.Engine.conv_structure_eta.closure) :=
  ⟨fun t f => ∀ c, KeepsPhys.keeps t c → KeepsPhys.keeps t (f c)⟩
instance {α β : Type} [KeepsPhys α] [KeepsPhys β] : KeepsPhys (α × β) :=
  ⟨fun t p => KeepsPhys.keeps t p.1 ∧ KeepsPhys.keeps t p.2⟩
instance {α β : Type} [KeepsPhys α] [KeepsPhys β] : KeepsPhys (α ⊕ β) :=
  ⟨fun t => Sum.elim (KeepsPhys.keeps t) (KeepsPhys.keeps t)⟩
instance {α β : Type} [KeepsPhys α] [KeepsPhys β] : KeepsPhys (core.result.Result α β) :=
  ⟨fun t r => match r with
    | .Ok a => KeepsPhys.keeps t a
    | .Err b => KeepsPhys.keeps t b⟩
instance {α : Type} [KeepsPhys α] : KeepsPhys (Option α) :=
  ⟨fun t o => ∀ a, o = some a → KeepsPhys.keeps t a⟩

/-! ### Failures built from messages and errors -/

private theorem diagnostic_from_string_storage {m : String} {d : error.Diagnostic}
    (h : (core.convert.IntoFrom error.Diagnostic.Insts.CoreConvertFromString).into m = .ok d) :
    d.storage = none := by
  simp only [error.Diagnostic.Insts.CoreConvertFromString] at h
  unfold error.Diagnostic.Insts.CoreConvertFromString.from at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  unfold error.Diagnostic.new at h
  cases Result.ok_injective h
  rfl

private theorem diagnostic_from_str_storage {m : Str} {d : error.Diagnostic}
    (h : (core.convert.IntoFrom error.Diagnostic.Insts.CoreConvertFromShared0Str).into m = .ok d) :
    d.storage = none := by
  simp only [error.Diagnostic.Insts.CoreConvertFromShared0Str] at h
  unfold error.Diagnostic.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact diagnostic_from_string_storage h

theorem diagnostic_str_fact (t : term.Terms) {m : Str} {d : error.Diagnostic}
    (h : (core.convert.IntoFrom error.Diagnostic.Insts.CoreConvertFromShared0Str).into m = .ok d) :
    KeepsPhys.keeps t d :=
  diagnostic_from_str_storage h

theorem diagnostic_string_fact (t : term.Terms) {m : String} {d : error.Diagnostic}
    (h : (core.convert.IntoFrom error.Diagnostic.Insts.CoreConvertFromString).into m = .ok d) :
    KeepsPhys.keeps t d :=
  diagnostic_from_string_storage h

theorem error_str_fact (t : term.Terms) {m : Str} {e : error_ast.Error error.Diagnostic}
    (h : (core.convert.IntoFrom error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str).into m = .ok e) :
    KeepsPhys.keeps t e := by
  simp only [error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str] at h
  unfold error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change errorStorage (.Invalid d) = none
  exact diagnostic_from_str_storage hd

theorem error_string_fact (t : term.Terms) {m : String} {e : error_ast.Error error.Diagnostic}
    (h : (core.convert.IntoFrom error_ast.ErrorDiagnostic.Insts.CoreConvertFromString).into m = .ok e) :
    KeepsPhys.keeps t e := by
  simp only [error_ast.ErrorDiagnostic.Insts.CoreConvertFromString] at h
  unfold error_ast.ErrorDiagnostic.Insts.CoreConvertFromString.from at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  change errorStorage (.Invalid d) = none
  exact diagnostic_from_string_storage hd

theorem failure_str_fact (t : term.Terms) {m : Str} {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromShared0Str).into m = .ok f) :
    KeepsPhys.keeps t f := by
  simp only [nbe.Failure.Insts.CoreConvertFromShared0Str] at h
  unfold nbe.Failure.Insts.CoreConvertFromShared0Str.from at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str] at he
  unfold error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str.from at he
  obtain ⟨d, hd, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  change errorStorage (.Invalid d) = none
  exact diagnostic_from_str_storage hd

theorem failure_string_fact (t : term.Terms) {m : String} {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromString).into m = .ok f) :
    KeepsPhys.keeps t f := by
  simp only [nbe.Failure.Insts.CoreConvertFromString] at h
  unfold nbe.Failure.Insts.CoreConvertFromString.from at h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  simp only [error_ast.ErrorDiagnostic.Insts.CoreConvertFromString] at he
  unfold error_ast.ErrorDiagnostic.Insts.CoreConvertFromString.from at he
  obtain ⟨d, hd, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  change errorStorage (.Invalid d) = none
  exact diagnostic_from_string_storage hd

theorem failure_same_fact (t : term.Terms) {f f' : nbe.Failure}
    (h : (core.convert.IntoFrom (core.convert.FromSame nbe.Failure)).into f = .ok f')
    (hf : KeepsPhys.keeps t f) : KeepsPhys.keeps t f' := by
  simp only [core.convert.FromSame] at h
  cases Result.ok_injective h
  exact hf

theorem failure_error_fact (t : term.Terms) {e : error_ast.Error error.Diagnostic} {f : nbe.Failure}
    (h : (core.convert.IntoFrom nbe.Failure.Insts.CoreConvertFromErrorDiagnostic).into e = .ok f)
    (he : KeepsPhys.keeps t e) : KeepsPhys.keeps t f := by
  simp only [nbe.Failure.Insts.CoreConvertFromErrorDiagnostic] at h
  unfold nbe.Failure.Insts.CoreConvertFromErrorDiagnostic.from at h
  cases Result.ok_injective h
  exact he

/-- A packed cell read through an engine view is the store's cell at that handle. -/
theorem view_packed_cell {t : term.Terms} {v : nbe.View} {e : U32} {p : scope_backend.PackedNode}
    (h : nbe.View.impl.packed v e = .ok p) (hv : KeepsPhys.keeps t v) (ht : TermsPhysOK t) :
    arenaCell t.scope.packed e.val = some p := by
  obtain ⟨hvt, -, hpre, -⟩ := hv
  have hwf := ht.store.terms.store.packed
  unfold nbe.View.impl.packed at h
  simp only [lift, bind_ok] at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at ho
  dsimp only at ho
  unfold core.slice.index.Usize.get at ho
  have ho' := (Result.ok_injective ho).symm
  cases o with
  | none =>
    rw [hvt] at h
    unfold scope_backend.Storage.packed_ref at h
    simp only [lift, bind_ok] at h
    have := hwf.arenaCell_of_packed_uncached h
    rwa [cast_usize_val] at this
  | some q =>
    cases Result.ok_injective h
    rw [Slice.getElem?_Usize_eq, cast_usize_val] at ho'
    rw [arenaCell_eq_vals hwf]
    obtain ⟨rest, hrest⟩ := hpre
    rw [← hrest, List.getElem?_append_left]
    · exact ho'.symm
    · exact (List.getElem?_eq_some_iff.mp ho'.symm).1

/-- A packed cell read through an engine view is a cell of the store, at a handle in range. -/
theorem view_packed_fact (t : term.Terms) {v : nbe.View} {e : U32} {p : scope_backend.PackedNode}
    (h : nbe.View.impl.packed v e = .ok p) (hv : KeepsPhys.keeps t v) (ht : TermsPhysOK t) :
    e.val < termLen t.scope ∧ KeepsPhys.keeps t p := by
  have hcell := view_packed_cell h hv ht
  exact ⟨ArenaWF.some_lt ht.store.terms.store.packed hcell, ⟨e.val, hcell⟩,
    packedChildrenIn_of_cell ht.store.terms hcell⟩

/-- Every slot of a value vector holds term handles in range. -/
@[reducible] def VecTermsIn (v : alloc.vec.Vec nbe.Slot) (sc : scope_backend.Storage) : Prop :=
  ∀ (i : Nat) (slot : nbe.Slot), v.val[i]? = some slot → ValTermsIn (termLen sc) slot.val

theorem StoreTermsIn.vecTermsIn {s : nbe.Store} {sc : scope_backend.Storage} (h : StoreTermsIn s sc) :
    VecTermsIn s.vals sc :=
  h.1

theorem StoreTermsIn.localsIn {s : nbe.Store} {sc : scope_backend.Storage} (h : StoreTermsIn s sc) :
    ∀ (i : Nat) (li : nbe.LocalInfo), s.locals.val[i]? = some li →
      ∀ v, li.value = some v → v.val < termLen sc :=
  h.2

/-- Rewriting a slot's bookkeeping fields in place keeps its value, and so its handles. -/
theorem VecTermsIn.update {v : alloc.vec.Vec nbe.Slot} {sc : scope_backend.Storage} {i : Usize}
    {x y : nbe.Slot} {back : nbe.Slot → alloc.vec.Vec nbe.Slot} (hv : VecTermsIn v sc)
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot) v i = .ok (x, back))
    (hy : y.val = x.val) : VecTermsIn (back y) sc := by
  obtain ⟨hr, hs⟩ := Layered.Nbe.vec_index_mut_val h
  intro j slot hj
  rw [hs] at hj
  by_cases hji : i.val = j
  · subst hji
    have hlt := (List.getElem?_eq_some_iff.mp hr).1
    simp only [List.getElem?_set, hlt, ite_true, Option.some.injEq] at hj
    subst hj
    rw [hy]
    exact hv _ x hr
  · simp only [List.getElem?_set, hji, ite_false] at hj
    exact hv j slot hj

theorem mapM_with_length_id {α : Type} :
    ∀ (l : List α) (l' : { l' : List α // l'.length = l.length }),
      List.mapM_with_length (fun x => Result.ok x) l = .ok l' → l'.val = l := by
  intro l
  induction l with
  | nil => intro l' h; unfold List.mapM_with_length at h; cases Result.ok_injective h; rfl
  | cons x xs ih =>
    intro l' h
    unfold List.mapM_with_length at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok h
    obtain ⟨a', ha', h⟩ := bind_eq_ok h
    cases Result.ok_injective ha'
    cases Result.ok_injective h
    simp [ih r hr]
theorem slots_clone_val {v v' : alloc.vec.Vec nbe.Slot}
    (h : alloc.vec.CloneVec.clone nbe.Slot.Insts.CoreCloneClone v = .ok v') : v'.val = v.val := by
  unfold alloc.vec.CloneVec.clone Slice.clone List.clone at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  obtain ⟨l, hl, hs⟩ := bind_eq_ok hs
  cases Result.ok_injective hs
  cases Result.ok_injective h
  have := mapM_with_length_id _ _ hl
  simp [this]

theorem copy_from_slice_eq {α : Type} {c : core.marker.Copy α} {s src out : Slice α}
    (h : core.slice.Slice.copy_from_slice c s src = .ok out) : out = src := by
  unfold core.slice.Slice.copy_from_slice at h
  split at h
  · exact (Result.ok_injective h).symm
  · simp at h

/-- A slot read from a value vector in range holds handles in range. -/
theorem slot_index_fact (t : term.Terms) {v : alloc.vec.Vec nbe.Slot} {i : Usize} {s : nbe.Slot}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice nbe.Slot) v i = .ok s)
    (hv : VecTermsIn v t.scope) : ValTermsIn (termLen t.scope) s.val :=
  hv i.val s (Layered.Nbe.vec_index h)

private theorem slice_get_usize_val {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = .ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

/-- A binder read from an engine's locals stack holds handles in range. -/
theorem locals_get_fact (t : term.Terms) {l : alloc.vec.Vec (U32 × Option U32)} {i : Usize}
    {p : U32 × Option U32}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (U32 × Option U32))
      (alloc.vec.Vec.deref l) i = .ok (some p))
    (hl : LocalsIn l t.scope) :
    p.1.val < termLen t.scope ∧ ∀ v, p.2 = some v → v.val < termLen t.scope :=
  hl p (List.mem_of_getElem? (i := i.val) (by
    have := (slice_get_usize_val h).symm
    simpa [alloc.vec.Vec.deref] using this))

/-- A slot rewritten in place through `index_mut` keeps its value, and so its handles. -/
theorem vecTermsIn_index_mut_update {s : nbe.Store} {sc : scope_backend.Storage} {i : Usize}
    {x y : nbe.Slot} {back : nbe.Slot → alloc.vec.Vec nbe.Slot}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice nbe.Slot) s.vals i = .ok (x, back))
    (hs : StoreTermsIn s sc) (hy : y.val = x.val) : VecTermsIn (back y) sc :=
  VecTermsIn.update hs.1 h hy

/-- Pushing a local whose value is in range keeps the store's locals in range. -/
theorem locals_push_in {sc : scope_backend.Storage} {s : nbe.Store} {li : nbe.LocalInfo}
    {v' : alloc.vec.Vec nbe.LocalInfo}
    (hp : alloc.vec.Vec.push s.locals li = .ok v') (hs : StoreTermsIn s sc)
    (hli : ∀ x, li.value = some x → x.val < termLen sc) :
    ∀ (i : Nat) (li' : nbe.LocalInfo), v'.val[i]? = some li' →
      ∀ v, li'.value = some v → v.val < termLen sc := by
  have hv : v'.val = s.locals.val ++ [li] := by
    unfold alloc.vec.Vec.push at hp
    dsimp only at hp
    split at hp
    · cases Result.ok_injective hp; simp [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
    · simp at hp
  intro i li' hi
  rw [hv] at hi
  by_cases hlt : i < s.locals.val.length
  · rw [List.getElem?_append_left hlt] at hi
    exact hs.2 i li' hi
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
    have : li' = li := by
      rcases hk : i - s.locals.val.length with _ | k
      · rw [hk] at hi; simpa using hi.symm
      · rw [hk] at hi; simp at hi
    subst this
    exact hli

/-- A packed node's kind read through `PackedNode::kind`. -/
theorem packed_kind_fact (_t : term.Terms) {p : scope_backend.PackedNode} {pk : scope_backend.PackedKind}
    (h : scope_backend.PackedNode.impl.kind p = .ok pk) : p.kind = pk := by
  unfold scope_backend.PackedNode.impl.kind at h
  exact Result.ok_injective h

/-- A packed node's two children read through `PackedNode::binary`. -/
theorem packed_binary_fact (_t : term.Terms) {p : scope_backend.PackedNode} {d b : U32}
    (h : scope_backend.PackedNode.binary p = .ok (d, b)) : p.a = d ∧ p.b = b := by
  unfold scope_backend.PackedNode.binary at h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

/-- Every entry of a slice is a term handle below `N`. -/
def SliceIn (N : Nat) (s : Slice U32) : Prop := ∀ y ∈ s.val, y.val < N

theorem SliceIn.mem {N : Nat} {s : Slice U32} {y : U32} (h : SliceIn N s) (hy : y ∈ s.val) :
    y.val < N :=
  h y hy

/-- Taking a prefix preserves the bounds on the slice's handles. -/
theorem slice_prefix_in_fact (t : term.Terms) {s subslice : Slice U32} {stop : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) s
      { «end» := stop } = .ok subslice)
    (hs : SliceIn (termLen t.scope) s) : SliceIn (termLen t.scope) subslice := by
  intro handle member
  rw [(Layered.Nbe.slice_index_range_to_spec h).2] at member
  exact hs handle (List.mem_of_mem_take member)

/-- The first `n` entries of a spine buffer are term handles below `N`. -/
def BufIn (N : Nat) (buf : Std.Array U32 16#usize) (n : Nat) : Prop :=
  ∀ j < n, ∀ y, buf.val[j]? = some y → y.val < N

theorem BufIn.zero {N : Nat} {buf : Std.Array U32 16#usize} : BufIn N buf 0 :=
  fun _ hj => absurd hj (Nat.not_lt_zero _)

theorem BufIn.mono {N : Nat} {buf : Std.Array U32 16#usize} {m n : Nat} (h : BufIn N buf m)
    (hnm : n ≤ m) : BufIn N buf n :=
  fun j hj => h j (by omega)

/-- Writing a handle in range just past a spine buffer's prefix in range extends the prefix. -/
theorem array_update_bufIn_fact (t : term.Terms) {buf buf' : Std.Array U32 16#usize} {i : Usize}
    {x : U32} (h : Std.Array.update buf i x = .ok buf') (hx : x.val < termLen t.scope)
    (hpre : BufIn (termLen t.scope) buf i.val) : BufIn (termLen t.scope) buf' (i.val + 1) := by
  unfold Std.Array.update at h
  split at h
  · simp at h
  · cases Result.ok_injective h
    intro j hj y hy
    simp only [Std.Array.from_val] at hy
    rw [List.getElem?_set] at hy
    split at hy
    · rename_i hji
      split at hy
      · cases hy; exact hx
      · cases hy
    · exact hpre j (by omega) y hy

/-- The node shape the application spine walk sees at a packed cell. -/
def spineShape (p : scope_backend.PackedNode) : expr_ast.Node :=
  match p.kind with
  | .App => .App p.a p.b
  | _ => .Bound p.a

/-- A world whose nodes are the spine shapes of a term store's packed cells. -/
noncomputable def spineWorld (t : term.Terms) (k : nbe.Known) : Layered.Nbe.World where
  node x := (arenaCell t.scope.packed x.val).map spineShape
  srcLevel _ := none
  level _ := none
  decl _ := none
  known := k
  natOp _ := none
  authorized _ := True

theorem spineShape_app {p : scope_backend.PackedNode} {f a : U32} (h : spineShape p = .App f a) :
    p.kind = .App ∧ f = p.a ∧ a = p.b := by
  unfold spineShape at h
  split at h
  · rename_i hk; cases h; exact ⟨hk, rfl, rfl⟩
  · cases h

theorem peelApps_spine_in {t : term.Terms} {k : nbe.Known} (ht : TermsPhysOK t) :
    ∀ {e head : U32} {xs : List U32}, Layered.Nbe.PeelApps (spineWorld t k) e head xs →
      ∀ y ∈ xs, y.val < termLen t.scope := by
  intro e head xs hp
  induction hp with
  | refl _ => intro y hy; cases hy
  | step hn _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · simp only [spineWorld, Option.map_eq_some_iff] at hn
      obtain ⟨p, hc, hs⟩ := hn
      obtain ⟨hk, -, rfl⟩ := spineShape_app hs
      exact ((packedChildrenIn_of_cell ht.store.terms hc).1 hk).2
    · exact ih y hy

/-- Peeling a spine returns the head's term handle and keeps its buffered arguments in range. -/
theorem peel_bounds_fact (t : term.Terms) {vw : nbe.View} {e head : U32} {n : Usize}
    {p : scope_backend.PackedNode} {buf : Std.Array U32 16#usize}
    {spill : alloc.vec.Vec U32} {args : Slice U32} {rest : Std.Array U32 16#usize × alloc.vec.Vec U32}
    (h : nbe.View.peel_apps_from vw e n buf spill = .ok ((head, p, args), rest))
    (hv : KeepsPhys.keeps t vw) (ht : TermsPhysOK t) (hspill : spill = alloc.vec.Vec.new U32)
    (hn : n.val ≤ 16)
    (hbuf : BufIn (termLen t.scope) buf n.val) :
    head.val < termLen t.scope ∧ SliceIn (termLen t.scope) args := by
  have hpacked : ∀ x pn, nbe.View.impl.packed vw x = .ok pn →
      ∃ nd, (spineWorld t vw.known).node x = some nd ∧
        (pn.kind = .App → nd = .App pn.a pn.b) ∧
        (pn.kind ≠ .App → ∀ f a, nd ≠ .App f a) := by
    intro x pn hx
    refine ⟨spineShape pn, by simp [spineWorld, view_packed_cell hx hv ht], fun hk => ?_, fun hk f a hfa => ?_⟩
    · simp [spineShape, hk]
    · exact hk (spineShape_app hfa).1
  obtain ⟨buf1, spill1⟩ := rest
  have hspill' : spill.val = [] := by subst hspill; rfl
  obtain ⟨extra, hargs, hpeel, hhead, -⟩ := Layered.Nbe.view_peel_apps_from_spec hpacked hspill' hn h
  refine ⟨ArenaWF.some_lt ht.store.terms.store.packed (view_packed_cell hhead hv ht), fun y hy => ?_⟩
  rw [hargs] at hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    have hjn : j < n.val := by simp at hj; omega
    exact hbuf j hjn y (by rw [List.getElem?_eq_getElem (by simp at hj ⊢; omega)]; simp [← hjy])
  · exact peelApps_spine_in ht hpeel y hy

/-- The arguments `View::peel_apps_from` collects are term handles in range, when the buffered
prefix it starts from is. -/
theorem peel_args_fact (t : term.Terms) {vw : nbe.View} {e head : U32} {n : Usize}
    {p : scope_backend.PackedNode} {buf : Std.Array U32 16#usize}
    {spill : alloc.vec.Vec U32} {args : Slice U32} {rest : Std.Array U32 16#usize × alloc.vec.Vec U32}
    (h : nbe.View.peel_apps_from vw e n buf spill = .ok ((head, p, args), rest))
    (hv : KeepsPhys.keeps t vw) (ht : TermsPhysOK t) (hspill : spill = alloc.vec.Vec.new U32)
    (hn : n.val ≤ 16)
    (hbuf : BufIn (termLen t.scope) buf n.val) :
    SliceIn (termLen t.scope) args :=
  (peel_bounds_fact t h hv ht hspill hn hbuf).2

/-- An element read from a slice is a member of it. -/
theorem slice_index_mem_fact (_t : term.Terms) {α : Type} {sl : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize sl i = .ok x) : x ∈ sl.val := by
  unfold Slice.index_usize at h
  split at h
  · exact (vis_not_ok h).elim
  · rename_i y hy
    cases Result.ok_injective h
    exact List.mem_of_getElem? (by simpa using hy)

/-- A packed kind test that answers `true` identifies the kinds. -/
theorem packed_kind_eq_fact (_t : term.Terms) {a b : scope_backend.PackedKind}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq a b = .ok true) : a = b := by
  unfold scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq at h
  have := Result.ok_injective h
  cases a <;> cases b <;> first | rfl | (simp [scope_backend.PackedKind.read_discriminant] at this)
/-- Mapping a value result into a type result carries no handles. -/
theorem result_map_ty_fact (t : term.Terms) {a : core.result.Result nbe.V nbe.Fail}
    {v : core.result.Result nbe.Ty nbe.Fail}
    (h : core.result.Result.map nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy a () = .ok v) :
    KeepsPhys.keeps t v := by
  unfold core.result.Result.map at h
  cases a with
  | Err e => cases Result.ok_injective h; trivial
  | Ok x =>
    obtain ⟨y, hy, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    unfold nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy nbe.Ty.Value.Insts.CoreOpsFunctionFnOnceTupleVTy.call_once at hy
    cases Result.ok_injective hy
    trivial

/-- A packed kind test identifies the kinds, or answered `false`. -/
theorem packed_kind_eq_or_fact (_t : term.Terms) {a b : scope_backend.PackedKind} {r : Bool}
    (h : scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq a b = .ok r) : a = b ∨ r = false := by
  cases r with
  | false => exact .inr rfl
  | true => exact .inl (packed_kind_eq_fact _t h)

theorem keeps_pair {α β : Type} [KeepsPhys α] [KeepsPhys β] (t : term.Terms) (a : α) (b : β) :
    KeepsPhys.keeps t (a, b) ↔ KeepsPhys.keeps t a ∧ KeepsPhys.keeps t b :=
  Iff.rfl

theorem keeps_inl {α β : Type} [KeepsPhys α] [KeepsPhys β] (t : term.Terms) (a : α) :
    KeepsPhys.keeps t (Sum.inl a : α ⊕ β) ↔ KeepsPhys.keeps t a :=
  Iff.rfl

theorem keeps_inr {α β : Type} [KeepsPhys α] [KeepsPhys β] (t : term.Terms) (b : β) :
    KeepsPhys.keeps t (Sum.inr b : α ⊕ β) ↔ KeepsPhys.keeps t b :=
  Iff.rfl

open Lean Elab Meta Command Tactic

/-- A carrier type with an obligation of its own. -/
def physTracked (ty : Expr) : MetaM Bool := do
  unless (← inferType ty).isSort do return false
  unless (← whnf (← inferType ty)) == mkSort Level.one do return false
  try
    let inst ← synthInstance (mkApp (mkConst ``KeepsPhys) ty)
    return !(inst.getAppFn.isConstOf ``physUntracked)
  catch _ => return false

/-- Which arguments of a generated function stay fixed in its partial fixpoint induction. -/
def physFrameParameters (fnName : Name) : MetaM (Array Bool) := do
  let fn ← mkConstWithFreshMVarLevels fnName
  let arity ← forallTelescope (← inferType fn) fun xs _ => pure xs.size
  let fiName := fnName ++ `fixpoint_induct
  let some info ← Leap.Refinement.Fixpoint.fixInfo? (← getEnv) fnName
    | return Array.replicate arity false
  if info.declNames.size != 1 then return Array.replicate arity false
  executeReservedNameAction fiName
  let fi ← mkConstWithFreshMVarLevels fiName
  let all ← forallTelescope (← inferType fn)
    fun xs _ => xs.mapM fun x => return (← x.fvarId!.getDecl).userName
  let fixed ← forallTelescope (← inferType fi) fun xs _ => do
    (xs.extract 0 (xs.size - 3)).mapM fun x => return (← x.fvarId!.getDecl).userName
  return all.map (fun x => fixed.contains x)

def physFrameArgs (args : Array Expr) (parameters : Array Bool) : Array Expr :=
  let fixed := (args.zip parameters).filterMap fun (x, b) => if b then some x else none
  let rest := (args.zip parameters).filterMap fun (x, b) => if b then none else some x
  fixed ++ rest

/-- The `U32` arguments, by position, that a function stores as term handles: its frame asks for
them to be in range. -/
def physHandleTable : List (Name × List Nat) :=
  [(``nbe.diagnostic.Engine.replace_invalid_proj, [2]),
   (``nbe.diagnostic.Engine.source_binder, [1]),
   (`Proof.Core.source_sort_level, [3]),
   (`Proof.Core.check_argument, [1, 3]),
   (`Proof.Core.infer_compound, [3]),
   (`Proof.Core.infer_compound_loop0, [9]),
   (`Proof.Core.infer_compound_loop1, [3, 9]),
   (`Proof.Core.infer_compound_loop1_loop1, [3, 9, 20]),
   (`Proof.Core.infer_compound_loop1_loop2, [3, 9, 20]),
   (``nbe.Engine.infer_compound_loop1_loop0, [15])]

/-- The `U32` components, by position in the returned tuple, that a function returns as term
handles: its frame concludes they are in range. -/
def physOutHandleTable : List (Name × List Nat) :=
  [(``nbe.Engine.infer_compound_loop1_loop0, [1])]

/-- The term handles returned in the continuation arm of a sum-valued frame. -/
def physSumRightHandles : List (Name × List Nat) :=
  [(`Proof.Core.infer_compound_loop0, [3])]

/-- The `k`-th component of a right-nested tuple. -/
def physTupleProj (e : Expr) (k : Nat) : MetaM Expr := do
  let mut e := e
  for _ in [:k] do e ← mkAppM ``Prod.snd #[e]
  if (← whnfR (← inferType e)).isAppOf ``Prod then mkAppM ``Prod.fst #[e] else pure e

/-- The range premise of a handle argument: a `U32` below `len`, an optional `U32` below `len` when
present, or a slice of `U32` all below `len`. -/
def physHandlePrem (x len : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType x)
  if ty.isAppOf ``Option then
    withLocalDeclD `w ty.appArg! fun w => do
      let body ← mkArrow (← mkEq x (← mkAppOptM ``Option.some #[ty.appArg!, w]))
        (← mkAppM ``LT.lt #[← mkAppM ``UScalar.val #[w], len])
      mkForallFVars #[w] body
  else if ty.isAppOf ``Slice then
    mkAppM ``SliceIn #[len, x]
  else
    mkAppM ``LT.lt #[← mkAppM ``UScalar.val #[x], len]

/-- `∀ t fixed rest out, f args = ok out → TermsPhysOK t → (tracked arguments keep t) →
(handle arguments in range) → out keeps t`. -/
def physFrameType (getter : Name) (fn : Expr) (parameters : Array Bool) : MetaM Expr := do
  let handles := (physHandleTable.lookup getter).getD []
  let outHandles := (physOutHandleTable.lookup getter).getD []
  forallTelescopeReducing (← inferType fn) fun xs result => do
    unless result.isAppOfArity ``Result 1 do
      throwError "expected evaluator result for {fn}, got {result}"
    withLocalDeclD `t (mkConst ``term.Terms) fun t => do
    withLocalDeclD `out result.appArg! fun out => do
      let eq ← mkEq (mkAppN fn xs) (← mkAppM ``Result.ok #[out])
      let mut prems := #[← mkAppM ``Layered.Stateful.TermsPhysOK #[t]]
      for x in xs do
        if ← physTracked (← inferType x) then
          prems := prems.push (← mkAppM ``KeepsPhys.keeps #[t, x])
      let len ← mkAppM ``Leap.Refinement.Terms.termLen #[← mkAppM ``term.Terms.scope #[t]]
      for i in handles do
        let some x := xs[i]? | throwError "handle position {i} out of range for {fn}"
        prems := prems.push (← physHandlePrem x len)
      let mut concl ← mkAppM ``KeepsPhys.keeps #[t, out]
      for k in outHandles do
        concl ← mkAppM ``And #[concl,
          ← mkAppM ``LT.lt #[← mkAppM ``UScalar.val #[← physTupleProj out k], len]]
      if let some positions := physSumRightHandles.lookup getter then
        let sum ← whnfR result.appArg!
        unless sum.isAppOfArity ``Sum 2 do throwError "expected sum result for {fn}"
        let left ← withLocalDeclD `result (sum.getArg! 0) fun result =>
          mkLambdaFVars #[result] (mkConst ``True)
        let right ← withLocalDeclD `continuation (sum.getArg! 1) fun continuation => do
          let mut pred := mkConst ``True
          for i in positions.reverse do
            let bounded ← physHandlePrem (← physTupleProj continuation i) len
            pred ← if pred.isConstOf ``True then pure bounded else mkAppM ``And #[bounded, pred]
          mkLambdaFVars #[continuation] pred
        let bounds ← mkAppOptM ``Sum.elim #[none, none, some (mkSort .zero), some left, some right, some out]
        concl ← mkAppM ``And #[concl, bounds]
      let body ← prems.foldrM (fun p acc => mkArrow p acc) concl
      let body ← mkArrow eq body
      mkForallFVars ((#[t] ++ physFrameArgs xs parameters).push out) body

elab "helper_phys_type " n:ident : command => liftTermElabM do
  let getter ← realizeGlobalConstNoOverloadWithInfo n
  let levels := (← getConstInfo getter).levelParams
  let pred ← physFrameType getter (mkConst getter (levels.map mkLevelParam)) (← physFrameParameters getter)
  addDecl (.defnDecl {
    «name» := getter ++ `PhysFrame
    levelParams := levels
    type := mkSort .zero
    value := pred
    hints := .regular 0
    safety := .safe })

elab "intro_fixed_phys " n:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo n
  let n := (← physFrameParameters declName).count true
  let (_, g) ← (← getMainGoal).introN n
  replaceMainGoal [g]

/-- Name the hypothesis `f … = ok …` about the function under proof. -/
elab "name_phys_call " id:ident : tactic => withMainContext do
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let some (_, _, rhs) := (← instantiateMVars ld.type).eq? | continue
    if rhs.isAppOf ``Result.ok then
      let g ← (← getMainGoal).rename ld.fvarId id.getId
      replaceMainGoal [g]
      return
  throwError "no returned call"

/-- The simp set that unfolds carrier obligations to field facts. -/
macro "phys_unfold" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [KeepsPhys.keeps, EngineCore, Sum.elim_inl, Sum.elim_inr, true_and, and_true,
      forall_const, implies_true, ErrorNoStorage, errorStorage, Option.some.injEq, forall_eq',
      FailureExprPhysOK, ValTermsIn, DiagKindExprPhysOK, DiagExprSourceIn, PackedChildrenIn, reduceCtorEq,
      false_implies, Option.getD_some, or_false, false_or] $[$loc]?)

/-- Drop the unwound copies of the body under proof and its returned steps other than in-place
writes; the facts recorded from them remain. -/
elab "phys_clear_calls" : tactic => withMainContext do
  let mut g ← getMainGoal
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let step ← do
      let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | pure false
      pure (rhs.isAppOf ``Result.ok && !lhs.isAppOf ``alloc.vec.Vec.index_mut &&
        !lhs.isAppOf ``alloc.vec.Vec.push)
    if ld.userName.eraseMacroScopes == `call || step then
      try g ← g.clear ld.fvarId catch _ => pure ()
  replaceMainGoal [g]

/-- Rewrite the other facts with the branch equations `x.field = v` of the current case. -/
elab "phys_subst_fields" : tactic => withMainContext do
  let mut eqs : Array FVarId := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | continue
    if rhs.isAppOf ``Result.ok then continue
    let some n := lhs.getAppFn.constName? | continue
    unless (← getEnv).isProjectionFn n do continue
    unless lhs.getAppNumArgs > 0 && lhs.appArg!.isFVar do continue
    eqs := eqs.push ld.fvarId
  if eqs.isEmpty then return
  let lemmas ← eqs.mapM fun e => Term.exprToSyntax (.fvar e)
  let mut targets : Array Term := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail || eqs.contains ld.fvarId then continue
    unless ← isProp ld.type do continue
    targets := targets.push (← Term.exprToSyntax ld.toExpr)
  evalTactic (← `(tactic| try simp only [$[$lemmas:term],*, reduceCtorEq, true_implies, false_implies,
    implies_true, forall_const, Option.some.injEq, forall_eq'] at $[$targets:term]* ⊢))

/-- Split the facts about pairs and sum cases into facts about their components. -/
elab "phys_split_pairs" : tactic => withMainContext do
  let mut targets : Array Term := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    unless ty.isAppOf ``KeepsPhys.keeps do continue
    let x := ty.appArg!
    if x.isAppOf ``Prod.mk || x.isAppOf ``Sum.inl || x.isAppOf ``Sum.inr then
      targets := targets.push (← Term.exprToSyntax ld.toExpr)
  unless targets.isEmpty do
    evalTactic (← `(tactic| try simp only [keeps_pair, keeps_inl, keeps_inr] at $[$targets:term]*))
    evalTactic (← `(tactic| try casesm* KeepsPhys.keeps _ _ ∧ _))

/-- A term small enough to substitute: a tuple or sum case built from shallow terms. -/
partial def physSmallTerm (e : Expr) : Bool :=
  e.isFVar ||
  (e.isAppOfArity ``Prod.mk 4 && physSmallTerm e.appFn!.appArg! && physSmallTerm e.appArg!) ||
  ((e.isAppOfArity ``Sum.inl 3 || e.isAppOfArity ``Sum.inr 3) && physSmallTerm e.appArg!) ||
  e.approxDepth.toNat < 12

/-- Substitute the variables that branch equations bind to small terms. -/
elab "phys_subst_small" : tactic => withMainContext do
  let mut picks : Array FVarId := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | continue
    if rhs.isAppOf ``Result.ok then continue
    if (lhs.isFVar && physSmallTerm rhs && !rhs.containsFVar lhs.fvarId!) ||
       (rhs.isFVar && physSmallTerm lhs && !lhs.containsFVar rhs.fvarId!) then
      picks := picks.push ld.fvarId
  for h in picks do
    let still ← withMainContext do return (← getLCtx).contains h
    unless still do continue
    let hs ← withMainContext do Term.exprToSyntax (.fvar h)
    evalTactic (← `(tactic| try subst $hs:term))

/-- Unfold the carrier obligations of the goal and of the facts that mention one of its variables. -/
elab "phys_unfold_rel" : tactic => withMainContext do
  evalTactic (← `(tactic| try phys_unfold))
  let gs ← getGoals
  if gs.isEmpty then return
  withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let vars := (collectFVars {} tgt).fvarIds
    let mut targets : Array Term := #[]
    for ld in ← getLCtx do
      if ld.isImplementationDetail then continue
      unless ← isProp ld.type do continue
      let ty ← instantiateMVars ld.type
      if (ty.find? fun e => e.isFVar && vars.contains e.fvarId!).isSome then
        targets := targets.push (← Term.exprToSyntax ld.toExpr)
    unless targets.isEmpty do
      evalTactic (← `(tactic| try simp only [KeepsPhys.keeps, EngineCore, Sum.elim_inl, Sum.elim_inr,
        true_and, and_true, forall_const, implies_true, ErrorNoStorage, errorStorage, Option.some.injEq,
        forall_eq', FailureExprPhysOK, ValTermsIn, DiagKindExprPhysOK, DiagExprSourceIn, PackedChildrenIn,
        reduceCtorEq, false_implies, Option.getD_some, or_false, false_or] at $[$targets:term]*))

/-- A case whose branch test reads `false = true` (or `true = false`) is unreachable. -/
elab "phys_bool_absurd" : tactic => withMainContext do
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars ld.type).eq? | continue
    if lhs.isConstOf ``Bool.false && rhs.isConstOf ``Bool.true then
      closeMainGoal `phys_bool_absurd
        (← mkAppOptM ``absurd #[none, some (← getMainTarget), some ld.toExpr, some (mkConst ``Bool.false_ne_true)])
      return
    if lhs.isConstOf ``Bool.true && rhs.isConstOf ``Bool.false then
      closeMainGoal `phys_bool_absurd
        (← mkAppOptM ``absurd #[none, some (← getMainTarget), some (← mkAppM ``Eq.symm #[ld.toExpr]),
          some (mkConst ``Bool.false_ne_true)])
      return
  throwError "phys_bool_absurd: no contradictory branch test"

/-- A bound between machine-word literals, by `simp`. -/
elab "phys_arith" : tactic => do
  let tgt ← whnfR (← getMainTarget)
  unless tgt.isAppOfArity ``LE.le 4 do throwError "phys_arith: not a bound"
  evalTactic (← `(tactic| (simp; done)))

/-- A spine buffer prefix in range from a longer one in range. -/
elab "phys_bufIn" : tactic => do
  unless (← getMainTarget).isAppOf ``BufIn do throwError "phys_bufIn: not a buffer prefix"
  evalTactic (← `(tactic| first
    | exact BufIn.zero
    | (refine BufIn.mono ?_ ?_ <;> first | assumption | phys_arith)))

/-- Close one part of a split carrier obligation by a fact, a store-update lemma, or a case split. -/
macro "phys_close_leaf" : tactic =>
  `(tactic| first | assumption | exact True.intro | rfl | exact ⟨_, by assumption⟩ | with_reducible solve_by_elim (maxDepth := 3) | with_reducible solve_by_elim (maxDepth := 5) [VecTermsIn.update, StoreTermsIn.vecTermsIn, StoreTermsIn.localsIn] | (split <;> simp only [implies_true, forall_const, true_and, and_true, KeepsPhys.keeps] <;> done) | (dsimp only; with_reducible solve_by_elim (maxDepth := 6) [vecTermsIn_index_mut_update, locals_push_in, StoreTermsIn.vecTermsIn, StoreTermsIn.localsIn]) | with_reducible solve_by_elim (maxDepth := 6) [And.left, And.right, Eq.symm, SliceIn.mem] | phys_bufIn | phys_arith | (intro c hc; rcases c with ⟨_, _, _, _⟩; dsimp only at hc ⊢; first | exact hc | (casesm* _ ∧ _; repeat' first | assumption | apply And.intro)))

/-- Project the invariant of a returned engine without simplifying unrelated
calls, cursor equations or arithmetic hypotheses. -/
private partial def collectCarrier (heads : Array Name) (h ty : Expr) (facts : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  let facts := facts.push (ty,h)
  unless ty.isAppOf ``And || heads.any ty.isAppOf do return facts
  let ty ← whnf ty
  unless ty.isAppOf ``And do return facts.push (ty,h)
  let facts ← collectCarrier heads (mkProj ``And 0 h) ty.appFn!.appArg! facts
  collectCarrier heads (mkProj ``And 1 h) ty.appArg! facts

private theorem emptyCarrier {α : Type} (P : α → Prop) :
    ∀ x, (none : Option α) = some x → P x := by
  intro _ h
  cases h

private theorem presentCarrier {α : Type} (P : α → Prop) (x : α) (h : P x) :
    ∀ y, some x = some y → P y := by
  intro _ e
  cases e
  exact h

private def optionCarrier? (w : Expr) : MetaM (Option (Expr × Expr)) := do
  unless w.isForall && w.bindingBody!.isForall do return none
  let body := w.bindingBody!
  let some (_, lhs, rhs) := body.bindingDomain!.eq? | return none
  unless rhs.isAppOf ``Option.some && rhs.appArg! == .bvar 0 && !lhs.hasLooseBVars &&
      !body.bindingBody!.hasLooseBVar 0 do return none
  return some (← whnf lhs, mkLambda w.bindingName! .default w.bindingDomain! (body.bindingBody!.lowerLooseBVars 1 1))

private partial def directCarrier (facts : Array (Expr × Expr)) (ty : Expr) : MetaM (Option Expr) := do
  if let some (_, h) := facts.find? (fun (t, _) => t == ty) then return some h
  let w ← whnf ty
  if w.isConstOf ``True then return some (mkConst ``True.intro)
  if let some (_, a, b) := w.eq? then
    if ← isDefEq a b then return some (← mkEqRefl a)
  if let some (o, p) ← optionCarrier? w then
    if o.isAppOf ``Option.none then return some (mkApp2 (mkConst ``emptyCarrier) w.bindingDomain! p)
    if o.isAppOf ``Option.some then
      if let some h ← directCarrier facts (p.beta #[o.appArg!]) then
        return some (mkApp4 (mkConst ``presentCarrier) w.bindingDomain! p o.appArg! h)
  for (t,h) in facts do
    if ← isDefEq t ty then return some h
  if w.isAppOf ``And then
    let some l ← directCarrier facts w.appFn!.appArg! | return none
    let some r ← directCarrier facts w.appArg! | return none
    return some (mkApp4 (mkConst ``And.intro) w.appFn!.appArg! w.appArg! l r)
  return none

/-- Split returned pairs at the bind so that cases on the first field refine
the call equation and the carrier hypothesis together. -/
private theorem bindPairStep {α β γ : Type} {a : Result (α × β)} {k : α × β → Result γ} {out : γ}
    (P : Prop) (h : Aeneas.Std.bind a k = .ok out)
    (step : ∀ x y, a = .ok (x, y) → k (x, y) = .ok out → P) : P := by
  obtain ⟨⟨x, y⟩, hx, hr⟩ := EvaluatorFrame.bindEqOk h
  exact step x y hx hr

def advanceCarrier (call : Ident) : TacticM Bool := withMainContext do
  let decl ← getLocalDeclFromUserName call.getId
  let some (_, lhs, _) := decl.type.eq? | return false
  if lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind then
    let x := lhs.appFn!.appArg!.consumeMData
    if x.getAppFn.isConst && !x.isAppOf ``ite && !x.isAppOf ``dite &&
        !x.isAppOf ``Result.ok && !x.isAppOf ``Aeneas.Std.uncurry &&
        !x.isAppOf ``Aeneas.Std.bind && !x.isAppOf ``Bind.bind && !(← isMatcherApp x) then
      let t ← whnfR (← inferType x)
      if t.isAppOf ``Result && t.appArg!.isAppOf ``Prod then
        let g ← getMainGoal
        let pf ← mkAppM ``bindPairStep #[← g.getType, decl.toExpr]
        let sub ← mkFreshExprSyntheticOpaqueMVar (← inferType pf).bindingDomain!
        g.assign (mkApp pf sub)
        let (_, g) ← sub.mvarId!.introN 3
        let g ← g.clear decl.fvarId
        let (_, g) ← g.intro call.getId
        replaceMainGoal [g]
        return true
  EvaluatorFrame.advance call

def directFrame (heads : Array Name) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← getMainTarget)
  for ld in ← getLCtx do
    if ld.type == target then
      goal.assign ld.toExpr
      replaceMainGoal []
      return
  let mut facts := #[]
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    if let some (_, _, rhs) := ld.type.eq? then
      if rhs.isAppOf ``Result.ok then continue
    unless ld.type.isAppOf ``And || heads.any ld.type.isAppOf || ld.type.isAppOf ``Eq || (← isProp ld.type) do continue
    let (pf, ty) ← if ld.userName.toString.startsWith "joinedFrame" then
        EvaluatorFrame.projectJoined heads[0]! ld
      else pure (ld.toExpr, ld.type)
    facts ← collectCarrier heads pf ty facts
  -- A writeback preserves a closure when applied to a preserved input.
  for (ty, h) in facts do
    unless ty.isAppOf heads[0]! && (ty.getArg! 0).isForall do continue
    let fn := ty.appArg!
    let some app := target.find? (fun e => e.isApp && e.appFn! == fn) | continue
    let rule ← whnf ty
    unless rule.isForall do continue
    let step := rule.bindingBody!.instantiate1 app.appArg!
    unless step.isForall do continue
    let some arg ← directCarrier facts step.bindingDomain! | continue
    facts ← collectCarrier heads (mkApp2 h app.appArg! arg) (step.bindingBody!.instantiate1 arg) facts
  let some proof ← directCarrier facts target | throwError "expected a projected fact"
  (← getMainGoal).assign proof
  replaceMainGoal []

elab "phys_direct" : tactic => directFrame #[``KeepsPhys.keeps, ``EngineCore]

/-- Close a carrier obligation from the facts in context: unfold carriers, split conjunctions in the
facts and in the goal, and close each part by a fact. -/
macro "phys_close_core" : tactic =>
  `(tactic| first
    | phys_direct
    | assumption
    | phys_bool_absurd
    | phys_arith
    | phys_bufIn
    | with_reducible rfl
    | (phys_clear_calls
       try phys_subst_small
       try phys_split_pairs
       phys_unfold_rel
       try casesm* _ ∧ _, ∃ _, _
       try phys_subst_small
       try phys_subst_fields
       try casesm* _ ∧ _, ∃ _, _
       repeat' first | assumption | rfl | apply And.intro
       all_goals phys_close_leaf))

/-- The parts of a carrier obligation `phys_close_core` leaves open, for error reports. -/
def physResidue (g : MVarId) : TacticM MessageData := do
  let saved ← saveState
  setGoals [g]
  try
    evalTactic (← `(tactic| phys_clear_calls))
    evalTactic (← `(tactic| try phys_subst_small))
    evalTactic (← `(tactic| try phys_split_pairs))
    evalTactic (← `(tactic| phys_unfold_rel))
    evalTactic (← `(tactic| try casesm* _ ∧ _, ∃ _, _))
    evalTactic (← `(tactic| try phys_subst_small))
    evalTactic (← `(tactic| try phys_subst_fields))
    evalTactic (← `(tactic| try casesm* _ ∧ _, ∃ _, _))
    evalTactic (← `(tactic| repeat' first | assumption | rfl | apply And.intro))
    evalTactic (← `(tactic| all_goals try phys_close_leaf))
  catch _ => pure ()
  let gs ← getGoals
  let mut msg : MessageData := m!""
  if let some g0 := gs.head? then
    msg := msg ++ m!"\n  first open goal:\n{← ppGoal g0}"
  for g' in gs do
    let tgt ← g'.withContext do instantiateMVars (← g'.getType)
    msg := msg ++ m!"\n  open: {← g'.withContext (ppExpr tgt)}"
  saved.restore
  return msg

/-- `phys_close_core`, and a failure converted from a message or an error. -/
macro "phys_close" : tactic =>
  `(tactic| first
    | (intro f hf
       first
       | exact failure_str_fact _ hf
       | exact failure_string_fact _ hf
       | (apply failure_error_fact _ hf; phys_close_core)
       | (apply failure_same_fact _ hf; phys_close_core))
    | phys_close_core)

/-- The heads of framed calls whose fact lemmas add to their frames. -/
def physFactWithFrameHeads : Array Name := #[``nbe.View.peel_apps_from]

/-- The extra facts supported by each returned call. -/
def physFactLemmas (call : Expr) : Array Name :=
  match call.getAppFn.constName?.getD .anonymous with
  | ``core.convert.Into.into | `Aeneas.Std.core.convert.IntoFrom.into | `core.convert.IntoFrom.into =>
    #[``failure_str_fact, ``failure_string_fact, ``failure_error_fact, ``failure_same_fact,
      ``diagnostic_str_fact, ``diagnostic_string_fact, ``error_str_fact, ``error_string_fact]
  | ``nbe.View.impl.packed => #[``view_packed_fact]
  | ``alloc.vec.Vec.index => #[``slot_index_fact]
  | ``scope_backend.PackedKind.Insts.CoreCmpPartialEqPackedKind.eq =>
    #[``packed_kind_eq_fact, ``packed_kind_eq_or_fact]
  | ``core.result.Result.map => #[``result_map_ty_fact]
  | ``core.slice.Slice.get => #[``locals_get_fact]
  | ``scope_backend.PackedNode.impl.kind => #[``packed_kind_fact]
  | ``scope_backend.PackedNode.binary => #[``packed_binary_fact]
  | ``Aeneas.Std.Array.update => #[``array_update_bufIn_fact]
  | ``nbe.View.peel_apps_from => #[``peel_bounds_fact]
  | ``Aeneas.Std.Slice.index_usize => #[``slice_index_mem_fact]
  | ``core.slice.index.Slice.index =>
    if let some inst := call.getAppArgs[3]? then
      if inst.isAppOfArity ``core.slice.index.SliceIndexRangeToUsizeSlice 1 then
        let element := inst.appArg!
        if element.isConstOf ``U32 || (element.isAppOfArity ``UScalar 1 &&
            element.appArg!.isConstOf ``UScalarTy.U32) then
          #[``slice_prefix_in_fact]
        else #[]
      else #[]
    else #[]
  | _ => #[]

/-- The phys frame of a call: the induction hypothesis for the recursive call, or the proved frame
of the callee. -/
def physFrameOf (loop ih : Option Expr) (fn : Expr) (args : Array Expr) (t : Expr) :
    MetaM (Option (Expr × Array Expr)) := do
  if loop == some fn then
    return ih.map fun i => (i, args)
  let some n := fn.constName? | return none
  let frameName := n ++ `phys_kept
  unless (← getEnv).contains frameName do return none
  let args := physFrameArgs args (← physFrameParameters n)
  let lvls := if (← getConstInfo frameName).levelParams.length == fn.constLevels!.length then
    fn.constLevels! else []
  return some (mkConst frameName lvls, #[t] ++ args)

/-- Apply a frame or fact lemma to a returned call and record its conclusion. -/
def physRecordFact (proof : Expr) (close : MVarId → TacticM Unit) : TacticM Unit := do
  let g ← getMainGoal
  let (newGoal, obligations) ← withMainContext do
    let ty ← inferType proof
    let (mvars, _, concl) ← forallMetaTelescope ty
    let full := mkAppN proof mvars
    let factName ← mkFreshUserName `physFact
    let g' ← g.assert factName concl full
    let (_, g'') ← g'.intro1P
    return (g'', mvars.map Expr.mvarId!)
  for ob in obligations do
    setGoals [ob]
    close ob
  setGoals [newGoal]

/-- Discharge the required premises of a frame, reporting the first open obligation. -/
def physAssertFact (proof : Expr) : TacticM Unit :=
  physRecordFact proof fun ob => do
    let saved ← saveState
    try evalTactic (← `(tactic| phys_close))
    catch _ =>
      saved.restore
      let shown ← withMainContext do ppExpr (← instantiateMVars (← ob.getType))
      let residue ← physResidue ob
      let decl ← Term.getDeclName?
      throwError "[{decl}] phys obligation not discharged: {shown}{residue}"

/-- Buffer and slice facts are available only when the caller's handles are already in range.
Look for those premises among the range facts of the current branch. -/
macro "phys_close_range" : tactic =>
  `(tactic| first
    | with_reducible assumption
    | with_reducible rfl
    | phys_arith
    | phys_bufIn
    | (phys_clear_calls
       try phys_subst_small
       try phys_split_pairs
       phys_unfold_rel
       try casesm* _ ∧ _, ∃ _, _
       try phys_subst_small
       try phys_subst_fields
       try casesm* _ ∧ _, ∃ _, _
       first | with_reducible assumption
             | with_reducible solve_by_elim (maxDepth := 2)))

/-- Record the first available fact about a returned call. -/
def physAddCallFact (call : Expr) (t : Expr) (h : FVarId) : TacticM Unit := do
  for lem in physFactLemmas call do
    let saved ← saveState
    let applied ← try
      let proof ← withMainContext do mkAppM lem #[t, .fvar h]
      physRecordFact proof fun _ => do
        if lem == ``array_update_bufIn_fact || lem == ``peel_bounds_fact || lem == ``slice_prefix_in_fact then
          evalTactic (← `(tactic| phys_close_range))
        else
          evalTactic (← `(tactic| phys_close))
      pure true
    catch _ =>
      saved.restore
      pure false
    if applied then break

/-- For a kept function `f` (a closure rebuilder) and a kept `x`, record that `f x` is kept, for each
application `f x` in the goal. -/
def physApplyBackFrames : TacticM Unit := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  for ld in ← getLCtx do
    if ld.isImplementationDetail then continue
    let ty ← instantiateMVars ld.type
    unless ty.isAppOfArity ``KeepsPhys.keeps 4 do continue
    let f := ty.appArg!
    unless f.isFVar do continue
    unless (← whnfR (← inferType f)).isForall do continue
    let found ← IO.mkRef (#[] : Array Expr)
    forEachExpr tgt fun e => do
      if e.isApp && e.appFn! == f then found.modify (·.push e.appArg!)
    for x in ← found.get do
      let hb ← Term.exprToSyntax ld.toExpr
      let xs ← Term.exprToSyntax x
      evalTactic (← `(tactic| try have := $hb $xs (by assumption)))

/-- Record, for each returned call of the body, what its frame concludes, discharging the carrier
obligations of its arguments from the facts already recorded; a call without a frame contributes
what the first applicable fact lemma concludes. -/
def physHelperFacts (loopName ihName : Name) (recursive : Bool) (t ht : Expr) : TacticM Unit := do
  let loop ← if recursive then withMainContext do pure (some (← getLocalDeclFromUserName loopName).toExpr) else pure none
  let ih ← if recursive then withMainContext do pure (some (← getLocalDeclFromUserName ihName).toExpr) else pure none
  let hyps ← withMainContext do return (← getLCtx).getFVarIds
  for h in hyps do
    let info ← withMainContext do
      let some ld := (← getLCtx).find? h | return none
      let ty ← instantiateMVars ld.type
      let some (_, lhs, rhs) := ty.eq? | return none
      unless rhs.isAppOf ``Result.ok do return none
      let lhs := lhs.consumeMData
      return some (lhs, rhs)
    let some (lhs, rhs) := info | continue
    let frame ← withMainContext do physFrameOf loop ih lhs.getAppFn lhs.getAppArgs t
    if let some (frame, args) := frame then
      physAssertFact (mkApp3 (mkAppN frame args) rhs.appArg! (.fvar h) ht)
    -- a fact lemma adds what the frame does not say: for a call without a frame, or one whose
    -- frame leaves out a handle range it returns
    let head := lhs.getAppFn.constName?.getD .anonymous
    if frame.isNone || physFactWithFrameHeads.contains head then
      physAddCallFact lhs t h

private theorem physReturn {α : Type} [KeepsPhys α] {x y : α}
    (t : term.Terms) (h : Result.ok x = Result.ok y) (hx : KeepsPhys.keeps t x) :
    KeepsPhys.keeps t y := by
  cases Result.ok_injective h
  exact hx

def exposePhysReturn (call : Ident) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let decl ← getLocalDeclFromUserName call.getId
  let some (_, lhs, rhs) := decl.type.eq? | return
  let lhs := lhs.headBeta.consumeMData
  let target ← g.getType
  if lhs.isAppOf ``Result.ok && target.isAppOf ``KeepsPhys.keeps && target.appArg! == rhs.appArg! then
    let pf := mkAppN (mkConst ``physReturn)
      #[target.getArg! 0, target.getArg! 1, lhs.appArg!, rhs.appArg!, target.getArg! 2, decl.toExpr]
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp target.appFn! lhs.appArg!)
    g.assign (mkApp pf m)
    replaceMainGoal [m.mvarId!]
  else
    evalTactic (← `(tactic| try cases Result.ok_injective $call:ident))

def finishPhys (call : Ident) (loopName ihName : Name) (recursive : Bool) : TacticM Unit := do
  if ← EvaluatorFrame.closeImpossible call then return
  let (t, ht) ← withMainContext do
    let mut found := none
    for ld in ← getLCtx do
      let ty ← instantiateMVars ld.type
      if ty.isAppOf ``Layered.Stateful.TermsPhysOK then found := some (ty.appArg!, ld.toExpr)
    let some r := found | throwError "no TermsPhysOK hypothesis"
    pure r
  physHelperFacts loopName ihName recursive t ht
  exposePhysReturn call
  let saved ← saveState
  try evalTactic (← `(tactic| phys_close))
  catch _ =>
    saved.restore
    let residue ← physResidue (← getMainGoal)
    throwError "phys goal not closed:{residue}"

elab "finish_phys_external " call:ident : tactic => finishPhys call `_ `_ false
elab "finish_phys_loop " call:ident loop:ident ih:ident : tactic => finishPhys call loop.getId ih.getId true

theorem phys_bind {α β : Type} [KeepsPhys α] [KeepsPhys β] {t : term.Terms} {a : Result α}
    {k : α → Result β} {out : β} (call : Aeneas.Std.bind a k = .ok out)
    (bound : ∀ v, a = .ok v → KeepsPhys.keeps t v)
    (then_ : ∀ v, KeepsPhys.keeps t v → k v = .ok out → KeepsPhys.keeps t out) :
    KeepsPhys.keeps t out := by
  obtain ⟨v, h, h'⟩ := bind_eq_ok call
  exact then_ v (bound v h) h'

elab "walk_phys_external " call:ident : tactic =>
  EvaluatorFrame.walk call (do evalTactic (← `(tactic| refine phys_bind $call:ident ?_ ?_)))
    (finishPhys call `_ `_ false) 500

elab "walk_phys_loop " call:ident loop:ident ih:ident : tactic =>
  EvaluatorFrame.walk call (do evalTactic (← `(tactic| refine phys_bind $call:ident ?_ ?_)))
    (finishPhys call loop.getId ih.getId true) 500

elab "derive_phys_frame " fn:ident : command => do
  let declName ← liftTermElabM (realizeGlobalConstNoOverloadWithInfo fn)
  let frameType := mkIdent (declName ++ `PhysFrame)
  let theoremName := mkIdent (declName ++ `phys_kept)
  let recursive ← liftTermElabM do
    Leap.Refinement.Fixpoint.singletonFixpoint (← getEnv) declName
  elabCommand (← `(command| helper_phys_type $fn))
  if recursive then
    elabCommand (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intro t
        intro_fixed_phys $fn
        partial_induct $fn
        intro loop ih
        intros
        name_phys_call call
        try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary, scope_backend.PackedNode.impl.kind, core.option.Option.as_mut, core.option.Option.as_ref, core.option.Option.take] at call
        walk_phys_loop call loop ih))
  else
    elabCommand (← `(command|
      theorem $theoremName:ident : $frameType := by
        unfold $frameType
        intro t
        intros
        name_phys_call call
        unfold $fn at call
        try simp only [scope_backend.PackedNode.binary, scope_backend.PackedNode.unary, scope_backend.PackedNode.impl.kind, core.option.Option.as_mut, core.option.Option.as_ref, core.option.Option.take] at call
        walk_phys_external call))

theorem vec_push_val_phys {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') : v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h; simp
  · simp at h

/-- Pushing a value whose handles are in range keeps every slot in range. -/
theorem StoreTermsIn.push_val {s : nbe.Store} {sc : scope_backend.Storage} {sl : nbe.Slot}
    {v : alloc.vec.Vec nbe.Slot} (h : StoreTermsIn s sc) (hsl : ValTermsIn (termLen sc) sl.val)
    (hv : alloc.vec.Vec.push s.vals sl = .ok v) : StoreTermsIn { s with vals := v } sc := by
  refine ⟨fun i slot hi => ?_, h.2⟩
  simp only [vec_push_val_phys hv] at hi
  by_cases hlt : i < s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hi
    exact h.1 i slot hi
  · rw [List.getElem?_append_right (by omega)] at hi
    have h0 : i - s.vals.val.length = 0 := by
      cases hk : i - s.vals.val.length with
      | zero => rfl
      | succ k => rw [hk] at hi; simp at hi
    rw [h0] at hi
    simp at hi
    subst hi
    exact hsl

helper_phys_type Kernel.nbe.Engine.push
/-- `Engine::push` writes one value slot, keeping the store in range when the value is. -/
theorem Kernel.nbe.Engine.push.phys_kept : Kernel.nbe.Engine.push.PhysFrame := by
  unfold Kernel.nbe.Engine.push.PhysFrame
  intro t self val out h _ hself hval
  unfold nbe.Engine.push at h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨sl, hsl, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold nbe.Slot.new at hsl
  cases Result.ok_injective hsl
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  exact ⟨trivial, het, StoreTermsIn.push_val hst hval hv, hloc, hp, hx, hf⟩

/-- `Engine::fail` records a converted failure; it stays in range when the conversion's output does. -/
theorem Kernel.nbe.Engine.fail.phys_kept (t : term.Terms) {T1 : Type}
    (inst : core.convert.Into T1 nbe.Failure) (self : nbe.Engine) (failure : T1) (out : nbe.Fail × nbe.Engine)
    (h : nbe.Engine.fail inst self failure = .ok out) (_ : TermsPhysOK t) (hself : KeepsPhys.keeps t self)
    (hconv : ∀ f, inst.into failure = .ok f → FailureExprPhysOK f t.scope) : KeepsPhys.keeps t out := by
  unfold nbe.Engine.fail at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨het, hst, hloc, hp, hx, _⟩ := hself
  exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by cases Option.some.inj hf'; exact hconv f hf⟩

derive_phys_frame Kernel.nbe.region.Engine.insert_nat_id
derive_phys_frame Kernel.nbe.region.Engine.insert_head
derive_phys_frame Kernel.nbe.region.Engine.set_whnf
derive_phys_frame Kernel.nbe.region.Engine.set_red
derive_phys_frame Kernel.nbe.region.Engine.insert_literal
derive_phys_frame Kernel.nbe.region.Engine.insert_subst_id
derive_phys_frame Kernel.nbe.region.Engine.insert_var
derive_phys_frame Kernel.nbe.region.Engine.insert_sort
derive_phys_frame Kernel.nbe.region.Engine.insert_eval_region
derive_phys_frame Kernel.nbe.region.Engine.insert_closure
derive_phys_frame Kernel.nbe.region.Engine.insert_unfolded
derive_phys_frame Kernel.nbe.Store.record_congruence
derive_phys_frame Kernel.nbe.region.Engine.record_congruence_region
derive_phys_frame Kernel.nbe.region.Engine.insert_conv_verdict
derive_phys_frame Kernel.nbe.region.Engine.insert_prop
derive_phys_frame Kernel.nbe.region.Engine.insert_checked
derive_phys_frame Kernel.nbe.region.Engine.insert_type
derive_phys_frame Kernel.nbe.region.Engine.insert_infer
derive_phys_frame Kernel.nbe.region.Engine.record_expensive_whnf
derive_phys_frame Kernel.nbe.region.Engine.set_domain

derive_phys_frame Kernel.nbe.Engine.view
derive_phys_frame Kernel.nbe.Engine.fresh
derive_phys_frame Kernel.error.Diagnostic.new
derive_phys_frame Kernel.error.Diagnostic.resource
derive_phys_frame Kernel.limits.exceeded
derive_phys_frame Kernel.limits.Budget.beat
derive_phys_frame Kernel.nbe.Engine.fail_str
helper_phys_type Kernel.nbe.Engine.heartbeat
theorem Kernel.nbe.Engine.heartbeat.phys_kept : Kernel.nbe.Engine.heartbeat.PhysFrame := by
  intro t en out run ht held
  unfold nbe.Engine.heartbeat at run
  obtain ⟨⟨r, b⟩, beat, run⟩ := bind_eq_ok run
  have kept : KeepsPhys.keeps t { en with budget := b } := held
  have result := (limits.Budget.beat.phys_kept t en.budget (r, b) beat ht).1
  cases r with
  | Ok _ =>
    cases Result.ok_injective run
    exact ⟨trivial, kept⟩
  | Err err =>
    obtain ⟨⟨f, en'⟩, failed, run⟩ := bind_eq_ok run
    cases Result.ok_injective run
    exact ⟨trivial, (nbe.Engine.fail.phys_kept t _ _ _ _ failed ht kept
      (fun _ h => failure_error_fact t h result)).2⟩
derive_phys_frame Kernel.nbe.Engine.fail_depth_limit
derive_phys_frame Kernel.nbe.Engine.charge_probe
derive_phys_frame Kernel.nbe.Engine.level_eq
derive_phys_frame Kernel.nbe.Engine.nat
derive_phys_frame Kernel.nbe.Engine.neutral_apply_head_inner
derive_phys_frame Kernel.nbe.Engine.neutral_apply_head_scratch
derive_phys_frame Kernel.nbe.Engine.neutral_apply_head
derive_phys_frame Kernel.nbe.Engine.neutral_apply_slice_inner
derive_phys_frame Kernel.nbe.Engine.neutral_apply_slice_scratch
derive_phys_frame Kernel.nbe.Engine.neutral_apply_slice
derive_phys_frame Kernel.nbe.Engine.apply_many_loop0_loop0
derive_phys_frame Kernel.nbe.Engine.intern_frame_one_inner
derive_phys_frame Kernel.nbe.Engine.intern_frame_one_scratch
derive_phys_frame Kernel.nbe.Engine.intern_frame_one
derive_phys_frame Kernel.nbe.Engine.intern_frame_inner
derive_phys_frame Kernel.nbe.Engine.intern_frame_scratch
derive_phys_frame Kernel.nbe.Engine.intern_frame
derive_phys_frame Kernel.nbe.Engine.sparse_key_loop1_loop0
derive_phys_frame Kernel.nbe.Engine.prune_sparse_loop0_loop0
derive_phys_frame Kernel.nbe.Engine.prune_sparse_loop0_loop1
derive_phys_frame Kernel.nbe.Engine.sparse_frame
derive_phys_frame Kernel.nbe.Engine.prune_sparse_loop0
derive_phys_frame Kernel.nbe.Engine.prune_sparse
derive_phys_frame Kernel.nbe.Engine.neutral_proj
derive_phys_frame Kernel.nbe.Engine.import_level
derive_phys_frame Kernel.nbe.Engine.subst_level
derive_phys_frame Kernel.nbe.Engine.sort
derive_phys_frame Kernel.nbe.Engine.const_levels_loop
derive_phys_frame Kernel.nbe.Engine.list
derive_phys_frame Kernel.nbe.Engine.const_levels
derive_phys_frame Kernel.nbe.Engine.subst_list_loop
derive_phys_frame Kernel.nbe.Engine.subst_list
derive_phys_frame Kernel.nbe.Engine.constant
derive_phys_frame Kernel.nbe.Engine.named
derive_phys_frame Kernel.nbe.Engine.impl.string_expansion_supported
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop0
derive_phys_frame Kernel.nbe.Engine.binds_unused
derive_phys_frame Kernel.nbe.Engine.conv_loop
derive_phys_frame Kernel.nbe.Engine.nat_predecessor
derive_phys_frame Kernel.nbe.Engine.levels_eq_loop
derive_phys_frame Kernel.nbe.Engine.levels_eq
derive_phys_frame Kernel.nbe.Engine.same_head
derive_phys_frame Kernel.nbe.Engine.neutral_apply
derive_phys_frame Kernel.nbe.Engine.absent_arguments
derive_phys_frame Kernel.nbe.Engine.absent_pair_loop
derive_phys_frame Kernel.nbe.Engine.absent_pair
derive_phys_frame Kernel.nbe.Engine.congruent_chain_loop0_loop0
derive_phys_frame Kernel.nbe.Engine.congruent_chain_loop0
derive_phys_frame Kernel.nbe.Engine.congruent_chain
derive_phys_frame Kernel.nbe.Engine.pi_uses_binder
derive_phys_frame Kernel.nbe.Engine.eval_const_head
derive_phys_frame Kernel.nbe.Engine.native_count
derive_phys_frame Kernel.nbe.Engine.oversized_nat
derive_phys_frame Kernel.error.ErrorDiagnostic.with_presentation
derive_phys_frame Kernel.error.ErrorDiagnostic.structured
derive_phys_frame Kernel.nbe.Engine.extend_inner_loop
derive_phys_frame Kernel.nbe.Engine.exact_vars_loop0
derive_phys_frame Kernel.nbe.Engine.closed_loop_loop
derive_phys_frame Kernel.nbe.LookupErr.into_failure
helper_phys_type Kernel.nbe.diagnostic.Engine.diagnostic'
theorem Kernel.nbe.diagnostic.Engine.diagnostic'.phys_kept :
    Kernel.nbe.diagnostic.Engine.diagnostic'.PhysFrame := by
  intro t self kind out h ht hself hkind
  unfold nbe.diagnostic.Engine.diagnostic' at h
  obtain ⟨state, -, h⟩ := bind_eq_ok h
  exact Kernel.nbe.Engine.fail.phys_kept t _ _ _ _ h ht hself
    (fun f hf => failure_same_fact t hf ⟨hkind, fun b hb => by
      change b ∈ [] at hb
      cases hb⟩)
derive_phys_frame Kernel.nbe.Engine.fail_lookup
derive_phys_frame Kernel.nbe.Engine.lookup
derive_phys_frame Kernel.nbe.Engine.extend_inner
derive_phys_frame Kernel.nbe.Engine.extend_scratch
derive_phys_frame Kernel.nbe.Engine.extend
derive_phys_frame Kernel.nbe.Engine.eval_under_args_mut_loop
derive_phys_frame Kernel.nbe.Engine.exact_vars
derive_phys_frame Kernel.nbe.Engine.complete_env_loop0
derive_phys_frame Kernel.env.Environment.unknown_constant
derive_phys_frame Kernel.nbe.Engine.unknown_decl
derive_phys_frame Kernel.nbe.Engine.decl
derive_phys_frame Kernel.nbe.Engine.never_zero
derive_phys_frame Kernel.nbe.Engine.projection_error
derive_phys_frame Kernel.nbe.Engine.closed_loop
derive_phys_frame Kernel.nbe.Engine.closed
derive_phys_frame Kernel.nbe.Engine.literal
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop0
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop2_loop1
derive_phys_frame Kernel.nbe.Engine.same_closure
derive_phys_frame Kernel.nbe.Engine.apply_stuck
derive_phys_frame Kernel.nbe.Engine.check_proj_opaque
derive_phys_frame Kernel.nbe.Engine.same_opaque_atom_loop
derive_phys_frame Kernel.nbe.Engine.same_opaque_atom
derive_phys_frame Kernel.nbe.Engine.value_type_expected
derive_phys_frame Kernel.nbe.Engine.subst_root
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop0
derive_phys_frame Kernel.nbe.Engine.infer_compound_loop1_loop1_loop1
derive_phys_frame Kernel.nbe.Engine.eval_lam_args_loop0_loop0
derive_phys_frame Kernel.nbe.Engine.major_function_expected

helper_phys_type Kernel.nbe.diagnostic.Engine.binder_failure
theorem Kernel.nbe.diagnostic.Engine.binder_failure.phys_kept :
    Kernel.nbe.diagnostic.Engine.binder_failure.PhysFrame := by
  unfold Kernel.nbe.diagnostic.Engine.binder_failure.PhysFrame
  intro t self dom out h _ hself
  unfold nbe.diagnostic.Engine.binder_failure at h
  obtain ⟨state, -, h⟩ := bind_eq_ok h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  simp only [core.option.Option.as_mut] at h
  rcases hfo : self.failure with _ | f
  · rw [hfo] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨trivial, het, hst, hloc, hp, hx, fun f hf' => by simp at hf'⟩
  · rw [hfo] at h
    simp only [bind_ok] at h
    cases f with
    | Error a =>
      cases Result.ok_injective h
      exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
        simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩
    | Diagnostic d =>
      obtain ⟨v, pushed, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
        simp only [Option.getD_some, Option.some.injEq] at hf'
        subst hf'
        obtain ⟨kind, binders⟩ := hf _ hfo
        refine ⟨kind, fun b hb => ?_⟩
        change b ∈ v.val at hb
        rw [vec_push_val_phys pushed, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact binders b hb
        · intro e he
          cases he⟩

helper_phys_type Kernel.nbe.diagnostic.Engine.source_binder
theorem Kernel.nbe.diagnostic.Engine.source_binder.phys_kept :
    Kernel.nbe.diagnostic.Engine.source_binder.PhysFrame := by
  unfold Kernel.nbe.diagnostic.Engine.source_binder.PhysFrame
  intro t self binder out h _ hself hbinder
  unfold nbe.diagnostic.Engine.source_binder at h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  simp only [core.option.Option.as_mut] at h
  rcases hfo : self.failure with _ | f
  · rw [hfo] at h
    simp only [bind_ok] at h
    cases Result.ok_injective h
    exact ⟨trivial, het, hst, hloc, hp, hx, fun f hf' => by simp at hf'⟩
  · rw [hfo] at h
    simp only [bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases f with
    | Error a =>
      dsimp only at h
      cases Result.ok_injective h
      exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
        simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩
    | Diagnostic d =>
      dsimp only at h
      split at h
      · simp only [lift, bind_ok] at h
        obtain ⟨⟨⟨ds, v, o⟩, back⟩, indexed, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
          simp only [Option.getD_some, Option.some.injEq] at hf'
          subst hf'
          obtain ⟨kind, binders⟩ := hf _ hfo
          refine ⟨kind, fun b hb => ?_⟩
          rcases Layered.Nbe.vec_index_mut_mem indexed _ b hb with rfl | hb
          · intro e he
            cases Option.some.inj he
            exact hbinder
          · exact binders b hb⟩
      · cases Result.ok_injective h
        exact ⟨trivial, het, hst, hloc, hp, hx, fun f' hf' => by
          simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩

helper_phys_type Kernel.nbe.Engine.take_error_if_msg
theorem Kernel.nbe.Engine.take_error_if_msg.phys_kept :
    Kernel.nbe.Engine.take_error_if_msg.PhysFrame := by
  unfold Kernel.nbe.Engine.take_error_if_msg.PhysFrame
  intro t self expected out h _ hself
  unfold nbe.Engine.take_error_if_msg at h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  simp only [core.option.Option.as_ref, core.option.Option.take, bind_ok] at h
  rcases hfo : self.failure with _ | f
  · rw [hfo] at h
    cases Result.ok_injective h
    exact ⟨fun a ha => (by cases ha), het, hst, hloc, hp, hx, hf⟩
  · rw [hfo] at h
    cases f with
    | Diagnostic d =>
      cases Result.ok_injective h
      exact ⟨fun a ha => (by cases ha), het, hst, hloc, hp, hx, hf⟩
    | Error a =>
      have ha : ErrorNoStorage a := hf _ hfo
      obtain ⟨ke, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · cases Result.ok_injective h
        exact ⟨fun a' ha' => (by cases ha'; exact ha), het, hst, hloc, hp, hx, fun f hf' => by cases hf'⟩
      · cases Result.ok_injective h
        exact ⟨fun a ha => (by cases ha), het, hst, hloc, hp, hx, hf⟩

helper_phys_type Kernel.nbe.diagnostic.Engine.replace_invalid_proj
theorem Kernel.nbe.diagnostic.Engine.replace_invalid_proj.phys_kept :
    Kernel.nbe.diagnostic.Engine.replace_invalid_proj.PhysFrame := by
  unfold Kernel.nbe.diagnostic.Engine.replace_invalid_proj.PhysFrame
  intro t self env1 e out h _ hself he
  unfold nbe.diagnostic.Engine.replace_invalid_proj at h
  obtain ⟨state, -, h⟩ := bind_eq_ok h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hself
  simp only [core.option.Option.as_mut] at h
  rcases hfo : self.failure with _ | f
  · rw [hfo] at h
    simp only [bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases Result.ok_injective h
    exact ⟨het, hst, hloc, hp, hx, fun f hf' => by simp at hf'⟩
  · rw [hfo] at h
    simp only [bind_ok] at h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases f with
    | Error a =>
      dsimp only at h
      cases Result.ok_injective h
      exact ⟨het, hst, hloc, hp, hx, fun f' hf' => by
        simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩
    | Diagnostic d =>
      dsimp only at h
      split at h
      · rename_i x e1 heqk
        obtain ⟨v, cleared, h⟩ := bind_eq_ok h
        have empty : v.val = [] := by
          unfold alloc.vec.Vec.clear at cleared
          cases Result.ok_injective cleared
          rfl
        cases Result.ok_injective h
        exact ⟨het, hst, hloc, hp, hx, fun f' hf' => by
          simp only [Option.getD_some, Option.some.injEq] at hf'
          subst hf'
          have h1 := hf _ hfo
          simp only [FailureExprPhysOK, heqk, DiagKindExprPhysOK] at h1
          exact ⟨⟨he, h1.1.2⟩, fun b hb => by
            change b ∈ v.val at hb
            rw [empty] at hb
            cases hb⟩⟩
      · cases Result.ok_injective h
        exact ⟨het, hst, hloc, hp, hx, fun f' hf' => by
          simp only [Option.getD_some, Option.some.injEq] at hf'; subst hf'; exact hf _ hfo⟩

helper_phys_type Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once
/-- The error `synthetic::require` builds for a missing spelling has no storage. -/
theorem Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.phys_kept :
    Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.PhysFrame := by
  unfold Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.PhysFrame
  intro t c u out h ht
  obtain ⟨e, args⟩ := c
  erw [synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.eq_def] at h
  obtain ⟨m, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    exact error_string_fact t h
  | some n => exact Kernel.env.Environment.unknown_constant.phys_kept t e n out h ht

helper_phys_type Kernel.synthetic.require
/-- `synthetic::require` fails only with the error its closure builds. -/
theorem Kernel.synthetic.require.phys_kept : Kernel.synthetic.require.PhysFrame := by
  unfold Kernel.synthetic.require.PhysFrame
  intro t env1 context text out h ht
  unfold synthetic.require at h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  simp only [core.option.Option.ok_or_else] at h
  cases o with
  | some x => cases Result.ok_injective h; trivial
  | none =>
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact Kernel.synthetic.require.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.phys_kept
      t _ _ e he ht

derive_phys_frame Kernel.error.universe_arity
derive_phys_frame Kernel.error.undefined_universe_loop
derive_phys_frame Kernel.error.undefined_universe
derive_phys_frame Kernel.nbe.Engine.complete_env_loop1
derive_phys_frame Kernel.nbe.Engine.complete_env
derive_phys_frame Kernel.nbe.Engine.check_constant
derive_phys_frame Kernel.nbe.Engine.impl.known
derive_phys_frame Kernel.nbe.Engine.string_type
derive_phys_frame Kernel.nbe.Engine.nat_constructor
derive_phys_frame Kernel.nbe.Engine.string_parts

derive_phys_frame Kernel.nbe.Engine.whnf_walk_loop0
derive_phys_frame Kernel.nbe.Engine.whnf_walk_loop1
derive_phys_frame Kernel.nbe.Engine.nat_from_whnf_loop1
derive_phys_frame Kernel.nbe.Engine.finish_increment_pending_loop
derive_phys_frame Kernel.nbe.region.Engine.exit_conv_region_loop
derive_phys_frame Kernel.nbe.region.Engine.stamp_region_whnf_on_exit
derive_phys_frame Kernel.nbe.region.Engine.reinstall_plan_loop0_loop0
helper_phys_type Kernel.nbe.region.Engine.reinstall_plan_loop1
theorem Kernel.nbe.region.Engine.reinstall_plan_loop1.phys_kept :
    Kernel.nbe.region.Engine.reinstall_plan_loop1.PhysFrame := by
  intro t vs iter e out call ht kept
  exact RegionBounds.stamps (P := fun en => KeepsPhys.keeps t (en : nbe.Engine))
    (fun e v w out h => nbe.region.Engine.set_whnf.phys_kept t e v w out h ht)
    (fun e v w out h => nbe.region.Engine.set_domain.phys_kept t e v w out h ht)
    vs iter e out call kept
derive_phys_frame Kernel.nbe.region.Engine.transfer_region_loop3
derive_phys_frame Kernel.nbe.region.Engine.transfer_region_loop4
derive_phys_frame Kernel.nbe.region.Engine.exit_whnf_region_loop0
derive_phys_frame Kernel.nbe.region.Engine.exit_whnf_region_loop1
derive_phys_frame Kernel.nbe.region.Engine.open_region
derive_phys_frame Kernel.nbe.region.Engine.maybe_open_region
derive_phys_frame Kernel.nbe.Engine.whnf_walk_inner_loop0_loop0
derive_phys_frame Kernel.nbe.Engine.conv_inner_loop0_loop0
derive_phys_frame Kernel.nbe.region.Engine.transfer_region_loop2

helper_phys_type Kernel.nbe.reduction.ReductionCheckpoint.new
theorem Kernel.nbe.reduction.ReductionCheckpoint.new.phys_kept :
    Kernel.nbe.reduction.ReductionCheckpoint.new.PhysFrame := by
  unfold Kernel.nbe.reduction.ReductionCheckpoint.new.PhysFrame
  intro t en out h _ hen
  unfold nbe.reduction.ReductionCheckpoint.new at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hvv := slots_clone_val hv
  have hvals : VecTermsIn v t.scope := fun i s hs => by rw [hvv] at hs; exact hen.2.1.1 i s hs
  unwind h
  cases Result.ok_injective h; exact hvals

helper_phys_type Kernel.nbe.reduction.ReductionCheckpoint.restore
theorem Kernel.nbe.reduction.ReductionCheckpoint.restore.phys_kept :
    Kernel.nbe.reduction.ReductionCheckpoint.restore.PhysFrame := by
  unfold Kernel.nbe.reduction.ReductionCheckpoint.restore.PhysFrame
  intro t cp en input output out h _ hcp hen
  unfold nbe.reduction.ReductionCheckpoint.restore at h
  simp only [lift, bind_ok, alloc.vec.Vec.truncate, alloc.vec.Vec.deref_mut,
    Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
  cases copy_from_slice_eq hs2
  obtain ⟨s5, -, h⟩ := bind_eq_ok h
  obtain ⟨pc, -, h⟩ := bind_eq_ok h
  obtain ⟨l, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨s6, back⟩, hidx, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  obtain ⟨het, hst, hloc, hp, hx, hf⟩ := hen
  have hv : VecTermsIn ({ slice := cp.vals.deref } : alloc.vec.Vec nbe.Slot) t.scope := fun i s hs =>
    hcp i s (by simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val, Slice.from_val] using hs)
  refine ⟨het, ⟨VecTermsIn.update hv hidx rfl, fun i li hi v hv' => hst.2 i li ?_ v hv'⟩, hloc, hp, hx, hf⟩
  simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val, List.getElem?_take] at hi
  split at hi
  · exact hi
  · cases hi

derive_phys_frame Kernel.nbe.Engine.finish_increment_pending
derive_phys_frame Kernel.nbe.Engine.prune_pushed
derive_phys_frame Kernel.nbe.Engine.prune
derive_phys_frame Kernel.nbe.Engine.masked_key
derive_phys_frame Kernel.nbe.Engine.sparse_key_loop1
derive_phys_frame Kernel.nbe.Engine.sparse_key
derive_phys_frame Kernel.nbe.Engine.fast_key_env_slow
derive_phys_frame Kernel.nbe.Engine.fast_key_env_inline
derive_phys_frame Kernel.native.Op.of
derive_phys_frame Kernel.nbe.Engine.can_reclaim
derive_phys_frame Kernel.nbe.Engine.positive_instance
derive_phys_frame Kernel.nbe.reduction.Engine.scoped_whnf_loop
derive_phys_frame Kernel.nbe.Store.live_size
derive_phys_frame Kernel.nbe.View.args
derive_phys_frame Kernel.nbe.View.class
derive_phys_frame Kernel.nbe.View.delta_rank
derive_phys_frame Kernel.nbe.View.has_nat_predecessor
derive_phys_frame Kernel.nbe.View.impl.extra
derive_phys_frame Kernel.nbe.View.is_constructor
derive_phys_frame Kernel.nbe.View.is_definition
derive_phys_frame Kernel.nbe.View.is_eager_argument
derive_phys_frame Kernel.nbe.View.is_eliminator
derive_phys_frame Kernel.nbe.View.is_pi
derive_phys_frame Kernel.nbe.View.is_type
derive_phys_frame Kernel.nbe.View.is_type_or_literal
derive_phys_frame Kernel.nbe.View.levels
derive_phys_frame Kernel.nbe.View.mask
derive_phys_frame Kernel.nbe.View.name
derive_phys_frame Kernel.nbe.View.nat_value
derive_phys_frame Kernel.nbe.View.nat_zero
derive_phys_frame Kernel.nbe.View.nonrec_structure
derive_phys_frame Kernel.nbe.View.peel_apps_from_loop0_loop0
derive_phys_frame Kernel.nbe.View.peel_apps_from_loop0
derive_phys_frame Kernel.nbe.View.peel_apps_from
derive_phys_frame Kernel.nbe.View.quot_family
derive_phys_frame Kernel.nbe.View.reduces_first
derive_phys_frame Kernel.nbe.View.reducible
derive_phys_frame Kernel.nbe.View.root_of
derive_phys_frame Kernel.nbe.View.spine
derive_phys_frame Kernel.nbe.View.spine_len
derive_phys_frame Kernel.nbe.View.str_literal
derive_phys_frame Kernel.nbe.View.val
derive_phys_frame Kernel.scope_backend.PackedNode.binary
derive_phys_frame Kernel.scope_backend.PackedNode.const_empty_levels
derive_phys_frame Kernel.scope_backend.PackedNode.extra_index
derive_phys_frame Kernel.scope_backend.PackedNode.impl.kind
derive_phys_frame Kernel.scope_backend.PackedNode.inline_mask
derive_phys_frame Kernel.scope_backend.PackedNode.is_all_short
derive_phys_frame Kernel.scope_backend.PackedNode.meta
derive_phys_frame Kernel.scope_backend.PackedNode.unary
derive_phys_frame Kernel.scope_backend.Storage.mask_from_packed
derive_phys_frame Kernel.term.Terms.Insts.CoreOpsDerefDerefStorage.deref
derive_phys_frame Kernel.term.Terms.positive
derive_phys_frame Kernel.term.Universes.imax
derive_phys_frame Kernel.term.Universes.param_levels
derive_phys_frame Kernel.term.Universes.succ
derive_phys_frame Kernel.universe.Terms.level_eq
