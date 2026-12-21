import Layered.Nbe.Physical.RegionEffect
import Layered.Nbe.WorldMono
import LeapRefinement.Terms.Store

/-!
# Physical Evaluator State Invariant (`Inv`) and Primitive Preservation

Defines the full Route L physical invariant `Inv W G Δ en`, uniform postcondition
`EnginePost W G Δ en en' G'` (shared across `Ok` and `Err` exits), and preservation
lemmas for every outside-`Core` primitive called by the six physical-gate functions
(`eval_leaf`, `eval_memo`, `apply`, `project`, `step`, `whnf` / `scoped_whnf`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Refinement.Levels

namespace Layered.Nbe.Physical

/-! ### 1. Free-Variable Presence (`HasFree`) and Evaluation Origins -/

/-- The origin of evaluating term `e` in environment `env`: context-dependent if `e`
contains any `Free` variable, otherwise the environment's own origin. -/
noncomputable def evalOrigin (W : World) (Δ : Ctx) (H : Handles) (env : nbe.EnvId) (e : U32) :
    LocalOrigin := by
  classical exact if HasFree W e then .dependent Δ.context else H.env env

theorem evalOrigin_no_free {W Δ H env e} (h : ¬ HasFree W e) :
    evalOrigin W Δ H env e = H.env env := by
  unfold evalOrigin; simp [h]

theorem evalOrigin_has_free {W Δ H env e} (h : HasFree W e) :
    evalOrigin W Δ H env e = .dependent Δ.context := by
  unfold evalOrigin; simp [h]

theorem evalOrigin_binder {W : World} {Δ : Ctx} {H : Handles} {e : nbe.EnvId} {i d b : U32}
    (node : W.node i = some (.Lam d b) ∨ W.node i = some (.Pi d b)) :
    evalOrigin W Δ H e i = binderOrigin W Δ.context (H.env e) d b := by
  have free : HasFree W i ↔ HasFree W d ∨ HasFree W b := by
    constructor
    · intro h
      rcases node with node | node <;> cases h <;> simp_all
    · rintro (hd | hb)
      · exact node.elim (fun h => .lamD h hd) (fun h => .piD h hd)
      · exact node.elim (fun h => .lamB h hb) (fun h => .piB h hb)
  by_cases present : HasFree W i
  · rw [evalOrigin_has_free present, binderOrigin, ite_eq_left (free.mp present)]
  · rw [evalOrigin_no_free present, binderOrigin, ite_eq_right (mt free.mpr present)]

theorem evalOrigin_allows_of_env {W Δ H env e} (h : (H.env env).Allows Δ) :
    (evalOrigin W Δ H env e).Allows Δ := by
  unfold evalOrigin
  split
  · rfl
  · exact h

theorem evalOrigin_refines_dep {W Δ H env e} (h : (H.env env).Allows Δ) :
    (evalOrigin W Δ H env e).Refines (.dependent Δ.context) := by
  intro Δ' hc
  unfold evalOrigin
  split
  · exact hc
  · cases ho : H.env env with
    | independent => trivial
    | dependent c =>
      rw [ho] at h
      exact hc.trans h

theorem not_hasFree_of_sort {W e l} (h : W.node e = some (.«Sort» l)) : ¬ HasFree W e := by
  intro hf; cases hf <;> simp_all

theorem not_hasFree_of_const {W e n us} (h : W.node e = some (.Const n us)) : ¬ HasFree W e := by
  intro hf; cases hf <;> simp_all

theorem not_hasFree_of_nat {W e k} (h : W.node e = some (.Nat k)) : ¬ HasFree W e := by
  intro hf; cases hf <;> simp_all

theorem not_hasFree_of_str {W e s} (h : W.node e = some (.Str s)) : ¬ HasFree W e := by
  intro hf; cases hf <;> simp_all

/-! ### 2. Auxiliary Store, World, Frame, and Engine Invariants -/

/-- Every allocated value slot in `R.s.vals` reads to some `CVal` in `R`.
Used to recover `ReadsVal` in `en0` from `out < checkpoint.vals.len` during
`scoped_whnf` rollback via `Reads.functional`. -/
def ValsReadOK (R : Rd) : Prop :=
  ∀ (v : nbe.V) (slot : nbe.Slot), R.s.vals.val[v.val]? = some slot → ∃ a, ReadsVal R v a

/-- Every allocated environment node in `R.s.envs` reads to some `CEnv` in `R`, and
the sentinel `nbe.NONE` is never an allocated environment slot. -/
def EnvsReadOK (R : Rd) : Prop :=
  (∀ (e : nbe.EnvId) (nd : Rd.EnvCore), R.envAt e = some nd → ∃ σ, EnvRep R e σ) ∧
  R.s.envs.val[nbe.NONE.val]? = none

/-- Every cell stored in an environment node has origin usable by that environment's origin. -/
def EnvOriginOK (G : Ghost) (R : Rd) : Prop :=
  ∀ (e : nbe.EnvId) (σ : CEnv) (i : Nat) (v : nbe.V),
    EnvRep R e σ → EnvHasCell R e i v → UsableBy (G.handles.env e) (G.handles.val v)

/-- Every neutral constant head stored in `R.s.vals` has a class tag fitting `W`. -/
def ValsClassOK (W : World) (R : Rd) : Prop :=
  ∀ (v : nbe.V) (h : nbe.Head) (sp : U32) (n : U32) (ls : nbe.List) (c : nbe.Class),
    R.slotVal v = some (.Neutral h sp) → h = .Const n ls c → W.ClassFits n c

/-- Every lambda/pi/lamType closure slot's source domain and body lie wholly in `W`. -/
def ClosureWorldOK (W : World) (R : Rd) : Prop :=
  (∀ (v : nbe.V) (d : U32) (env1 : nbe.EnvId) (body : U32),
    (R.slotVal v = some (.Lam d env1 body) ∨ R.slotVal v = some (.Pi d env1 body)) →
    (∃ N, Avoids W d N) ∧ ∃ N, Avoids W body N) ∧
  (∀ (v d : nbe.V) (env1 : nbe.EnvId) (body : U32),
    R.slotVal v = some (.LamType d env1 body) → ∃ N, Avoids W body N)

theorem ClosureWorldOK.same_slots {W : World} {R R' : Rd} (h : ClosureWorldOK W R)
    (hslot : ∀ u, R'.slotVal u = R.slotVal u) : ClosureWorldOK W R' :=
  ⟨fun u d env1 body hsv => h.1 u d env1 body (by rw [hslot u] at hsv; exact hsv),
    fun u d env1 body hsv => h.2 u d env1 body (by rw [hslot u] at hsv; exact hsv)⟩

/-- Every lambda/pi/lamType closure slot in `R.s.vals` has origin at least as specific as its
captured environment (and evaluated domain for `LamType`), is context-dependent whenever
its domain or body contains a `Free` variable, and has its source terms in `W`. -/
def ClosureOriginOK (W : World) (G : Ghost) (R : Rd) : Prop :=
  (∀ (v : nbe.V) (d : U32) (env1 : nbe.EnvId) (body : U32),
    (R.slotVal v = some (.Lam d env1 body) ∨ R.slotVal v = some (.Pi d env1 body)) →
    UsableBy (G.handles.val v) (G.handles.env env1) ∧
    (HasFree W d → ∃ c, G.handles.val v = .dependent c) ∧
    (HasFree W body → ∃ c, G.handles.val v = .dependent c)) ∧
  (∀ (v : nbe.V) (d : nbe.V) (env1 : nbe.EnvId) (body : U32),
    R.slotVal v = some (.LamType d env1 body) →
    UsableBy (G.handles.val v) (G.handles.val d) ∧
    UsableBy (G.handles.val v) (G.handles.env env1) ∧
    (HasFree W body → ∃ c, G.handles.val v = .dependent c)) ∧
  ClosureWorldOK W R

/-- Every `LocalInfo` in `R.s.locals` has a readable closed type with usable origin, allocated head
slot, and context-dependent origin matching `G.locals` at its slot. -/
def LocalHeadOK (G : Ghost) (R : Rd) : Prop :=
  ∀ (lid : U32) (info : nbe.LocalInfo), R.s.locals.val[lid.val]? = some info →
    ∃ c ty, ReadsVal R info.ty ty ∧ Closed ty ∧
      UsableBy (.dependent c) (G.handles.val info.ty) ∧
      R.slotVal info.head = some (.Neutral (.Local lid) 0#u32) ∧
      G.handles.val info.head = .dependent c ∧
      G.locals c lid.val = some ⟨info.index.val, ty, info.value⟩

theorem LocalHeadOK.head_isSome {G R} (h : LocalHeadOK G R) :
    ∀ (lid : U32) (info : nbe.LocalInfo), R.s.locals.val[lid.val]? = some info →
      (R.slotVal info.head).isSome := fun lid info hi => by
  obtain ⟨_, _, _, _, _, hs, _, _⟩ := h lid info hi; simp [hs]

theorem ValsReadOK.of_prefix {R0 R1 : Rd} {v : nbe.V} {a : CVal}
    (hr0 : ValsReadOK R0) (hx : StoreExtends R0 R1)
    (hlt : v.val < R0.s.vals.val.length) (ha1 : ReadsVal R1 v a) :
    ReadsVal R0 v a := by
  have hget : R0.s.vals.val[v.val]? = some (R0.s.vals.val[v.val]'hlt) :=
    List.getElem?_eq_getElem hlt
  obtain ⟨a0, ha0⟩ := hr0 v _ hget
  have heq : a0 = a := Reads.functional (ha0.mono hx) ha1
  exact heq ▸ ha0

/-- Static agreement between an `nbe.Engine`'s read-only term/env/metadata views and `W`. -/
structure WorldMatches (W : World) (en : nbe.Engine) : Prop where
  srcLevels : SourceLevelsMatch W en.t
  packed : ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
    nbe.Engine.view en = ok vw → nbe.View.impl.packed vw e = ok p →
    ∃ n, W.node e = some n ∧
      (p.kind = .Bound → n = .Bound p.a) ∧
      (p.kind = .Free → n = .Free p.a) ∧
      (p.kind = .Sort → n = .«Sort» p.a) ∧
      (p.kind = .Const → ∃ us, n = .Const p.a us ∧
        (p.b = 0#u32 → Leap.EndStatement.UniverseArgs.toList us = []) ∧
        ∀ ls, nbe.View.universe_args vw e = ok ls → ls.data.val = Leap.EndStatement.UniverseArgs.toList us) ∧
      (p.kind = .App → n = .App p.a p.b) ∧
      (p.kind = .Lam → n = .Lam p.a p.b) ∧
      (p.kind = .Pi → n = .Pi p.a p.b) ∧
      (p.kind = .Let → ∃ v b, n = .Let p.a v b ∧
        ∀ arr, nbe.View.impl.extra vw p.b = ok arr → arr.val[0]? = some v ∧ arr.val[1]? = some b) ∧
      (p.kind = .Proj → ∃ tn idx, n = .Proj tn idx p.a ∧
        ∀ arr, nbe.View.impl.extra vw p.b = ok arr → arr.val[0]? = some tn ∧ arr.val[1]? = some idx) ∧
      (p.kind = .Nat → ∃ bv, n = .Nat bv ∧
        ∀ st bv', term.Terms.Insts.CoreOpsDerefDerefStorage.deref en.t = ok st →
          scope_backend.Storage.nat_literal_at st p.a = ok bv' → bv' = bv) ∧
      (p.kind = .Str → ∃ s, n = .Str s ∧
        ∀ s', nbe.View.str_literal vw e = ok s' →
          alloc.string.String.Insts.CoreOpsDerefDerefStr.deref (alloc.sync.Arc.deref s) = ok s')
  universeArgs : ∀ (vw : nbe.View) (e n : U32) (tus : expr_ast.universe_args.UniverseArgs)
      us,
    nbe.Engine.view en = ok vw → W.node e = some (.Const n tus) →
    nbe.View.universe_args vw e = ok us →
    us.data.val = Leap.EndStatement.UniverseArgs.toList tus
  nodeBound : ∀ {e n}, W.node e = some n → e.val < U32.max
  decl : ∀ (vw : nbe.View) (n : U32) (d : env.Decl),
    nbe.Engine.view en = ok vw → nbe.View.decl vw n = ok (some d) →
    ∃ di, W.decl n = some di ∧ di.params = d.params.val ∧ di.ty = d.ty ∧
      di.kind = d.kind ∧ di.unsafe_ = d.unsafe_ ∧ di.partial_ = d.«partial»
  cls : ∀ (vw : nbe.View) (n : U32) (c : nbe.Class),
    nbe.Engine.view en = ok vw → nbe.View.class vw n = ok c → c = W.cls n
  declMetaClass : DeclMetaClassAgrees en.decl_meta en.env
  known : en.known = W.known
  packedHasFreeFalse : ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
    nbe.Engine.view en = ok vw → nbe.View.impl.packed vw e = ok p →
    scope_backend.PackedNode.has_free p = ok false → ¬ HasFree W e
  packedHasFreeTrue : ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
    nbe.Engine.view en = ok vw → nbe.View.impl.packed vw e = ok p →
    scope_backend.PackedNode.has_free p = ok true → HasFree W e
  packedShortBoundZero : ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
    nbe.Engine.view en = ok vw → nbe.View.impl.packed vw e = ok p →
    scope_backend.PackedNode.short_bound p = ok 0#u16 → ∀ i, Avoids W e i
  packedPolymorphic : ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode),
    nbe.Engine.view en = ok vw → nbe.View.impl.packed vw e = ok p →
    scope_backend.PackedNode.polymorphic p = ok false → ¬ HasFree W e → TermMonomorphic W e
  viewMask : ∀ (vw : nbe.View) (e : U32) (bits : U64),
    nbe.Engine.view en = ok vw → nbe.View.mask vw e = ok bits → bits ≠ scope_backend.ALL_VARIABLES →
    ∀ i, (i < 64 ∧ bits.val.testBit i = true) ↔ ¬ Avoids W e i
  packedMask : ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode) (bits : U64),
    nbe.Engine.view en = ok vw → nbe.View.impl.packed vw e = ok p →
    scope_backend.Storage.mask_from_packed en.t.scope p = ok bits →
    bits ≠ scope_backend.ALL_VARIABLES →
    ∀ i, (i < 64 ∧ bits.val.testBit i = true) ↔ ¬ Avoids W e i
  packedShortBoundLe : ∀ (vw : nbe.View) (e : U32) (p : scope_backend.PackedNode) (sb : U16),
    nbe.Engine.view en = ok vw → nbe.View.impl.packed vw e = ok p →
    scope_backend.PackedNode.short_bound p = ok sb → sb ≤ 64#u16 →
    ∀ i, ¬ Avoids W e i → i < 64
  levelZero : W.level 0#u32 = some Lvl.zero
  levelDefined : ∀ (e l : U32), W.node e = some (.«Sort» l) → (W.level l).isSome
  argsDefined : ∀ (e n : U32) (us : expr_ast.universe_args.UniverseArgs),
    W.node e = some (.Const n us) → (W.args us).isSome
  indResLevel : ∀ (n : U32) (d : DeclInfo) (np ni : Usize) (ctors : alloc.vec.Vec U32)
      (rec refl : Bool) (nst : Usize) (all : alloc.vec.Vec U32) (resLvl : U32) (idx : U32),
    W.decl n = some d → d.kind = .Inductive np ni ctors rec refl nst all resLvl idx →
    resLvl.val < Leap.EndStatement.arenaLen en.t.u.levels ∧ (W.level resLvl).isSome
  declNoFree : ∀ (n : U32) (d : DeclInfo), W.decl n = some d →
    ¬ HasFree W d.ty ∧
    (∀ val hints, d.kind = .Definition val hints → ¬ HasFree W val) ∧
    (∀ np ni nm nmin rules k ind r, d.kind = .Recursor np ni nm nmin rules k ind →
      r ∈ rules.val → ¬ HasFree W r.rhs)
  knownReserved : ∀ (k : Option U32) (what : Str) (n : U32) (en' : nbe.Engine),
    (k = en.known.nat ∧ what = toStr "Nat" ∨
     k = en.known.nat_zero ∧ what = toStr "Nat.zero" ∨
     k = en.known.nat_succ ∧ what = toStr "Nat.succ" ∨
     k = en.known.bool_true ∧ what = toStr "Bool.true" ∨
     k = en.known.bool_false ∧ what = toStr "Bool.false") →
    nbe.Engine.impl.known en k what = ok (.Ok n, en') →
    W.ReservedSafe k n
  reservedPresentSafe : ∀ (k : Option U32) (n : U32) (d : DeclInfo),
    (k = en.known.nat_zero ∨ k = en.known.nat_succ) →
    k = some n → W.decl n = some d → W.ReservedSafe k n
  knownDecl : ∀ (k : Option U32) (what : Str) (n : U32) (en' : nbe.Engine),
    (k = en.known.string ∧ what = toStr "String" ∨
     k = en.known.string_of_list ∧ what = toStr "String.ofList" ∨
     k = en.known.char_ ∧ what = toStr "Char" ∨
     k = en.known.char_of_nat ∧ what = toStr "Char.ofNat" ∨
     k = en.known.list ∧ what = toStr "List" ∨
     k = en.known.list_nil ∧ what = toStr "List.nil" ∨
     k = en.known.list_cons ∧ what = toStr "List.cons") →
    nbe.Engine.impl.known en k what = ok (.Ok n, en') →
    W.Known k n
  natOpMatch : ∀ (vw : nbe.View) (n : U32) (s : Str) (op : native.Op),
    nbe.Engine.view en = ok vw →
    nbe.View.name vw n = ok s →
    native.Op.of s = ok (some op) →
    W.natOp n = some op
  authorizedNatReserved : ∀ (n : U32),
    W.authorized n →
    (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
    (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)
  stringSchemaSupported :
    nbe.string_schema.supported en.t en.env en.known = ok true → ∀ W₀, WorldExtends W W₀ →
    (∀ e s, W₀.node e = some (.Str s) → W₀.StringTypeSchema e) ∧
      (∀ ol, W₀.known.string_of_list = some ol → W₀.StringWrapper ol)
  nonrecStructure : ∀ (vw : nbe.View) (n : U32),
    nbe.Engine.view en = ok vw →
    nbe.View.nonrec_structure vw n = ok true →
    NonrecStructure W n
  ctorFieldsFitU32 : ∀ (c : U32) (cd : DeclInfo) (parent : U32) (cparams fields : Usize),
    W.decl c = some cd → cd.kind = .Constructor parent cparams fields →
    fields.val ≤ 2 ^ 32
  srcLevelCell : ∀ l x, Leap.EndStatement.arenaCell en.t.u.levels l.val = some x → W.srcLevel l = some x
  srcLevelArenaWF : LevelArenaWF en.t.u.levels
  nodeAvoids : ∀ (e : U32) (n : expr_ast.Node), W.node e = some n → ∃ N, Avoids W e N
  storeWF : Leap.Refinement.Terms.TermStoreWF en.t.scope
  namesWF : Leap.Refinement.Terms.ArenaWF en.env.names
  declsFlat : ∀ fm, (alloc.sync.Arc.deref en.env.decls).flat = some fm →
    Leap.Refinement.Terms.FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord
      (alloc.sync.Arc.deref fm).entries
  nameMapFlat : ∀ fm, (alloc.sync.Arc.deref en.env.name_map).flat = some fm →
    Leap.Refinement.Terms.FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord
      (alloc.sync.Arc.deref fm).entries

/-- `nbe.View.impl.extra` depends only on `vw.extra` and `vw.t`. -/
theorem view_extra_eq_of_fields {vw1 vw2 : nbe.View} {idx : U32}
    (hex : vw1.extra = vw2.extra) (ht : vw1.t = vw2.t) :
    nbe.View.impl.extra vw1 idx = nbe.View.impl.extra vw2 idx := by
  unfold nbe.View.impl.extra; rw [hex, ht]

/-- `nbe.View.str_literal` depends only on `vw.packed` and `vw.t`. -/
theorem view_str_literal_eq_of_fields {vw1 vw2 : nbe.View} {e : U32}
    (hp : vw1.packed = vw2.packed) (ht : vw1.t = vw2.t) :
    nbe.View.str_literal vw1 e = nbe.View.str_literal vw2 e := by
  unfold nbe.View.str_literal; rw [ht, view_packed_eq_of_fields hp ht]

/-- `nbe.View.universe_args` depends only on `vw.packed` and `vw.t`. -/
theorem view_universe_args_eq_of_fields {vw1 vw2 : nbe.View} {e : U32}
    (hp : vw1.packed = vw2.packed) (ht : vw1.t = vw2.t) :
    nbe.View.universe_args vw1 e = nbe.View.universe_args vw2 e := by
  unfold nbe.View.universe_args; rw [ht, view_packed_eq_of_fields hp ht]

/-- `nbe.View.mask` depends only on `vw.packed` and `vw.t`. -/
theorem view_mask_eq_of_fields {vw1 vw2 : nbe.View} {e : U32}
    (hp : vw1.packed = vw2.packed) (ht : vw1.t = vw2.t) :
    nbe.View.mask vw1 e = nbe.View.mask vw2 e := by
  unfold nbe.View.mask; rw [ht, view_packed_eq_of_fields hp ht]

/-- `nbe.Engine.impl.known` returning `Ok n` depends only on `en.env` and `en.context`. -/
theorem engine_known_ok_of_fields {en1 en2 : nbe.Engine} {k : Option U32} {what : Str} {n : U32} {en1' : nbe.Engine}
    (henv : en2.env = en1.env) (hctx : en2.context = en1.context)
    (h : nbe.Engine.impl.known en1 k what = ok (.Ok n, en1')) :
    ∃ en2', nbe.Engine.impl.known en2 k what = ok (.Ok n, en2') := by
  have hdecl_ok : ∀ n1 r1 e1', nbe.Engine.decl en1 n1 = ok (.Ok r1, e1') →
      ∃ e2', nbe.Engine.decl en2 n1 = ok (.Ok r1, e2') := by
    intro n1 r1 e1' hd
    unfold nbe.Engine.decl at hd ⊢
    obtain ⟨o, ho, hd⟩ := bind_eq_ok hd
    cases o with
    | none =>
      obtain ⟨⟨f, e'⟩, _, hd⟩ := bind_eq_ok hd
      obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective hd); cases h1
    | some d =>
      obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective hd); cases h1
      rw [henv, ho, bind_ok]; exact ⟨en2, rfl⟩
  unfold nbe.Engine.impl.known at h ⊢
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases k with
    | some _ => cases Result.ok_injective hs
    | none =>
      obtain ⟨r, hr, hs⟩ := bind_eq_ok hs
      cases r with
      | Ok _ => cases Result.ok_injective hs
      | Err _ =>
        obtain ⟨⟨f, e'⟩, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
        obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective h); cases h1
  | inl n1 =>
    obtain ⟨⟨r1, e1'⟩, hd, h⟩ := bind_eq_ok h
    cases r1 with
    | Err _ =>
      obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective h); cases h1
    | Ok d =>
      obtain ⟨h1, _⟩ := Prod.mk.inj (Result.ok_injective h); cases h1
      obtain ⟨e2', hd2⟩ := hdecl_ok n d e1' hd
      cases k with
      | some m =>
        cases Result.ok_injective hs
        exact ⟨e2', by simp only [bind_ok, hd2]; rfl⟩
      | none =>
        obtain ⟨r, hr, hs⟩ := bind_eq_ok hs
        cases r with
        | Err _ =>
          obtain ⟨⟨f, e'⟩, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
        | Ok n2 =>
          cases Result.ok_injective hs
          exact ⟨e2', by rw [henv, hctx, hr]; simp only [bind_ok, hd2]; rfl⟩

/-- A lambda or pi node's domain and body lie wholly in `W`. -/
theorem WorldMatches.binder_avoids {W : World} {en : nbe.Engine} (hw : WorldMatches W en) {e d b : U32}
    (hnd : W.node e = some (.Lam d b) ∨ W.node e = some (.Pi d b)) :
    (∃ N, Avoids W d N) ∧ ∃ N, Avoids W b N := by
  rcases hnd with hnd | hnd <;>
  · obtain ⟨N, hN⟩ := hw.nodeAvoids e _ hnd
    cases hN <;> simp_all
    exact ⟨⟨_, ‹Avoids W d _›⟩, ⟨_, ‹Avoids W b _›⟩⟩

theorem WorldMatches.of_same_static {W : World} {en en' : nbe.Engine}
    (hw : WorldMatches W en)
    (ht : en'.t = en.t) (hpacked : en'.packed = en.packed)
    (hextra : en'.extra = en.extra) (hdm : en'.decl_meta = en.decl_meta)
    (henv : en'.env = en.env) (hknown : en'.known = en.known) (_hlocs : en'.locals = en.locals)
    (hctx : en'.context = en.context := by rfl) :
    WorldMatches W en' where
  srcLevels := ht ▸ hw.srcLevels
  packed vw e p hvw hp := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, hexv, _, _, _⟩ := view_spec hvw
    have hp0 : nbe.View.impl.packed (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) e = ok p := by
      rwa [← view_packed_eq_of_fields (hpv.trans hpacked) (htv.trans ht)]
    obtain ⟨n, hwn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hw.packed _ e p hvw0 hp0
    refine ⟨n, hwn, h1, h2, h3, ?_, h5, h6, h7, ?_, ?_, ?_, ?_⟩
    · intro hk
      obtain ⟨us, hus, hemp, hls⟩ := h4 hk
      exact ⟨us, hus, hemp, fun ls hls' => hls ls (by
        rwa [← view_universe_args_eq_of_fields (hpv.trans hpacked) (htv.trans ht)])⟩
    · intro hk
      obtain ⟨v, b, hlet, harr⟩ := h8 hk
      exact ⟨v, b, hlet, fun arr harr' => harr arr (by
        rwa [← view_extra_eq_of_fields (hexv.trans hextra) (htv.trans ht)])⟩
    · intro hk
      obtain ⟨tn, idx, hproj, harr⟩ := h9 hk
      exact ⟨tn, idx, hproj, fun arr harr' => harr arr (by
        rwa [← view_extra_eq_of_fields (hexv.trans hextra) (htv.trans ht)])⟩
    · intro hk
      obtain ⟨bv, hnat, hst⟩ := h10 hk
      exact ⟨bv, hnat, fun st bv' hst' => hst st bv' (ht ▸ hst')⟩
    · intro hk
      obtain ⟨s, hstr, hs'⟩ := h11 hk
      exact ⟨s, hstr, fun s' hs'' => hs' s' (by
        rwa [← view_str_literal_eq_of_fields (hpv.trans hpacked) (htv.trans ht)])⟩
  universeArgs vw e n tus us hvw hnd hus := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
    exact hw.universeArgs _ e n tus us hvw0 hnd (by
      rwa [← view_universe_args_eq_of_fields (hpv.trans hpacked) (htv.trans ht)])
  nodeBound := hw.nodeBound
  decl vw n d hvw hd := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨_, _, _, _, henvV, _, _⟩ := view_spec hvw
    have hEq : nbe.View.decl vw n = nbe.View.decl
        (nbe.View.mk en.t en.s en.packed en.extra en.decl_meta en.env en.known) n := by
      unfold nbe.View.decl; rw [henvV, henv]
    exact hw.decl _ n d hvw0 (hEq ▸ hd)
  cls vw n c hvw hc := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨_, _, _, _, henvV, hdmV, _⟩ := view_spec hvw
    exact hw.cls _ n c hvw0 (by
      rw [view_class_env_only (henvV.trans henv).symm (hdmV.trans hdm).symm]; exact hc)
  declMetaClass := by rw [hdm, henv]; exact hw.declMetaClass
  known := hknown.trans hw.known
  packedHasFreeFalse vw e p hvw hp hf := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
    exact hw.packedHasFreeFalse _ e p hvw0
      (by rwa [← view_packed_eq_of_fields (hpv.trans hpacked) (htv.trans ht)]) hf
  packedHasFreeTrue vw e p hvw hp ht' := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
    exact hw.packedHasFreeTrue _ e p hvw0
      (by rwa [← view_packed_eq_of_fields (hpv.trans hpacked) (htv.trans ht)]) ht'
  packedShortBoundZero vw e p hvw hp hsb := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
    exact hw.packedShortBoundZero _ e p hvw0
      (by rwa [← view_packed_eq_of_fields (hpv.trans hpacked) (htv.trans ht)]) hsb
  packedPolymorphic vw e p hvw hp hpoly hnf := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
    exact hw.packedPolymorphic _ e p hvw0
      (by rwa [← view_packed_eq_of_fields (hpv.trans hpacked) (htv.trans ht)]) hpoly hnf
  viewMask vw e bits hvw hm hne := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
    exact hw.viewMask _ e bits hvw0
      (by rwa [← view_mask_eq_of_fields (hpv.trans hpacked) (htv.trans ht)]) hne
  packedMask vw e p bits hvw hp hm hne := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
    exact hw.packedMask _ e p bits hvw0
      (by rwa [← view_packed_eq_of_fields (hpv.trans hpacked) (htv.trans ht)])
      (by rwa [← ht]) hne
  packedShortBoundLe vw e p sb hvw hp hsb hle := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨htv, _, hpv, _, _, _, _⟩ := view_spec hvw
    exact hw.packedShortBoundLe _ e p sb hvw0
      (by rwa [← view_packed_eq_of_fields (hpv.trans hpacked) (htv.trans ht)]) hsb hle
  levelZero := hw.levelZero
  levelDefined := hw.levelDefined
  argsDefined := hw.argsDefined
  indResLevel := ht ▸ hw.indResLevel
  declNoFree := hw.declNoFree
  ctorFieldsFitU32 := hw.ctorFieldsFitU32
  srcLevelCell := ht ▸ hw.srcLevelCell
  srcLevelArenaWF := ht ▸ hw.srcLevelArenaWF
  nodeAvoids := hw.nodeAvoids
  storeWF := ht ▸ hw.storeWF
  namesWF := henv ▸ hw.namesWF
  declsFlat := henv ▸ hw.declsFlat
  nameMapFlat := henv ▸ hw.nameMapFlat
  knownReserved k what n en2 hkind hkn := by
    obtain ⟨en0, hkn0⟩ := engine_known_ok_of_fields henv.symm hctx.symm hkn
    rw [hknown] at hkind
    exact hw.knownReserved k what n en0 hkind hkn0
  reservedPresentSafe k n d hkind hk hd :=
    hw.reservedPresentSafe k n d (hknown ▸ hkind) hk hd
  knownDecl k what n en2 hkind hkn := by
    obtain ⟨en0, hkn0⟩ := engine_known_ok_of_fields henv.symm hctx.symm hkn
    rw [hknown] at hkind
    exact hw.knownDecl k what n en0 hkind hkn0
  natOpMatch vw n s op hvw hnm hop := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨_, _, _, _, henvV, _, _⟩ := view_spec hvw
    have hEq : nbe.View.name vw n = nbe.View.name
        (nbe.View.mk en.t en.s en.packed en.extra en.decl_meta en.env en.known) n := by
      unfold nbe.View.name; rw [henvV, henv]
    exact hw.natOpMatch _ n s op hvw0 (hEq ▸ hnm) hop
  authorizedNatReserved := hw.authorizedNatReserved
  stringSchemaSupported hsup := by
    rw [ht, henv, hknown] at hsup
    exact hw.stringSchemaSupported hsup
  nonrecStructure vw n hvw hnr := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    obtain ⟨_, _, _, _, henvV, hdmV, _⟩ := view_spec hvw
    have hEq : nbe.View.nonrec_structure vw n = nbe.View.nonrec_structure
        (nbe.View.mk en.t en.s en.packed en.extra en.decl_meta en.env en.known) n := by
      unfold nbe.View.nonrec_structure; rw [hdmV, hdm, henvV, henv]
    exact hw.nonrecStructure _ n hvw0 (hEq ▸ hnr)

/-- Agreement between the checking frame `Δ` and the engine's current scope/context fields. -/
structure FrameOK (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop where
  context : en.s.context.val = Δ.context
  params : en.params.val = Δ.params
  scope : en.scope.val = Δ.scope
  unsafe_ : en.unsafe_ = Δ.unsafe_
  scopeEntry : G.scopes Δ.scope = some ⟨Δ.params, Δ.unsafe_, Δ.partial_⟩
  scopeNeZero : en.scope ≠ 0#u32
  scopeNeAny : en.scope ≠ nbe.ANY_SCOPE

/-- Every entry in `en.local_eval` is a proven evaluation in the current context `Δ.context`. -/
def LocalEvalOK (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop :=
  ∀ (k : U64) (v : nbe.V), TableHas en.local_eval k v →
    ∃ (root : nbe.EnvId) (e : U32) (σ : CEnv) (a : CVal),
      k.val = root.val * 2 ^ 32 + e.val ∧ EnvRep (EngineRd en) root σ ∧
      ReadsVal (EngineRd en) v a ∧ ScopedBy σ.Below a ∧
      UsableBy (.dependent Δ.context) (G.handles.val v) ∧
      Evidence W G.locals (.dependent Δ.context) (.eval σ e a)

/-- Every non-blank entry in `en.trial_evals` is a proven evaluation ready to drain into `s.eval`. -/
def TrialEvalsOK (W : World) (G : Ghost) (en : nbe.Engine) : Prop :=
  ∀ (entry : nbe.reduction.Evaluation), entry ∈ en.trial_evals.val → entry.env ≠ nbe.NONE →
    ∃ (σ : CEnv) (a : CVal),
      EnvRep (EngineRd en) entry.env σ ∧ ReadsVal (EngineRd en) entry.value a ∧
      ScopedBy σ.Below a ∧ UsableBy (G.handles.env entry.env) (G.handles.val entry.value) ∧
      Evidence W G.locals (G.handles.env entry.env) (.eval σ entry.expr a)

/-- Every entry in `s.local_ids` corresponds to a live `LocalInfo`, ghost entry, and dependent head. -/
def LocalIdsOK (G : Ghost) (R : Rd) : Prop :=
  ∀ (ctx idx ty : U32) (val : Option U32) (v : nbe.V),
    ((ctx, idx, ty, val), v) ∈ R.s.local_ids.contents.entries →
    ∃ (lid : U32) (info : nbe.LocalInfo) (T : CVal),
      R.s.locals.val[lid.val]? = some info ∧
      info.index = idx ∧ info.value = val ∧ info.head = v ∧
      R.slotVal v = some (.Neutral (.Local lid) 0#u32) ∧
      ReadsVal R info.ty T ∧ Closed T ∧
      G.locals ctx.val lid.val = some ⟨idx.val, T, val⟩ ∧
      G.handles.val v = .dependent ctx.val

/-- Every live entry in `G.locals` is backed by the entry in `s.locals` at its slot,
so preserving `s.locals.len()` across a scoped reduction implies `G1.locals = G.locals`. -/
def LocalsBackedOK (G : Ghost) (R : Rd) : Prop :=
  ∀ (c lid : Nat) (l : LocalCode), G.locals c lid = some l →
    ∃ (lidU : U32) (info : nbe.LocalInfo),
      lidU.val = lid ∧ R.s.locals.val[lid]? = some info ∧
      info.index.val = l.index ∧ ReadsVal R info.ty l.ty ∧ info.value = l.value ∧
      R.slotVal info.head = some (.Neutral (.Local lidU) 0#u32) ∧
      G.handles.val info.head = .dependent c

/-- Every populated entry in `en.local_values` matches `G.locals Δ.context`. -/
def LocalValuesOK (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop :=
  ∀ (i : Nat) (v : nbe.V), en.local_values.val[i]? = some (some v) →
    ∃ lid l, G.locals Δ.context lid = some l ∧ l.index = i ∧ ReadsVal (EngineRd en) v (l.code lid) ∧
      Closed (l.code lid) ∧ G.handles.val v = .dependent Δ.context

/-- Every local materialized in `Δ.context` comes from its `Free` index's entry in `en.locals`,
whose source type evaluates to the local's type in `Δ.context`. -/
def OpenLocalsOK (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop :=
  ∀ (lid : Nat) (l : LocalCode), G.locals Δ.context lid = some l →
    ∃ tyExpr, en.locals.val[l.index]? = some (tyExpr, l.value) ∧
      Evidence W G.locals (.dependent Δ.context) (.eval CEnv.empty tyExpr l.ty)

/-- Every positive cache entry for a recognized engine operation is authorized in `W`. -/
def NativeOK (W : World) (R : Rd) : Prop :=
  ∀ (n : U32) (yes : Bool), (n, yes) ∈ R.s.native.contents.entries →
    yes = true → ∀ op, W.natOp n = some op → W.authorized n

/-- Every entry in `s.rules` is a closed, independent evaluation of a recursor rule RHS. -/
def RulesOK (W : World) (G : Ghost) (R : Rd) : Prop :=
  ∀ (n rhs l : U32) (v : nbe.V), ((n, rhs, l), v) ∈ R.s.rules.contents.entries →
    ∃ (d : DeclInfo) (us : List Lvl) (σ₀ : CEnv) (a : CVal),
      W.decl n = some d ∧ R.LvlsReads l us ∧ d.params.length = us.length ∧
      σ₀.IsRoot d.params us ∧ ReadsVal R v a ∧ Closed a ∧
      G.handles.val v = .independent ∧
      Evidence W G.locals .independent (.eval σ₀ rhs a)

/-- Every string-literal slot `Val.Str e` in `R.s.vals` points to a `Node.Str` in `W`. -/
def ValsStrOK (W : World) (R : Rd) : Prop :=
  ∀ (v : nbe.V) (e : U32), R.slotVal v = some (.Str e) → ∃ s, W.node e = some (.Str s)

/-- Every entry in `en.local_infer` is a proven full source-inference result in the current
context `Δ.context` and checking scope `Δ.scope`. -/
def LocalInferOK (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop :=
  ∀ (k : U64) (v : nbe.V), TableHas en.local_infer k v →
    ∃ (root : nbe.EnvId) (e : U32) (σ : CEnv) (τ : CVal),
      k.val = root.val * 2 ^ 32 + e.val ∧ EnvRep (EngineRd en) root σ ∧
      ReadsVal (EngineRd en) v τ ∧ ScopedBy σ.Below τ ∧
      UsableBy (.dependent Δ.context) (G.handles.val v) ∧
      ScopedEvidence W G (.dependent Δ.context) Δ.scope (.infer .full σ e τ)

/-- Every entry in `s.const_infer` caches a constant term's inferred type, interned universe
arguments, and optional checked-scope stamp (`0` = unchecked). -/
def ConstInferOK (W : World) (G : Ghost) (R : Rd) : Prop :=
  ∀ (k : U64) (entry : nbe.V × nbe.List × U32), TableHas R.s.const_infer k entry →
    ∃ (sub e n : U32) (us : expr_ast.universe_args.UniverseArgs) (ls : List Lvl)
      (f : Assign → Assign) (d : DeclInfo) (τ : CVal),
      k.val = sub.val * 2 ^ 32 + e.val ∧
      W.node e = some (.Const n us) ∧ W.args us = some ls ∧
      R.SubstReads sub f ∧
      R.LvlsReads entry.2.1 (ls.map (fun u φ => u (f φ))) ∧
      (sub = nbe.NONE → LvlsMatchesSrc W R entry.2.1 (Leap.EndStatement.UniverseArgs.toList us)) ∧
      W.decl n = some d ∧ d.params.length = ls.length ∧
      ReadsVal R entry.1 τ ∧ Closed τ ∧ G.handles.val entry.1 = .independent ∧
      Evidence W G.locals .independent (.constType n (ls.map (fun u φ => u (f φ))) τ) ∧
      (entry.2.2 ≠ 0#u32 →
        ∃ info, G.scopes entry.2.2.val = some info ∧
          (info.unsafe_ = false → d.Safe) ∧
          (∀ u ∈ ls.map (fun u φ => u (f φ)), Lvl.AllowedIn info.params u) ∧
          (sub = nbe.NONE → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j info.params))

/-- Every `some true` entry in `s.closed` witnesses that the value handle reads a closed `CVal`. -/
def ClosedCacheOK (R : Rd) : Prop :=
  ∀ (v : nbe.V), R.s.closed.val[v.val]? = some (some true) →
    ∃ a, ReadsVal R v a ∧ Closed a

/-- Every cached signature in `s.signatures` has sound `argument_props` (`Derives .sigArg`)
and `absent` (`AbsentArg`) bitmasks. -/
def SignaturesOK (W : World) (G : Ghost) (R : Rd) : Prop :=
  ∀ (n : U32) (sig : nbe.Signature), (n, sig) ∈ R.s.signatures.contents.entries →
    (∀ i : Nat, i < 64 → sig.argument_props.val.testBit i = true →
      Evidence W G.locals .independent (.sigArg n i)) ∧
    (∀ i : Nat, i < 64 → sig.absent.val.testBit i = true → AbsentArg W n i)

/-- The store's scope table, last scope and context agree with the ghost state: scope ids are
neither `0` nor `ANY_SCOPE`, ghost scopes are within the table, the last scope is a ghost scope, and
the ghost has no locals above the store's context. -/
structure ScopeStoreOK (G : Ghost) (s : nbe.Store) : Prop where
  scopesValid : ∀ key sc, (key, sc) ∈ s.scopes.contents.entries → sc ≠ 0#u32 ∧ sc ≠ nbe.ANY_SCOPE
  scopesBound : ∀ sc info, G.scopes sc = some info → sc ≤ s.scopes.contents.entries.length
  lastScopeValid : s.last_scope.2.2.2 ≠ 0#u32 →
    s.last_scope.2.2.2 ≠ nbe.ANY_SCOPE ∧
    G.scopes s.last_scope.2.2.2.val =
      some ⟨s.last_scope.1.val, s.last_scope.2.1, s.last_scope.2.2.1⟩
  localsContextBound : ∀ c i, s.context.val < c → G.locals c i = none

theorem ScopeStoreOK.of_eq {G G' : Ghost} {s s' : nbe.Store} (h : ScopeStoreOK G s)
    (hsc : s'.scopes = s.scopes := by rfl) (hls : s'.last_scope = s.last_scope := by rfl)
    (hctx : s'.context = s.context := by rfl) (hGsc : G'.scopes = G.scopes := by rfl)
    (hGl : G'.locals = G.locals := by rfl) : ScopeStoreOK G' s' where
  scopesValid key sc hm := by rw [hsc] at hm; exact h.scopesValid key sc hm
  scopesBound sc info hg := by rw [hGsc] at hg; rw [hsc]; exact h.scopesBound sc info hg
  lastScopeValid hne := by rw [hls] at hne ⊢; rw [hGsc]; exact h.lastScopeValid hne
  localsContextBound c i hc := by rw [hctx] at hc; rw [hGl]; exact h.localsContextBound c i hc

/-- Bundled store/engine invariants (locals-backing, `local_ids`, `local_values`,
M1/M2 empty `en.locals`, `native`, `rules`, `valsStr`, cached `string_expansion_supported`,
Batch D `local_infer`, `const_infer`, `closed`, and Batch E `signatures`). -/
structure LocalsAndExtraOK (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop where
  localIds : LocalIdsOK G (EngineRd en)
  localsBacked : LocalsBackedOK G (EngineRd en)
  localValues : LocalValuesOK G Δ en
  openLocals : OpenLocalsOK W G Δ en
  native : NativeOK W (EngineRd en)
  rules : RulesOK W G (EngineRd en)
  strSupported : en.string_expansion_supported = some true → ∀ W₀, WorldExtends W W₀ →
    (∀ e s, W₀.node e = some (.Str s) → W₀.StringTypeSchema e) ∧
      (∀ ol, W₀.known.string_of_list = some ol → W₀.StringWrapper ol)
  valsStr : ValsStrOK W (EngineRd en)
  localInferClearable : TableClearable en.local_infer
  localInfer : LocalInferOK W G Δ en
  constInfer : ConstInferOK W G (EngineRd en)
  closed : ClosedCacheOK (EngineRd en)
  unused0 : (EngineRd en).slotVal nbe.UNUSED = some .Unused ∧ G.handles.val nbe.UNUSED = .independent
  signatures : SignaturesOK W G (EngineRd en)
  scopeStore : ScopeStoreOK G en.s

theorem LocalsAndExtraOK.mono {W G G' Δ} {en en' : nbe.Engine}
    (h : LocalsAndExtraOK W G Δ en)
    (hx : StoreExtends (EngineRd en) (EngineRd en'))
    (hg : GhostExtends G G' (EngineRd en))
    (hlids : en'.s.local_ids = en.s.local_ids := by rfl)
    (hlocv : en'.local_values = en.local_values := by rfl)
    (hlocs : en'.locals = en.locals := by rfl)
    (hnat : en'.s.native = en.s.native := by rfl)
    (hrules : en'.s.rules = en.s.rules := by rfl)
    (hstr : en'.string_expansion_supported = en.string_expansion_supported := by rfl)
    (hgloc : G'.locals = G.locals := by rfl)
    (hvalsStr : en'.s.vals = en.s.vals ∨ ValsStrOK W (EngineRd en') := by exact .inl rfl)
    (hlocInf : en'.local_infer = en.local_infer := by rfl)
    (hconstInf : en'.s.const_infer = en.s.const_infer := by rfl)
    (hclosed : en'.s.closed = en.s.closed := by rfl)
    (hsigs : en'.s.signatures = en.s.signatures := by rfl)
    (hscopes : en'.s.scopes = en.s.scopes := by rfl)
    (hlastScope : en'.s.last_scope = en.s.last_scope := by rfl)
    (hctxS : en'.s.context = en.s.context := by rfl)
    (hGsc : G'.scopes = G.scopes := by rfl) :
    LocalsAndExtraOK W G' Δ en' where
  localIds ctx idx ty val v hmem := by
    rw [hlids] at hmem
    obtain ⟨lid, info, T, hinf, h1, h2, h3, hsv, hT, hcl, hgl, hGv⟩ := h.localIds ctx idx ty val v hmem
    exact ⟨lid, info, T, hx.locals _ _ hinf, h1, h2, h3, hx.vals v _ hsv, hT.mono hx, hcl,
      hg.locals _ _ _ hgl, (hg.vals v _ hsv).trans hGv⟩
  localsBacked c i l hgl := by
    rw [hgloc] at hgl
    obtain ⟨lid, info, hlid, hinf, hidx, hty, hval, hsv, hhd⟩ := h.localsBacked c i l hgl
    exact ⟨lid, info, hlid, hx.locals _ _ hinf, hidx, hty.mono hx, hval,
      hx.vals info.head _ hsv, (hg.vals info.head _ hsv).trans hhd⟩
  localValues i v hget := by
    rw [hlocv] at hget
    obtain ⟨lid, l, hgl, hidx, hr, hcl, hGv⟩ := h.localValues i v hget
    exact ⟨lid, l, hg.locals _ _ _ hgl, hidx, hr.mono hx, hcl, (hg.valOrigin hr).trans hGv⟩
  openLocals lid l hgl := by
    rw [hgloc] at hgl
    obtain ⟨ty, h1, h2⟩ := h.openLocals lid l hgl
    exact ⟨ty, by rw [hlocs]; exact h1, by rw [hgloc]; exact h2⟩
  native n yes hmem ht := h.native n yes (hnat ▸ hmem) ht
  rules n rhs l v hmem := by
    rw [hrules] at hmem
    obtain ⟨d, us, σ₀, a, hd, hl, hlen, hroot, ha, hcl, hGv, hev⟩ := h.rules n rhs l v hmem
    exact ⟨d, us, σ₀, a, hd, hx.lvls hl, hlen, hroot, ha.mono hx, hcl,
      (hg.valOrigin ha).trans hGv, Evidence.mono_locals hg.locals hev⟩
  strSupported hsup := h.strSupported (hstr ▸ hsup)
  valsStr := hvalsStr.elim (fun hv => fun u e hsv => h.valsStr u e (by simpa [Rd.slotVal, hv] using hsv)) id
  localInferClearable := by rw [hlocInf]; exact h.localInferClearable
  localInfer k v hk := by
    rw [hlocInf] at hk
    obtain ⟨root, e, σ, τ, hkVal, hrep, hτ, hsc, hu, hev⟩ := h.localInfer k v hk
    exact ⟨root, e, σ, τ, hkVal, hrep.mono hx, hτ.mono hx, hsc,
      (hg.valOrigin hτ).symm ▸ hu, hev.mono hg.locals hg.scopes⟩
  constInfer k ent hk := by
    rw [hconstInf] at hk
    obtain ⟨sub, e, n, us, ls, f, d, τ, hkVal, hnd, hargs, hsub, hlvls, hsrc, hd, hlen,
      hτ, hcl, hGv, hct, hchk⟩ := h.constInfer k ent hk
    exact ⟨sub, e, n, us, ls, f, d, τ, hkVal, hnd, hargs, hx.subst hsub, hx.lvls hlvls,
      fun h0 => (hsrc h0).mono hx, hd, hlen, hτ.mono hx, hcl,
      (hg.valOrigin hτ).trans hGv, Evidence.mono_locals hg.locals hct,
      fun hne => let ⟨info, hsc, hs, ha, hu⟩ := hchk hne
        ⟨info, hg.scopes _ _ hsc, hs, ha, hu⟩⟩
  closed v hv := by
    rw [hclosed] at hv
    obtain ⟨a, ha, hcl⟩ := h.closed v hv
    exact ⟨a, ha.mono hx, hcl⟩
  unused0 := ⟨hx.vals _ _ h.unused0.1, (hg.vals _ _ h.unused0.1).trans h.unused0.2⟩
  signatures n sig hmem := by
    rw [hsigs] at hmem
    obtain ⟨hp, ha⟩ := h.signatures n sig hmem
    exact ⟨fun i hi hb => Evidence.mono_locals hg.locals (hp i hi hb), ha⟩
  scopeStore := h.scopeStore.of_eq hscopes hlastScope hctxS hGsc hgloc

/-- If `s.locals.len()` did not grow across an extension, `G1.locals = G0.locals`. -/
theorem locals_eq_of_same_len {G0 G1 : Ghost} {R0 R1 : Rd}
    (hlh0 : LocalHeadOK G0 R0) (hlb1 : LocalsBackedOK G1 R1)
    (hx : StoreExtends R0 R1) (hg : GhostExtends G0 G1 R0)
    (hlen : R1.s.locals.val.length = R0.s.locals.val.length) :
    G1.locals = G0.locals := by
  funext c i
  cases h1 : G1.locals c i with
  | none =>
    cases h0 : G0.locals c i with
    | none => rfl
    | some l0 =>
      have := hg.locals c i l0 h0
      rw [h1] at this; cases this
  | some l1 =>
    obtain ⟨lid, info, hlid, hinf1, hidx, hty1, hval, _, hhd1⟩ := hlb1 c i l1 h1
    subst hlid
    have hlt : lid.val < R0.s.locals.val.length := by
      have := (List.getElem?_eq_some_iff.mp hinf1).1
      omega
    have hinf0' : R0.s.locals.val[lid.val]? = some (R0.s.locals.val[lid.val]'hlt) :=
      List.getElem?_eq_getElem hlt
    have hinfoEq : R0.s.locals.val[lid.val]'hlt = info :=
      Option.some.inj ((hx.locals lid.val _ hinf0').symm.trans hinf1)
    have hinf0 : R0.s.locals.val[lid.val]? = some info := hinfoEq ▸ hinf0'
    obtain ⟨c0, ty0, hty0, _, _, hsv0, hhd0, hgl0⟩ := hlh0 lid info hinf0
    have hcEq : c0 = c := by
      have h1' := (hg.vals info.head _ hsv0).symm.trans hhd1
      rw [hhd0] at h1'
      exact LocalOrigin.dependent.inj h1'
    have htyEq : ty0 = l1.ty := Reads.functional (hty0.mono hx) hty1
    subst hcEq; subst htyEq
    cases l1 with
    | mk idx1 ty1 val1 =>
      simp only at hidx hval
      subst hidx; subst hval
      exact hgl0.symm

/-- Full Route L physical evaluator invariant. -/
structure Inv (W : World) (G : Ghost) (Δ : Ctx) (en : nbe.Engine) : Prop where
  world : WorldMatches W en
  binders : Binders W G Δ.context (EngineRd en) en.closures
  intern : InternState W G Δ.context en
  reverseKeys : ReverseKeys W en
  levels : LevelArenaWF en.s.u.levels
  clearable : StoreClearable en.s
  localEvalClearable : TableClearable en.local_eval
  cache : CacheOK W G (EngineRd en)
  valsRead : ValsReadOK (EngineRd en)
  envsRead : EnvsReadOK (EngineRd en)
  envOrigin : EnvOriginOK G (EngineRd en)
  valsClass : ValsClassOK W (EngineRd en)
  closureOrigin : ClosureOriginOK W G (EngineRd en)
  neuOrigin : NeuOriginOK G (EngineRd en)
  localHead : LocalHeadOK G (EngineRd en)
  frame : FrameOK G Δ en
  localEval : LocalEvalOK W G Δ en
  trialEvals : TrialEvalsOK W G en
  /-- Only spine handle `0#u32` has zero length (`neutral_apply_slice` reuses spine `0` when
  `total = 0` and only allocates a new spine when `total > 0`). Used by `apply` to detect
  empty-spine `Nat.succ` without reading the spine node. -/
  spinesPos : ∀ (idx : Nat) (nd : nbe.Spine),
    en.s.spines.val[idx]? = some nd → nd.len = 0#u32 → idx = 0
  extra : LocalsAndExtraOK W G Δ en

theorem Inv.spine_nonempty_of_ne_zero {W G Δ en sp args}
    (hinv : Inv W G Δ en) (hsp : Reads (EngineRd en) .spine sp args) (hne : sp ≠ 0#u32) :
    args ≠ [] := by
  intro hnil
  subst hnil
  cases hsp with
  | @spine _ nd vs _ hnd hvs hlen _ _ =>
    have hzero : nd.len = 0#u32 := UScalar.eq_of_val_eq (by rw [← hvs, hlen]; rfl)
    exact hne (UScalar.eq_of_val_eq (hinv.spinesPos sp.val nd hnd hzero))

/-- Uniform postcondition shared by BOTH `Ok` and `Err` exits of every `Core` component.
Eliminates any `FailureWF` gap by design. -/
structure EnginePost (W : World) (G : Ghost) (Δ : Ctx) (en en' : nbe.Engine) (G' : Ghost) : Prop where
  inv : Inv W G' Δ en'
  ext : StoreExtends (EngineRd en) (EngineRd en')
  ghost : GhostExtends G G' (EngineRd en)
  sameEnv : en'.env = en.env
  sameT : en'.t = en.t
  samePacked : en'.packed = en.packed
  sameExtra : en'.extra = en.extra
  sameDeclMeta : en'.decl_meta = en.decl_meta
  sameKnown : en'.known = en.known
  sameLocalsVec : en'.locals = en.locals
  sameContext : en'.s.context = en.s.context
  sameGeneration : en'.s.generation = en.s.generation
  sameParams : en'.params = en.params
  sameScope : en'.scope = en.scope
  sameUnsafe : en'.unsafe_ = en.unsafe_
  sameSynContext : en'.context = en.context
  sameD : en'.d = en.d
  sameNative : en'.s.native = en.s.native
  sameVerdictKnown : en'.s.verdict_known = en.s.verdict_known
  effect : Region.Effect W Δ.context G' en en'

theorem EnginePost.refl {W G Δ en} (h : Inv W G Δ en) : EnginePost W G Δ en en G where
  inv := h
  ext := .refl _
  ghost := .refl _ _
  sameEnv := rfl
  sameT := rfl
  samePacked := rfl
  sameExtra := rfl
  sameDeclMeta := rfl
  sameKnown := rfl
  sameLocalsVec := rfl
  sameContext := rfl
  sameGeneration := rfl
  sameParams := rfl
  sameScope := rfl
  sameUnsafe := rfl
  sameSynContext := rfl
  sameD := rfl
  sameNative := rfl
  sameVerdictKnown := rfl
  effect := .refl

theorem EnginePost.trans {W G G1 G2 Δ en en1 en2}
    (h1 : EnginePost W G Δ en en1 G1) (h2 : EnginePost W G1 Δ en1 en2 G2) :
    EnginePost W G Δ en en2 G2 where
  inv := h2.inv
  ext := h1.ext.trans h2.ext
  ghost := h1.ghost.trans h2.ghost h1.ext
  sameEnv := h2.sameEnv.trans h1.sameEnv
  sameT := h2.sameT.trans h1.sameT
  samePacked := h2.samePacked.trans h1.samePacked
  sameExtra := h2.sameExtra.trans h1.sameExtra
  sameDeclMeta := h2.sameDeclMeta.trans h1.sameDeclMeta
  sameKnown := h2.sameKnown.trans h1.sameKnown
  sameLocalsVec := h2.sameLocalsVec.trans h1.sameLocalsVec
  sameContext := h2.sameContext.trans h1.sameContext
  sameGeneration := h2.sameGeneration.trans h1.sameGeneration
  sameParams := h2.sameParams.trans h1.sameParams
  sameScope := h2.sameScope.trans h1.sameScope
  sameUnsafe := h2.sameUnsafe.trans h1.sameUnsafe
  sameSynContext := h2.sameSynContext.trans h1.sameSynContext
  sameD := h2.sameD.trans h1.sameD
  sameNative := h2.sameNative.trans h1.sameNative
  sameVerdictKnown := h2.sameVerdictKnown.trans h1.sameVerdictKnown
  effect := h1.effect.trans h2.effect h1.ext h2.ext h2.ghost

/-! ### 3. Ghost Origin Update Helpers for Newly Allocated Handles -/

/-- Update ghost origin for a single freshly allocated value handle `v` (out-of-bounds in `R`). -/
def Ghost.withVal (G : Ghost) (v : nbe.V) (o : LocalOrigin) : Ghost :=
  { G with handles := { G.handles with val := fun u => if u = v then o else G.handles.val u } }

theorem Ghost.withVal_extends {G : Ghost} {R : Rd} {v : nbe.V} {o : LocalOrigin}
    (hfresh : R.slotVal v = none) : GhostExtends G (G.withVal v o) R where
  scopes _ _ h := h
  locals _ _ _ h := h
  vals u x hu := by
    change (if u = v then o else G.handles.val u) = G.handles.val u
    split
    · rename_i heq; subst heq; rw [hfresh] at hu; cases hu
    · rfl
  envs _ _ _ := rfl
  spines _ _ _ := rfl

/-- Update ghost origin for a single freshly allocated environment handle `e` (out-of-bounds in `R`). -/
def Ghost.withEnv (G : Ghost) (e : nbe.EnvId) (o : LocalOrigin) : Ghost :=
  { G with handles := { G.handles with env := fun u => if u = e then o else G.handles.env u } }

theorem Ghost.withEnv_extends {G : Ghost} {R : Rd} {e : nbe.EnvId} {o : LocalOrigin}
    (hfresh : R.envAt e = none) : GhostExtends G (G.withEnv e o) R where
  scopes _ _ h := h
  locals _ _ _ h := h
  vals _ _ _ := rfl
  envs u x hu := by
    change (if u = e then o else G.handles.env u) = G.handles.env u
    split
    · rename_i heq; subst heq; rw [hfresh] at hu; cases hu
    · rfl
  spines _ _ _ := rfl

/-! ### 5. Helper Lemmas for Lifting `Inv` Components -/

private theorem slotVal_none_of_ge {R : Rd} {v : nbe.V}
    (hge : R.s.vals.val.length ≤ v.val) : R.slotVal v = none := by
  unfold Rd.slotVal
  rw [List.getElem?_eq_none hge]; rfl

private theorem envAt_none_of_ge {R : Rd} {e : nbe.EnvId}
    (hge : R.s.envs.val.length ≤ e.val) : R.envAt e = none := by
  unfold Rd.envAt
  rw [List.getElem?_eq_none hge]; rfl

theorem localEval_mono {W G G' Δ en en'}
    (hle : LocalEvalOK W G Δ en) (hx : StoreExtends (EngineRd en) (EngineRd en'))
    (hg : GhostExtends G G' (EngineRd en))
    (hsame : en'.local_eval = en.local_eval) :
    LocalEvalOK W G' Δ en' := by
  intro k v hk
  rw [hsame] at hk
  obtain ⟨root, e, σ, a, hkVal, hroot, hv, hsc, hu, hev⟩ := hle k v hk
  exact ⟨root, e, σ, a, hkVal, hroot.mono hx, hv.mono hx, hsc,
    by rw [hg.valOrigin hv]; exact hu, Evidence.mono_locals hg.locals hev⟩

theorem trialEvals_mono {W G G' en en'}
    (hte : TrialEvalsOK W G en) (hx : StoreExtends (EngineRd en) (EngineRd en'))
    (hg : GhostExtends G G' (EngineRd en))
    (hsame : en'.trial_evals = en.trial_evals) :
    TrialEvalsOK W G' en' := by
  intro entry hmem hne
  rw [hsame] at hmem
  obtain ⟨σ, a, henv, hv, hsc, hu, hev⟩ := hte entry hmem hne
  exact ⟨σ, a, henv.mono hx, hv.mono hx, hsc,
    by rw [hg.envOrigin henv, hg.valOrigin hv]; exact hu,
    by rw [hg.envOrigin henv]; exact Evidence.mono_locals hg.locals hev⟩

theorem localHead_mono {G G' R R'}
    (hlh : LocalHeadOK G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hsame : R'.s.locals = R.s.locals) :
    LocalHeadOK G' R' := by
  intro lid info hinfo
  rw [hsame] at hinfo
  obtain ⟨c, ty, hty, hcl, htyu, hhs, hho, hgl⟩ := hlh lid info hinfo
  exact ⟨c, ty, hty.mono hx, hcl, by rw [hg.valOrigin hty]; exact htyu,
    hx.vals info.head _ hhs, (hg.vals info.head _ hhs).trans hho,
    hg.locals _ _ _ hgl⟩

theorem frame_mono {G G' Δ en en'}
    (hf : FrameOK G Δ en) (hg : GhostExtends G G' (EngineRd en))
    (hctx : en'.s.context = en.s.context) (hpar : en'.params = en.params)
    (hsc : en'.scope = en.scope) (huns : en'.unsafe_ = en.unsafe_) :
    FrameOK G' Δ en' where
  context := by rw [hctx]; exact hf.context
  params := by rw [hpar]; exact hf.params
  scope := by rw [hsc]; exact hf.scope
  unsafe_ := by rw [huns]; exact hf.unsafe_
  scopeEntry := hg.scopes _ _ hf.scopeEntry
  scopeNeZero := by rw [hsc]; exact hf.scopeNeZero
  scopeNeAny := by rw [hsc]; exact hf.scopeNeAny

theorem envsRead_same_envs {R R' : Rd}
    (hr : EnvsReadOK R) (hx : StoreExtends R R') (henvs : R'.s.envs = R.s.envs) :
    EnvsReadOK R' :=
  ⟨fun e nd hget => by
    have hget0 : R.envAt e = some nd := by simpa [Rd.envAt, henvs] using hget
    obtain ⟨σ, hσ⟩ := hr.1 e nd hget0
    exact ⟨σ, hσ.mono hx⟩,
   by rw [henvs]; exact hr.2⟩

theorem envOrigin_same_envs {G G' R R'}
    (ho : EnvOriginOK G R) (her : EnvsReadOK R) (hx : StoreExtends R R')
    (hg : GhostExtends G G' R) (henvs : R'.s.envs = R.s.envs) :
    EnvOriginOK G' R' := by
  intro e σ i v hrep hcell
  obtain ⟨nd, hnd', _, _⟩ := hrep.node
  have hnd0 : R.envAt e = some nd := by simpa [Rd.envAt, henvs] using hnd'
  obtain ⟨σ0, hσ0⟩ := her.1 e nd hnd0
  have hcell0 : EnvHasCell R e i v := hcell.back_of_envRep hx hσ0
  obtain ⟨a0, _, hv0⟩ := hcell0.reads hσ0
  rw [hg.envOrigin hσ0, hg.valOrigin hv0]
  exact ho e σ0 i v hσ0 hcell0

theorem valsRead_same_vals {R R' : Rd}
    (hr : ValsReadOK R) (hx : StoreExtends R R') (hvals : R'.s.vals = R.s.vals) :
    ValsReadOK R' := by
  intro u sl hget
  rw [hvals] at hget
  obtain ⟨a, ha⟩ := hr u sl hget
  exact ⟨a, ha.mono hx⟩

theorem valsRead_push_one {R R' : Rd} {v : nbe.V} {slot : nbe.Slot} {a : CVal}
    (hr : ValsReadOK R) (hx : StoreExtends R R')
    (hvals : R'.s.vals.val = R.s.vals.val ++ [slot]) (hvLen : v.val = R.s.vals.val.length)
    (ha : ReadsVal R' v a) : ValsReadOK R' := by
  intro u sl hget
  rw [hvals] at hget
  by_cases hlt : u.val < R.s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hget
    obtain ⟨a0, ha0⟩ := hr u sl hget
    exact ⟨a0, ha0.mono hx⟩
  · have huEq : u.val = R.s.vals.val.length := by
      have hle := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_append, List.length_singleton] at hle
      omega
    have heq : u = v := UScalar.eq_of_val_eq (huEq.trans hvLen.symm)
    subst heq; exact ⟨a, ha⟩

theorem valsClass_same_vals {W : World} {R R' : Rd}
    (hc : ValsClassOK W R) (hvals : R'.s.vals = R.s.vals) : ValsClassOK W R' := by
  intro u h0 sp n ls c hsv hh
  exact hc u h0 sp n ls c (by simpa [Rd.slotVal, hvals] using hsv) hh

theorem valsStr_same_vals {W : World} {R R' : Rd}
    (hs : ValsStrOK W R) (hvals : R'.s.vals = R.s.vals) : ValsStrOK W R' := by
  intro u e hsv
  exact hs u e (by simpa [Rd.slotVal, hvals] using hsv)

theorem valsStr_push_one {W : World} {R R' : Rd} {slot : nbe.Slot}
    (hs : ValsStrOK W R) (hvals : R'.s.vals.val = R.s.vals.val ++ [slot])
    (hnew : ∀ e, slot.val = .Str e → ∃ s, W.node e = some (.Str s)) :
    ValsStrOK W R' := by
  intro u e hsv
  unfold Rd.slotVal at hsv
  rw [hvals] at hsv
  by_cases hlt : u.val < R.s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hsv
    exact hs u e hsv
  · cases hget : (R.s.vals.val ++ [slot])[u.val]? with
    | none => rw [hget] at hsv; cases hsv
    | some sl =>
      have hle := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_append, List.length_singleton] at hle
      have huEq : u.val = R.s.vals.val.length := by omega
      rw [huEq, List.getElem?_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      have hget' : (R.s.vals.val ++ [slot])[u.val]? = some slot := by
        rw [huEq, List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [hget'] at hsv
      exact hnew e (Option.some.inj hsv)

theorem valsClass_push_one {W : World} {R R' : Rd} {slot : nbe.Slot}
    (hc : ValsClassOK W R) (hvals : R'.s.vals.val = R.s.vals.val ++ [slot])
    (hnew : ∀ n ls c sp, slot.val = .Neutral (.Const n ls c) sp → W.ClassFits n c) :
    ValsClassOK W R' := by
  intro u h0 sp n ls c hsv hh
  subst hh
  unfold Rd.slotVal at hsv
  rw [hvals] at hsv
  by_cases hlt : u.val < R.s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hsv
    exact hc u _ sp n ls c hsv rfl
  · cases hget : (R.s.vals.val ++ [slot])[u.val]? with
    | none => rw [hget] at hsv; cases hsv
    | some sl =>
      have hle := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_append, List.length_singleton] at hle
      have huEq : u.val = R.s.vals.val.length := by omega
      rw [huEq, List.getElem?_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      have hget' : (R.s.vals.val ++ [slot])[u.val]? = some slot := by
        rw [huEq, List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [hget'] at hsv
      exact hnew n ls c sp (Option.some.inj hsv)

theorem closureOrigin_existing {W G G' R}
    (hco : ClosureOriginOK W G R) (hvr : ValsReadOK R) (hg : GhostExtends G G' R)
    {u : nbe.V} {d : U32} {env1 : nbe.EnvId} {body : U32}
    (hsv : R.slotVal u = some (.Lam d env1 body) ∨ R.slotVal u = some (.Pi d env1 body)) :
    UsableBy (G'.handles.val u) (G'.handles.env env1) ∧
    (HasFree W d → ∃ c, G'.handles.val u = .dependent c) ∧
    (HasFree W body → ∃ c, G'.handles.val u = .dependent c) := by
  have ⟨sl, hget, _⟩ : ∃ sl, R.s.vals.val[u.val]? = some sl ∧
      (sl.val = .Lam d env1 body ∨ sl.val = .Pi d env1 body) := by
    rcases hsv with h1 | h1 <;>
    · unfold Rd.slotVal at h1
      cases hg0 : R.s.vals.val[u.val]? with
      | none => simp [hg0] at h1
      | some sl => simp [hg0] at h1; exact ⟨sl, rfl, by simp [h1]⟩
  obtain ⟨a, ha⟩ := hvr u sl hget
  have ⟨huEq, heEq⟩ : G'.handles.val u = G.handles.val u ∧ G'.handles.env env1 = G.handles.env env1 := by
    cases ha with
    | lam hv he =>
      rcases hsv with h1 | h1
      · rw [h1] at hv; cases hv; exact ⟨hg.vals u _ h1, hg.envOrigin he⟩
      · rw [h1] at hv; cases hv
    | pi hv he =>
      rcases hsv with h1 | h1
      · rw [h1] at hv; cases hv
      · rw [h1] at hv; cases hv; exact ⟨hg.vals u _ h1, hg.envOrigin he⟩
    | sort hv | nat hv | str hv | neutral hv _ _ | lamType hv _ _ | unused hv =>
      rcases hsv with h1 | h1 <;> rw [h1] at hv <;> cases hv
  rw [huEq, heEq]
  exact hco.1 u d env1 body hsv

theorem closureOrigin_lamType_existing {W G G' R}
    (hco : ClosureOriginOK W G R) (hvr : ValsReadOK R) (hg : GhostExtends G G' R)
    {u : nbe.V} {d : nbe.V} {env1 : nbe.EnvId} {body : U32}
    (hsv : R.slotVal u = some (.LamType d env1 body)) :
    UsableBy (G'.handles.val u) (G'.handles.val d) ∧
    UsableBy (G'.handles.val u) (G'.handles.env env1) ∧
    (HasFree W body → ∃ c, G'.handles.val u = .dependent c) := by
  have ⟨sl, hget, _⟩ : ∃ sl, R.s.vals.val[u.val]? = some sl ∧ sl.val = .LamType d env1 body := by
    unfold Rd.slotVal at hsv
    cases hg0 : R.s.vals.val[u.val]? with
    | none => simp [hg0] at hsv
    | some sl => simp [hg0] at hsv; exact ⟨sl, rfl, hsv⟩
  obtain ⟨a, ha⟩ := hvr u sl hget
  have ⟨huEq, hdEq, heEq⟩ : G'.handles.val u = G.handles.val u ∧
      G'.handles.val d = G.handles.val d ∧ G'.handles.env env1 = G.handles.env env1 := by
    cases ha with
    | lamType hv hd he =>
      rw [hsv] at hv; cases hv
      exact ⟨hg.vals u _ hsv, hg.valOrigin hd, hg.envOrigin he⟩
    | sort hv | nat hv | str hv | neutral hv _ _ | lam hv _ | pi hv _ | unused hv =>
      rw [hsv] at hv; cases hv
  rw [huEq, hdEq, heEq]
  exact hco.2.1 u d env1 body hsv

theorem closureOrigin_same_slots {W G G' R R'}
    (hco : ClosureOriginOK W G R) (hvr : ValsReadOK R) (hg : GhostExtends G G' R)
    (hslot : ∀ u, R'.slotVal u = R.slotVal u) :
    ClosureOriginOK W G' R' :=
  ⟨fun u d env1 body hsv => closureOrigin_existing hco hvr hg (by rw [hslot u] at hsv; exact hsv),
    fun u d env1 body hsv => closureOrigin_lamType_existing hco hvr hg (by rw [hslot u] at hsv; exact hsv),
    hco.2.2.same_slots hslot⟩

theorem closureOrigin_same_vals {W G G' R R'}
    (hco : ClosureOriginOK W G R) (hvr : ValsReadOK R) (hg : GhostExtends G G' R)
    (hvals : R'.s.vals = R.s.vals) :
    ClosureOriginOK W G' R' :=
  closureOrigin_same_slots hco hvr hg (fun u => by simp [Rd.slotVal, hvals])

theorem closureOrigin_push_one {W G G' R R'} {v : nbe.V} {slot : nbe.Slot}
    (hco : ClosureOriginOK W G R) (hvr : ValsReadOK R) (hg : GhostExtends G G' R)
    (hvals : R'.s.vals.val = R.s.vals.val ++ [slot])
    (hnew : ∀ d env1 body, slot.val = .Lam d env1 body ∨ slot.val = .Pi d env1 body →
      UsableBy (G'.handles.val v) (G'.handles.env env1) ∧
      (HasFree W d → ∃ c, G'.handles.val v = .dependent c) ∧
      (HasFree W body → ∃ c, G'.handles.val v = .dependent c))
    (hvLen : v.val = R.s.vals.val.length)
    (hnewLT : ∀ d env1 body, slot.val = .LamType d env1 body →
      UsableBy (G'.handles.val v) (G'.handles.val d) ∧
      UsableBy (G'.handles.val v) (G'.handles.env env1) ∧
      (HasFree W body → ∃ c, G'.handles.val v = .dependent c))
    (hnewW : ∀ d env1 body, slot.val = .Lam d env1 body ∨ slot.val = .Pi d env1 body →
      (∃ N, Avoids W d N) ∧ ∃ N, Avoids W body N)
    (hnewWT : ∀ d env1 body, slot.val = .LamType d env1 body → ∃ N, Avoids W body N) :
    ClosureOriginOK W G' R' := by
  have hold : ∀ u, u.val < R.s.vals.val.length → R'.slotVal u = R.slotVal u := fun u hlt => by
    unfold Rd.slotVal; rw [hvals, List.getElem?_append_left hlt]
  have hnewSlot : ∀ u x, R'.slotVal u = some x → ¬ u.val < R.s.vals.val.length → slot.val = x := by
    intro u x hsv hlt
    unfold Rd.slotVal at hsv; rw [hvals] at hsv
    cases hg0 : (R.s.vals.val ++ [slot])[u.val]? with
    | none => simp [hg0] at hsv
    | some sl =>
      simp [hg0] at hsv
      have hle := (List.getElem?_eq_some_iff.mp hg0).1
      simp only [List.length_append, List.length_singleton] at hle
      rw [show u.val = R.s.vals.val.length by omega, List.getElem?_append_right (Nat.le_refl _)] at hg0
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg0
      subst hg0; exact hsv
  refine ⟨fun u d env1 body hsv => ?_, fun u d env1 body hsv => ?_,
    fun u d env1 body hsv => ?_, fun u d env1 body hsv => ?_⟩
  · by_cases hlt : u.val < R.s.vals.val.length
    · have hsv0 : R.slotVal u = some (.Lam d env1 body) ∨ R.slotVal u = some (.Pi d env1 body) := by
        rcases hsv with h1 | h1
        · left; unfold Rd.slotVal at h1 ⊢; rw [hvals, List.getElem?_append_left hlt] at h1; exact h1
        · right; unfold Rd.slotVal at h1 ⊢; rw [hvals, List.getElem?_append_left hlt] at h1; exact h1
      exact closureOrigin_existing hco hvr hg hsv0
    · have hget : ∃ sl, (R.s.vals.val ++ [slot])[u.val]? = some sl ∧
          (sl.val = .Lam d env1 body ∨ sl.val = .Pi d env1 body) := by
        rcases hsv with h1 | h1 <;>
        · unfold Rd.slotVal at h1; rw [hvals] at h1
          cases hg0 : (R.s.vals.val ++ [slot])[u.val]? with
          | none => simp [hg0] at h1
          | some sl => simp [hg0] at h1; exact ⟨sl, rfl, by simp [h1]⟩
      obtain ⟨sl, hg0, hsl⟩ := hget
      have hle := (List.getElem?_eq_some_iff.mp hg0).1
      simp only [List.length_append, List.length_singleton] at hle
      have huEq : u.val = R.s.vals.val.length := by omega
      have huv : u = v := UScalar.eq_of_val_eq (huEq.trans hvLen.symm)
      subst huv
      rw [huEq, List.getElem?_append_right (Nat.le_refl _)] at hg0
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg0
      subst hg0
      exact hnew d env1 body hsl
  · by_cases hlt : u.val < R.s.vals.val.length
    · have hsv0 : R.slotVal u = some (.LamType d env1 body) := by
        unfold Rd.slotVal at hsv ⊢; rw [hvals, List.getElem?_append_left hlt] at hsv; exact hsv
      exact closureOrigin_lamType_existing hco hvr hg hsv0
    · unfold Rd.slotVal at hsv; rw [hvals] at hsv
      cases hg0 : (R.s.vals.val ++ [slot])[u.val]? with
      | none => simp [hg0] at hsv
      | some sl =>
        simp [hg0] at hsv
        have hle := (List.getElem?_eq_some_iff.mp hg0).1
        simp only [List.length_append, List.length_singleton] at hle
        have huEq : u.val = R.s.vals.val.length := by omega
        have huv : u = v := UScalar.eq_of_val_eq (huEq.trans hvLen.symm)
        subst huv
        rw [huEq, List.getElem?_append_right (Nat.le_refl _)] at hg0
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg0
        subst hg0
        exact hnewLT d env1 body hsv
  · by_cases hlt : u.val < R.s.vals.val.length
    · exact hco.2.2.1 u d env1 body (by rw [hold u hlt] at hsv; exact hsv)
    · exact hnewW d env1 body (hsv.imp (hnewSlot u _ · hlt) (hnewSlot u _ · hlt))
  · by_cases hlt : u.val < R.s.vals.val.length
    · exact hco.2.2.2 u d env1 body (by rw [hold u hlt] at hsv; exact hsv)
    · exact hnewWT d env1 body (hnewSlot u _ hsv hlt)

theorem neuOrigin_existing {G G' R R'}
    (hno : NeuOriginOK G R) (hvr : ValsReadOK R) (hlh : LocalHeadOK G R) (hx : StoreExtends R R')
    (hg : GhostExtends G G' R) {u : nbe.V} {h0 : nbe.Head} {sp : U32} {vs : List nbe.V}
    (hsv : R.slotVal u = some (.Neutral h0 sp)) (hsp : SpineHandles R' sp vs) :
    G'.handles.val u = (headOrigin G' R' h0).join (LocalOrigin.joinList (vs.map G'.handles.val)) ∧
    (∀ w ∈ vs, UsableBy (G'.handles.val u) (G'.handles.val w)) ∧
    HeadChildrenUsable G' R' h0 (headOrigin G' R' h0) := by
  have ⟨sl, hget, hsl⟩ : ∃ sl, R.s.vals.val[u.val]? = some sl ∧ sl.val = .Neutral h0 sp := by
    unfold Rd.slotVal at hsv
    cases hg0 : R.s.vals.val[u.val]? with
    | none => simp [hg0] at hsv
    | some sl => simp [hg0] at hsv; exact ⟨sl, rfl, hsv⟩
  obtain ⟨a, ha⟩ := hvr u sl hget
  cases ha with
  | neutral hv hh hspR =>
    rw [hsv] at hv; cases hv
    obtain ⟨vs0, hsp0, hfor0⟩ := SpineHandles.of_reads hspR
    have hvsEq : vs = vs0 := hsp.functional (hsp0.mono hx)
    subst hvsEq
    have ⟨heq0, hus0, hhu0⟩ := hno u h0 sp vs hsv hsp0
    refine ⟨?_, fun w hw => ?_, ?_⟩
    · rw [hg.vals u _ hsv, headOrigin_mono hx hg hlh.head_isSome hh, joinList_map_mono hg hfor0]
      exact heq0
    · rw [hg.vals u _ hsv, forall₂_valOrigin_eq hg hfor0 w hw]
      exact hus0 w hw
    · rw [headOrigin_mono hx hg hlh.head_isSome hh]
      exact headChildrenUsable_mono hg hh hhu0
  | _ => simp_all

theorem neuOrigin_same_vals {G G' R R'}
    (hno : NeuOriginOK G R) (hvr : ValsReadOK R) (hlh : LocalHeadOK G R) (hx : StoreExtends R R')
    (hg : GhostExtends G G' R) (hvals : R'.s.vals = R.s.vals) :
    NeuOriginOK G' R' := by
  intro u h0 sp vs hsv hsp
  have hsv0 : R.slotVal u = some (.Neutral h0 sp) := by simpa [Rd.slotVal, hvals] using hsv
  exact neuOrigin_existing hno hvr hlh hx hg hsv0 hsp

theorem neuOrigin_push_one {G G' R R'} {v : nbe.V} {slot : nbe.Slot}
    (hno : NeuOriginOK G R) (hvr : ValsReadOK R) (hlh : LocalHeadOK G R) (hx : StoreExtends R R')
    (hg : GhostExtends G G' R)
    (hvals : R'.s.vals.val = R.s.vals.val ++ [slot]) (hvLen : v.val = R.s.vals.val.length)
    (hnew : ∀ h0 sp vs, slot.val = .Neutral h0 sp → SpineHandles R' sp vs →
      G'.handles.val v = (headOrigin G' R' h0).join (LocalOrigin.joinList (vs.map G'.handles.val)) ∧
      (∀ w ∈ vs, UsableBy (G'.handles.val v) (G'.handles.val w)) ∧
      HeadChildrenUsable G' R' h0 (headOrigin G' R' h0)) :
    NeuOriginOK G' R' := by
  intro u h0 sp vs hsv hsp
  unfold Rd.slotVal at hsv
  rw [hvals] at hsv
  by_cases hlt : u.val < R.s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hsv
    exact neuOrigin_existing hno hvr hlh hx hg hsv hsp
  · cases hget : (R.s.vals.val ++ [slot])[u.val]? with
    | none => rw [hget] at hsv; cases hsv
    | some sl =>
      have hle := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_append, List.length_singleton] at hle
      have huEq : u.val = R.s.vals.val.length := by omega
      have huv : u = v := UScalar.eq_of_val_eq (huEq.trans hvLen.symm)
      subst huv
      rw [huEq, List.getElem?_append_right (Nat.le_refl _)] at hget
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      have hget' : (R.s.vals.val ++ [slot])[u.val]? = some slot := by
        rw [huEq, List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [hget'] at hsv
      exact hnew h0 sp vs (Option.some.inj hsv) hsp

theorem whnf_memo_push_blank {W G G' R R'} {slot : nbe.Slot}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hvals : R'.s.vals.val = R.s.vals.val ++ [slot])
    (hblankW : slot.whnfMemo = nbe.NONE) :
    ∀ (u : nbe.V) (sl : nbe.Slot), R'.s.vals.val[u.val]? = some sl → sl.whnfMemo ≠ nbe.NONE →
      ∃ a b, ReadsVal R' u a ∧ ReadsVal R' sl.whnfMemo b ∧
        ScopedBy a.Below b ∧ UsableBy (G'.handles.val u) (G'.handles.val sl.whnfMemo) ∧
        Evidence W G'.locals (G'.handles.val u) (.whnf a b) := by
  intro u sl hget hne
  rw [hvals] at hget
  by_cases hlt : u.val < R.s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hget
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := hc.whnf u sl hget hne
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc,
      by rw [hg.valOrigin ha, hg.valOrigin hb]; exact hu,
      by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩
  · have hle := (List.getElem?_eq_some_iff.mp hget).1
    simp only [List.length_append, List.length_singleton] at hle
    have huEq : u.val = R.s.vals.val.length := by omega
    rw [huEq, List.getElem?_append_right (Nat.le_refl _)] at hget
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact absurd hblankW hne

theorem dom_memo_push_blank {W G G' R R'} {slot : nbe.Slot}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hvals : R'.s.vals.val = R.s.vals.val ++ [slot])
    (hblankD : slot.domainMemo = nbe.NONE) :
    ∀ (u : nbe.V) (sl : nbe.Slot), R'.s.vals.val[u.val]? = some sl → sl.domainMemo ≠ nbe.NONE →
      ∃ a D, ReadsVal R' u a ∧ ReadsVal R' sl.domainMemo D ∧
        ScopedBy a.Below D ∧ UsableBy (G'.handles.val u) (G'.handles.val sl.domainMemo) ∧
        Evidence W G'.locals (G'.handles.val u) (.dom a D) := by
  intro u sl hget hne
  rw [hvals] at hget
  by_cases hlt : u.val < R.s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hget
    obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := hc.domain u sl hget hne
    exact ⟨a, D, ha.mono hx, hD.mono hx, hsc,
      by rw [hg.valOrigin ha, hg.valOrigin hD]; exact hu,
      by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩
  · have hle := (List.getElem?_eq_some_iff.mp hget).1
    simp only [List.length_append, List.length_singleton] at hle
    have huEq : u.val = R.s.vals.val.length := by omega
    rw [huEq, List.getElem?_append_right (Nat.le_refl _)] at hget
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact absurd hblankD hne

theorem red_memo_push_blank {W G G' R R'} {slot : nbe.Slot}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hvals : R'.s.vals.val = R.s.vals.val ++ [slot])
    (hblankR : slot.red = nbe.NONE) :
    ∀ (u : nbe.V) (sl : nbe.Slot), R'.s.vals.val[u.val]? = some sl →
      sl.red ≠ nbe.NONE → sl.red ≠ STUCK_VAL →
      ∃ a b, ReadsVal R' u a ∧ ReadsVal R' sl.red b ∧
        ScopedBy a.Below b ∧ UsableBy (G'.handles.val u) (G'.handles.val sl.red) ∧
        Evidence W G'.locals (G'.handles.val u) (.step a b) := by
  intro u sl hget hne hst
  rw [hvals] at hget
  by_cases hlt : u.val < R.s.vals.val.length
  · rw [List.getElem?_append_left hlt] at hget
    obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := hc.red u sl hget hne hst
    exact ⟨a, b, ha.mono hx, hb.mono hx, hsc,
      by rw [hg.valOrigin ha, hg.valOrigin hb]; exact hu,
      by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩
  · have hle := (List.getElem?_eq_some_iff.mp hget).1
    simp only [List.length_append, List.length_singleton] at hle
    have huEq : u.val = R.s.vals.val.length := by omega
    rw [huEq, List.getElem?_append_right (Nat.le_refl _)] at hget
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact absurd hblankR hne

theorem same_vals_whnf {W G G' R R'}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hvals : R'.s.vals = R.s.vals) :
    ∀ (u : nbe.V) (sl : nbe.Slot), R'.s.vals.val[u.val]? = some sl → sl.whnfMemo ≠ nbe.NONE →
      ∃ a b, ReadsVal R' u a ∧ ReadsVal R' sl.whnfMemo b ∧
        ScopedBy a.Below b ∧ UsableBy (G'.handles.val u) (G'.handles.val sl.whnfMemo) ∧
        Evidence W G'.locals (G'.handles.val u) (.whnf a b) := by
  intro u sl hget hne
  rw [hvals] at hget
  obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := hc.whnf u sl hget hne
  exact ⟨a, b, ha.mono hx, hb.mono hx, hsc,
    by rw [hg.valOrigin ha, hg.valOrigin hb]; exact hu,
    by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩

theorem same_vals_dom {W G G' R R'}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hvals : R'.s.vals = R.s.vals) :
    ∀ (u : nbe.V) (sl : nbe.Slot), R'.s.vals.val[u.val]? = some sl → sl.domainMemo ≠ nbe.NONE →
      ∃ a D, ReadsVal R' u a ∧ ReadsVal R' sl.domainMemo D ∧
        ScopedBy a.Below D ∧ UsableBy (G'.handles.val u) (G'.handles.val sl.domainMemo) ∧
        Evidence W G'.locals (G'.handles.val u) (.dom a D) := by
  intro u sl hget hne
  rw [hvals] at hget
  obtain ⟨a, D, ha, hD, hsc, hu, hev⟩ := hc.domain u sl hget hne
  exact ⟨a, D, ha.mono hx, hD.mono hx, hsc,
    by rw [hg.valOrigin ha, hg.valOrigin hD]; exact hu,
    by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩

theorem same_vals_red {W G G' R R'}
    (hc : CacheOK W G R) (hx : StoreExtends R R') (hg : GhostExtends G G' R)
    (hvals : R'.s.vals = R.s.vals) :
    ∀ (u : nbe.V) (sl : nbe.Slot), R'.s.vals.val[u.val]? = some sl →
      sl.red ≠ nbe.NONE → sl.red ≠ STUCK_VAL →
      ∃ a b, ReadsVal R' u a ∧ ReadsVal R' sl.red b ∧
        ScopedBy a.Below b ∧ UsableBy (G'.handles.val u) (G'.handles.val sl.red) ∧
        Evidence W G'.locals (G'.handles.val u) (.step a b) := by
  intro u sl hget hne hst
  rw [hvals] at hget
  obtain ⟨a, b, ha, hb, hsc, hu, hev⟩ := hc.red u sl hget hne hst
  exact ⟨a, b, ha.mono hx, hb.mono hx, hsc,
    by rw [hg.valOrigin ha, hg.valOrigin hb]; exact hu,
    by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩

/-! ### 6. `Inv` Preservation for Control Fields and Cache Updates -/

theorem Inv.of_control {W G Δ} {en en' : nbe.Engine}
    (hinv : Inv W G Δ en)
    (hs : en'.s = en.s) (henv : en'.env = en.env) (ht : en'.t = en.t)
    (hpacked : en'.packed = en.packed) (hextra : en'.extra = en.extra)
    (hdm : en'.decl_meta = en.decl_meta)
    (hknown : en'.known = en.known) (hlocs : en'.locals = en.locals)
    (hpar : en'.params = en.params) (hsc : en'.scope = en.scope)
    (huns : en'.unsafe_ = en.unsafe_) (hle : en'.local_eval = en.local_eval)
    (htrial : TrialEvalsOK W G en')
    (hctx : en'.context = en.context := by rfl)
    (hd : en'.d = en.d := by rfl)
    (hlocv : en'.local_values = en.local_values := by rfl)
    (hstr : en'.string_expansion_supported = en.string_expansion_supported := by rfl)
    (hli : en'.local_infer = en.local_infer := by rfl)
    (hregion : en'.region = en.region := by rfl)
    (hkeys : en'.region_subst_keys = en.region_subst_keys := by rfl)
    (hbinders : en'.closures = en.closures := by rfl)
    (eff : Region.Effect W Δ.context G en en' := by exact .growth (.refl _)) :
    EnginePost W G Δ en en' G := by
  have hRd : EngineRd en' = EngineRd en := by
    unfold EngineRd; rw [hs, henv]
  refine ⟨?_, by rw [hRd]; exact .refl _, .refl _ _, henv, ht, hpacked, hextra, hdm, hknown, hlocs,
    by rw [hs], by rw [hs], hpar, hsc, huns, hctx, hd, by rw [hs], by rw [hs],
    eff⟩
  exact
    { world := hinv.world.of_same_static ht hpacked hextra hdm henv hknown hlocs hctx
      intern := hinv.intern.same (by rw [hRd]; exact .refl _) (.refl _ _) henv hregion
      binders := hinv.binders.mono (by rw [hRd]; exact .refl _) (.refl _ _) hbinders
      reverseKeys := hinv.reverseKeys.same (by rw [hRd]; exact .refl _) (by rw [hs]) hkeys (by rw [hregion]; rfl)
      levels := hs ▸ hinv.levels
      clearable := hs ▸ hinv.clearable
      localEvalClearable := hle ▸ hinv.localEvalClearable
      cache := hRd ▸ hinv.cache
      valsRead := hRd ▸ hinv.valsRead
      envsRead := hRd ▸ hinv.envsRead
      envOrigin := hRd ▸ hinv.envOrigin
      valsClass := hRd ▸ hinv.valsClass
      closureOrigin := hRd ▸ hinv.closureOrigin
      neuOrigin := hRd ▸ hinv.neuOrigin
      localHead := hRd ▸ hinv.localHead
      frame := frame_mono hinv.frame (.refl _ _) (by rw [hs]) hpar hsc huns
      localEval := localEval_mono hinv.localEval (by rw [hRd]; exact .refl _) (.refl _ _) hle
      trialEvals := htrial
      spinesPos := hs ▸ hinv.spinesPos
      extra := hinv.extra.mono (by rw [hRd]; exact .refl _) (.refl _ _)
        (by rw [hs]) hlocv hlocs (by rw [hs]) (by rw [hs]) hstr rfl (.inl (by rw [hs]))
        hli (by rw [hs]) (by rw [hs]) (by rw [hs]) (by rw [hs]) (by rw [hs]) (by rw [hs]) }

theorem Inv.of_heartbeat {W G Δ} {en en' : nbe.Engine}
    {r : core.result.Result Unit nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.heartbeat en = ok (r, en')) :
    EnginePost W G Δ en en' G := by
  have he := (heartbeat_spec h).1
  exact hinv.of_control (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he])
    (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he])
    (by rw [he]) (by rw [he]; exact hinv.trialEvals)
    (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he])
    (by rw [he]; exact .growth (.refl _))

theorem Inv.setPropVal {W G Δ} {en : nbe.Engine} {v : nbe.V}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hv : ReadsVal (EngineRd en) v (.sort Lvl.zero))
    (ho : G.handles.val v = .independent) :
    EnginePost W G Δ en { en with s := { en.s with prop_val := v } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with prop_val := v } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setPropVal hv ho
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setConsts {W G Δ} {en : nbe.Engine}
    {t' : table.Table nbe.V} {k : U64} {sub e : U32} {v : nbe.V}
    {f : Assign → Assign} {a : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (ht' : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.consts k v = ok t')
    (hkVal : k.val = sub.val * 2 ^ 32 + e.val)
    (he : e.val < U32.max)
    (hsub : (EngineRd en).SubstReads sub f)
    (hv : ReadsVal (EngineRd en) v a)
    (hcl : Closed a)
    (ho : G.handles.val v = .independent)
    (hev : ∀ σ, σ.subst = f → Evidence W G.locals .independent (.eval σ e a)) :
    EnginePost W G Δ en { en with s := { en.s with consts := t' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with consts := t' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have live := table_key_pair_live hkVal (.inr he)
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := { hinv.clearable with consts := hinv.clearable.consts.insert live ht' }
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setConsts (fun _ _ hk => table_insert_has ht' hk) hkVal hsub hv hcl ho hev
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setConstSubstLists {W G Δ} {en : nbe.Engine}
    {t' : table.Table nbe.List} {k : U64} {sub e : U32} {ls : nbe.List}
    {f : Assign → Assign} {n : U32} {us : expr_ast.universe_args.UniverseArgs} {usL : List Lvl}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (ht' : table.Table.insert nbe.List.Insts.CoreMarkerCopy nbe.List.Insts.CoreDefaultDefault
      en.s.const_subst_lists k ls = ok t')
    (hkVal : k.val = sub.val * 2 ^ 32 + e.val)
    (hActive : sub ≠ nbe.NONE)
    (hsub : (EngineRd en).SubstReads sub f)
    (hnode : W.node e = some (.Const n us))
    (hargs : W.args us = some usL)
    (hls : (EngineRd en).LvlsReads ls (usL.map (fun u φ => u (f φ)))) :
    EnginePost W G Δ en { en with s := { en.s with const_subst_lists := t' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with const_subst_lists := t' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have live := table_key_pair_live hkVal (.inl (subst_index_lt_max hActive))
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := { hinv.clearable with const_subst_lists := hinv.clearable.const_subst_lists.insert live ht' }
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setConstSubstLists (fun _ _ hk => table_insert_has ht' hk) hkVal hsub hnode hargs hls
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setEval {W G Δ} {en : nbe.Engine}
    {t' : table.Table nbe.V} {k : U64} {envId : nbe.EnvId} {e : U32} {v : nbe.V}
    {σ : CEnv} {a : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (ht' : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.s.eval k v = ok t')
    (hkVal : k.val = envId.val * 2 ^ 32 + e.val)
    (henv : EnvRep (EngineRd en) envId σ)
    (hv : ReadsVal (EngineRd en) v a)
    (hsc : ScopedBy σ.Below a)
    (hu : UsableBy (G.handles.env envId) (G.handles.val v))
    (hev : Evidence W G.locals (G.handles.env envId) (.eval σ e a)) :
    EnginePost W G Δ en { en with s := { en.s with eval := t' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with eval := t' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have live := table_key_pair_live hkVal (.inl (env_slot_lt_max hinv.clearable henv.node.choose_spec.1))
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := { hinv.clearable with eval := hinv.clearable.eval.insert live ht' }
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setEval (fun _ _ hk => table_insert_has ht' hk) hkVal henv hv hsc hu hev
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

theorem Inv.setLocalEval {W G Δ} {en : nbe.Engine}
    {t' : table.Table nbe.V} {k : U64} {root : nbe.EnvId} {e : U32} {v : nbe.V}
    {σ : CEnv} {a : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (ht' : table.Table.insert nbe.V.Insts.CoreMarkerCopy nbe.V.Insts.CoreDefaultDefault
      en.local_eval k v = ok t')
    (hkVal : k.val = root.val * 2 ^ 32 + e.val)
    (hroot : EnvRep (EngineRd en) root σ)
    (hv : ReadsVal (EngineRd en) v a)
    (hsc : ScopedBy σ.Below a)
    (hu : UsableBy (.dependent Δ.context) (G.handles.val v))
    (hev : Evidence W G.locals (.dependent Δ.context) (.eval σ e a)) :
    EnginePost W G Δ en { en with local_eval := t' } G := by
  refine ⟨?_, .refl _, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern
      binders := hinv.binders
      reverseKeys := hinv.reverseKeys
      levels := hinv.levels
      clearable := hinv.clearable
      localEvalClearable := hinv.localEvalClearable.insert
        (table_key_pair_live hkVal (.inl (env_slot_lt_max hinv.clearable hroot.node.choose_spec.1))) ht'
      cache := hinv.cache
      valsRead := hinv.valsRead
      envsRead := hinv.envsRead
      envOrigin := hinv.envOrigin
      valsClass := hinv.valsClass
      closureOrigin := hinv.closureOrigin
      neuOrigin := hinv.neuOrigin
      localHead := hinv.localHead
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := fun k' v' hk' => by
        rcases table_insert_has ht' hk' with ⟨rfl, rfl⟩ | hold
        · exact ⟨root, e, σ, a, hkVal, hroot, hv, hsc, hu, hev⟩
        · exact hinv.localEval k' v' hold
      trialEvals := hinv.trialEvals
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono (.refl _) (.refl _ _) }

theorem Inv.setWhnf {W G Δ} {en : nbe.Engine}
    {v w : nbe.V} {slot : nbe.Slot} {h : nbe.Head} {sp : U32} {a b : CVal}
    (hinv : Inv W G Δ en)
    (guard : ∀ f, en.region = some f → ¬ UScalar.cast .Usize v < f.vals_mark)
    (hget : en.s.vals.val[v.val]? = some slot)
    (hneu : slot.val = .Neutral h sp)
    (ha : ReadsVal (EngineRd en) v a)
    (hb : ReadsVal (EngineRd en) w b)
    (hsc : ScopedBy a.Below b)
    (hu : UsableBy (G.handles.val v) (G.handles.val w))
    (hev : Evidence W G.locals (G.handles.val v) (.whnf a b)) :
    let i := UScalar.cast .Usize v
    EnginePost W G Δ en
      { en with s := { en.s with vals := en.s.vals.set i { slot with whnf_or_domain := w } } } G := by
  intro i
  have hiVal : i.val = v.val := cast_u32_usize_val v
  have hgetI : en.s.vals.val[i.val]? = some slot := hiVal ▸ hget
  have hx := StoreExtends.set_whnf (env := en.env) (w := w) hgetI
  have hlt : i.val < en.s.vals.val.length := (List.getElem?_eq_some_iff.mp hgetI).1
  have hslotEq : ∀ u, (EngineRd { en with s := { en.s with vals := en.s.vals.set i { slot with whnf_or_domain := w } } }).slotVal u =
      (EngineRd en).slotVal u := by
    intro u
    simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq]
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt, hgetI]; rfl
    · rw [List.getElem?_set_ne (Ne.symm heq)]
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx (vals := Region.write_slot guard) (fresh := .same hslotEq)⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := hinv.clearable.set_val
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setWhnf hget hneu ha hb hsc hu hev
      valsRead := fun u sl hgetU => by
        rw [alloc.vec.Vec.set_val_eq] at hgetU
        by_cases heq : u.val = i.val
        · have huv : u = v := UScalar.eq_of_val_eq (heq.trans hiVal)
          subst huv; exact ⟨a, ha.mono hx⟩
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
          obtain ⟨a0, ha0⟩ := hinv.valsRead u sl hgetU
          exact ⟨a0, ha0.mono hx⟩
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := fun u h0 sp0 n ls c hsv hh => hinv.valsClass u h0 sp0 n ls c (hslotEq u ▸ hsv) hh
      closureOrigin := closureOrigin_same_slots hinv.closureOrigin hinv.valsRead (.refl _ _) hslotEq
      neuOrigin := fun u h0 sp0 vs hsv hsp =>
        neuOrigin_existing hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (hslotEq u ▸ hsv) hsp
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) (hvalsStr := .inr (fun u e hsv => hinv.extra.valsStr u e (hslotEq u ▸ hsv))) }

theorem Inv.setRed {W G Δ} {en : nbe.Engine}
    {v : nbe.V} {r : U32} {slot : nbe.Slot}
    (hinv : Inv W G Δ en)
    (guard : ∀ f, en.region = some f → ¬ UScalar.cast .Usize v < f.vals_mark)
    (hget : en.s.vals.val[v.val]? = some slot)
    (hr : r ≠ nbe.NONE → r ≠ STUCK_VAL →
      ∃ a b, ReadsVal (EngineRd en) v a ∧ ReadsVal (EngineRd en) r b ∧
        ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val r) ∧
        Evidence W G.locals (G.handles.val v) (.step a b)) :
    let i := UScalar.cast .Usize v
    EnginePost W G Δ en
      { en with s := { en.s with vals := en.s.vals.set i { slot with red := r } } } G := by
  intro i
  have hiVal : i.val = v.val := cast_u32_usize_val v
  have hgetI : en.s.vals.val[i.val]? = some slot := hiVal ▸ hget
  have hx := StoreExtends.set_red (env := en.env) (r := r) hgetI
  have hlt : i.val < en.s.vals.val.length := (List.getElem?_eq_some_iff.mp hgetI).1
  have hslotEq : ∀ u, (EngineRd { en with s := { en.s with vals := en.s.vals.set i { slot with red := r } } }).slotVal u =
      (EngineRd en).slotVal u := by
    intro u
    simp only [Rd.slotVal, alloc.vec.Vec.set_val_eq]
    by_cases heq : u.val = i.val
    · rw [heq, List.getElem?_set_self hlt, hgetI]; rfl
    · rw [List.getElem?_set_ne (Ne.symm heq)]
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .growth hx (vals := Region.write_slot guard) (fresh := .same hslotEq)⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := hinv.clearable.set_val
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setRed hget hr
      valsRead := fun u sl hgetU => by
        rw [alloc.vec.Vec.set_val_eq] at hgetU
        by_cases heq : u.val = i.val
        · have huv : u = v := UScalar.eq_of_val_eq (heq.trans hiVal)
          subst huv
          obtain ⟨a0, ha0⟩ := hinv.valsRead u slot hget
          exact ⟨a0, ha0.mono hx⟩
        · rw [List.getElem?_set_ne (Ne.symm heq)] at hgetU
          obtain ⟨a0, ha0⟩ := hinv.valsRead u sl hgetU
          exact ⟨a0, ha0.mono hx⟩
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := fun u h0 sp0 n ls c hsv hh => hinv.valsClass u h0 sp0 n ls c (hslotEq u ▸ hsv) hh
      closureOrigin := closureOrigin_same_slots hinv.closureOrigin hinv.valsRead (.refl _ _) hslotEq
      neuOrigin := fun u h0 sp0 vs hsv hsp =>
        neuOrigin_existing hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (hslotEq u ▸ hsv) hsp
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) (hvalsStr := .inr (fun u e hsv => hinv.extra.valsStr u e (hslotEq u ▸ hsv))) }

theorem Inv.setProps {W G Δ} {en : nbe.Engine}
    {m' : std.collections.hash.map.HashMap nbe.V Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {v : nbe.V} {b : Bool} {a : CVal}
    (hinv : Inv W G Δ en) (idle : en.region = none)
    (hins : ∀ v' b', (v', b') ∈ m'.contents.entries →
      (v' = v ∧ b' = b) ∨ (v', b') ∈ en.s.props.contents.entries)
    (ha : ReadsVal (EngineRd en) v a)
    (hev : Evidence W G.locals (G.handles.val v) (.isProp a b)) :
    EnginePost W G Δ en { en with s := { en.s with props := m' } } G := by
  have hx : StoreExtends (EngineRd en) (EngineRd { en with s := { en.s with props := m' } }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨?_, hx, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .base idle idle⟩
  exact
    { world := hinv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
      intern := hinv.intern.same hx (.refl _ _) rfl rfl
      binders := hinv.binders.mono hx (.refl _ _) rfl
      reverseKeys := hinv.reverseKeys.same hx rfl rfl rfl
      levels := hinv.levels
      clearable := by cases hinv.clearable; constructor <;> assumption
      localEvalClearable := hinv.localEvalClearable
      cache := hinv.cache.setProps hins ha hev
      valsRead := valsRead_same_vals hinv.valsRead hx rfl
      envsRead := envsRead_same_envs hinv.envsRead hx rfl
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) rfl
      valsClass := hinv.valsClass
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) rfl
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) rfl
      localHead := localHead_mono hinv.localHead hx (.refl _ _) rfl
      frame := frame_mono hinv.frame (.refl _ _) rfl rfl rfl rfl
      localEval := localEval_mono hinv.localEval hx (.refl _ _) rfl
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) rfl
      spinesPos := hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) }

/-! ### 7. `Inv` Preservation for Outside-`Core` Primitives -/

theorem Inv.of_sort {W G Δ} {en en' : nbe.Engine} {l : U32} {v : nbe.V} {u : Lvl}
    (hinv : Inv W G Δ en) (hl : (EngineRd en).LvlReads l u)
    (h : nbe.Engine.sort en l = ok (v, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.sort u) ∧ G'.handles.val v = .independent := by
  obtain ⟨hslot, hx, hcl', hsorts', _, _, _, _⟩ := sort_spec hinv.clearable hinv.cache.sorts hinv.intern.sorts h
  obtain ⟨heq, hsortsHas, edit, hcases⟩ := sort_engine_eq h
  have hvRead : ReadsVal (EngineRd en') v (.sort u) := .sort hslot (hx.lvl hl)
  rcases hcases with ⟨rfl, hhas⟩ | ⟨hvLen, hvalsEq⟩
  · exact ⟨G, EnginePost.refl hinv, hvRead, by
      rcases hhas with mem | ⟨f, active, mem⟩
      · exact hinv.cache.sortsOrigin _ _ mem
      · exact ((hinv.intern f active).sorts _ _ mem).2⟩
  · let G' := G.withVal v .independent
    have hg : GhostExtends G G' (EngineRd en) :=
      Ghost.withVal_extends (slotVal_none_of_ge (Nat.le_of_eq hvLen.symm))
    have hGv : G'.handles.val v = .independent := by simp [G', Ghost.withVal]
    have hc' : CacheOK W G' (EngineRd en') :=
      hinv.cache.of_growth hx hg (by rw [heq])
        (whnf_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.whnfMemo]))
        (dom_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo]))
        (red_memo_push_blank hinv.cache hx hg hvalsEq rfl)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq]) (by rw [heq]) (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        ⟨hsorts', fun k w hk => by
          rcases hsortsHas k w hk with ⟨_, rfl⟩ | hold
          · exact hGv
          · obtain ⟨_, _, hsw⟩ := hinv.cache.sorts k w hold
            exact (hg.vals w _ hsw).trans (hinv.cache.sortsOrigin k w hold)⟩
        ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.listTables.mono hx
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.imported.mono hx (by rw [heq]))
        (hinv.cache.constLists.mono hx (by rw [heq]))
        (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.substLevels.mono hx (by rw [heq]))
        (hinv.cache.substLists.mono hx (by rw [heq]))
        ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.envChain.mono_same_envs (by rw [heq]))
        (hinv.cache.substRoots_mono hx hg (by rw [heq]))
        (by rw [heq])
        (hinv.cache.keyEnv.mono_same hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
        (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
    refine ⟨G', ⟨?_, hx, hg, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by
        rw [heq] at hx ⊢
        exact Region.Effect.growth hx (.edit edit)
          (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
          (fresh := .scalar hvalsEq hvLen hGv trivial)
          (tables := by intro f hf _; rw [Region.edited_table edit hf]; rfl)⟩,
      hvRead, hGv⟩
    exact
      { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        intern := hinv.intern.addSort hx hg (by rw [heq]) hslot hGv edit
        binders := hinv.binders.mono hx hg (by rw [heq])
        reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) edit.mark
        levels := by rw [heq]; exact hinv.levels
        clearable := hcl'
        localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
        cache := hc'
        valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hvRead
        envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
        envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by rw [heq])
        valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun _ _ _ _ h' => by cases h')
        closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') hvLen (fun _ _ _ h' => by cases h') (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') (fun _ _ _ h' => by cases h')
        neuOrigin := neuOrigin_push_one hinv.neuOrigin hinv.valsRead hinv.localHead hx hg hvalsEq hvLen (fun _ _ _ h' => by cases h')
        localHead := localHead_mono hinv.localHead hx hg (by rw [heq])
        frame := frame_mono hinv.frame hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        localEval := localEval_mono hinv.localEval hx hg (by rw [heq])
        trialEvals := trialEvals_mono hinv.trialEvals hx hg (by rw [heq])
        spinesPos := by rw [heq]; exact hinv.spinesPos
        extra := hinv.extra.mono hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
          (.inr (valsStr_push_one hinv.extra.valsStr hvalsEq (fun _ h' => by cases h')))
          (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.natAllocation {W G Δ} {en en' : nbe.Engine} {n : num_bigint.biguint.BigUint} {v : nbe.V}
    {i i0 : U32}
    (hinv : Inv W G Δ en)
    (hslot : (EngineRd en').slotVal v = some (.Nat i)) (hnatAt : (EngineRd en').NatAt i n.val)
    (hx : StoreExtends (EngineRd en) (EngineRd en')) (hcl' : StoreClearable en'.s)
    (hnatIds' : NatIdsOK (EngineRd en'))
    (heq : en' = { en with s := { en.s with vals := en'.s.vals, nats := en'.s.nats, nats_bytes := en'.s.nats_bytes, nat_ids := en'.s.nat_ids }, region := en'.region })
    (hnatHas : ∀ b w, (b, w) ∈ en'.s.nat_ids.contents.entries →
      w = v ∨ (b, w) ∈ en.s.nat_ids.contents.entries)
    (edit : ScratchEdit en.region en'.region (fun t u =>
      en'.s.nat_ids = en.s.nat_ids ∧ u = { t with nat_ids := u.nat_ids } ∧
      ∀ b w, (b, w) ∈ u.nat_ids.contents.entries →
        (b = alloc.sync.Arc.new n ∧ w = v) ∨ (b, w) ∈ t.nat_ids.contents.entries))
    (hvLen : v.val = en.s.vals.val.length)
    (hvalsEq : en'.s.vals.val = en.s.vals.val ++
      [{ val := .Nat i0, whnf_or_domain := nbe.NONE, red := nbe.NONE }]) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.nat n.val) ∧ G'.handles.val v = .independent := by
  have hvRead : ReadsVal (EngineRd en') v (.nat n.val) := .nat hslot hnatAt
  let G' := G.withVal v .independent
  have hg : GhostExtends G G' (EngineRd en) :=
    Ghost.withVal_extends (slotVal_none_of_ge (Nat.le_of_eq hvLen.symm))
  have hGv : G'.handles.val v = .independent := by simp [G', Ghost.withVal]
  have hc' : CacheOK W G' (EngineRd en') :=
    hinv.cache.of_growth hx hg (by rw [heq])
      (whnf_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.whnfMemo]))
      (dom_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo]))
      (red_memo_push_blank hinv.cache hx hg hvalsEq rfl)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hnatIds', fun b w hm => by
        rcases hnatHas b w hm with rfl | hold
        · exact hGv
        · obtain ⟨_, hsw, _⟩ := hinv.cache.natIds b w hold
          exact (hg.vals w _ hsw).trans (hinv.cache.natIdsOrigin b w hold)⟩
      (hinv.cache.listTables.mono hx
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.imported.mono hx (by rw [heq]))
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.substLevels.mono hx (by rw [heq]))
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx hg (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  refine ⟨G', ⟨?_, hx, hg, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by
      rw [heq] at hx ⊢
      exact Region.Effect.growth hx (.edit edit)
        (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
        (fresh := .scalar hvalsEq hvLen hGv trivial)
        (tables := by intro f hf _; rw [Region.edited_table edit hf]; rfl)⟩,
    hvRead, hGv⟩
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      intern := hinv.intern.addNat hx hg (by rw [heq]) hslot hnatAt hGv edit
      binders := hinv.binders.mono hx hg (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) edit.mark
      levels := by rw [heq]; exact hinv.levels
      clearable := hcl'
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hvRead
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by rw [heq])
      valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun _ _ _ _ h' => by cases h')
      closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') hvLen (fun _ _ _ h' => by cases h') (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') (fun _ _ _ h' => by cases h')
      neuOrigin := neuOrigin_push_one hinv.neuOrigin hinv.valsRead hinv.localHead hx hg hvalsEq hvLen (fun _ _ _ h' => by cases h')
      localHead := localHead_mono hinv.localHead hx hg (by rw [heq])
      frame := frame_mono hinv.frame hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx hg (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx hg (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inr (valsStr_push_one hinv.extra.valsStr hvalsEq (fun _ h' => by cases h')))
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_nat {W G Δ} {en en' : nbe.Engine} {n : num_bigint.biguint.BigUint} {v : nbe.V}
    (hinv : Inv W G Δ en) (h : nbe.Engine.nat en n = ok (v, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.nat n.val) ∧ G'.handles.val v = .independent := by
  obtain ⟨⟨i, hslot, hnatAt⟩, _, hx, hcl', hnatIds', _, _, _, _, _⟩ :=
    nat_spec hinv.clearable hinv.cache.natIds hinv.intern.nats h
  obtain ⟨heq, hnatHas, edit, hcases⟩ := nat_engine_eq h
  have hvRead : ReadsVal (EngineRd en') v (.nat n.val) := .nat hslot hnatAt
  rcases hcases with ⟨rfl, b, hmem⟩ | ⟨hvLen, i0, hvalsEq⟩
  · exact ⟨G, EnginePost.refl hinv, hvRead, by
      rcases hmem with mem | ⟨f, active, mem⟩
      · exact hinv.cache.natIdsOrigin b v mem
      · exact ((hinv.intern f active).nats b v mem).2⟩
  · exact hinv.natAllocation (n := n) hslot hnatAt hx hcl' hnatIds' heq hnatHas edit hvLen hvalsEq

theorem Inv.of_constant {W G Δ} {en en' : nbe.Engine} {n : U32} {levels : nbe.List}
    {v : nbe.V} {us : List Lvl}
    (hinv : Inv W G Δ en) (hl : (EngineRd en).LvlsReads levels us)
    (h : nbe.Engine.constant en n levels = ok (v, en')) :
    ∃ G' c, EnginePost W G Δ en en' G' ∧ W.ClassFits n c ∧
      ReadsVal (EngineRd en') v (.neutral (.const n us c) []) ∧ G'.handles.val v = .independent := by
  obtain ⟨⟨c, hslot, hcCls⟩, hx, hcl', hheads', _, _, _, _⟩ :=
    constant_spec hinv.clearable hinv.cache.heads hinv.intern.heads hinv.world.declMetaClass
      (list_read_lt_max hinv.clearable hl) h
  obtain ⟨heq, hheadsHas, edit, hcases⟩ := constant_engine_eq (list_read_lt_max hinv.clearable hl) h
  have hcW : c = W.cls n := by
    have hvw0 : nbe.Engine.view en = ok (nbe.View.mk en.t en.s en.packed en.extra
        en.decl_meta en.env en.known) := rfl
    let emptyDm : Slice env.DeclMeta := Slice.from [] (by simp)
    have hvwEmpty : (nbe.View.mk en.t en.s en.packed en.extra emptyDm en.env en.known).decl_meta.val = [] := rfl
    have hcls0 : nbe.View.class (nbe.View.mk en.t en.s en.packed en.extra en.decl_meta en.env en.known) n = ok c := by
      rw [hinv.world.declMetaClass _ (nbe.View.mk en.t en.s en.packed en.extra emptyDm en.env en.known) n rfl rfl rfl hvwEmpty]
      exact hcCls _ rfl hvwEmpty
    exact hinv.world.cls _ n c hvw0 hcls0
  have hfit : W.ClassFits n c := .inl hcW
  have hvRead : ReadsVal (EngineRd en') v (.neutral (.const n us c) []) :=
    .neutral hslot (.const (hx.lvls hl)) (Reads.spine_zero (hx.spines _ _ hinv.cache.spines0))
  rcases hcases with ⟨rfl, key, hhas⟩ | ⟨hvLen, c0, _, hvalsEq⟩
  · exact ⟨G, c, EnginePost.refl hinv, hfit, hvRead, by
      rcases hhas with mem | ⟨f, active, mem⟩
      · exact (hinv.cache.headsOrigin key v mem).2
      · exact ((hinv.intern f active).heads key v mem).2.1⟩
  · have hcEq : c0 = c := by
      have h1 : (EngineRd en').slotVal v = some (.Neutral (.Const n levels c0) 0#u32) := by
        simp [Rd.slotVal, hvalsEq, hvLen]
      rw [h1] at hslot; cases hslot; rfl
    cases hcEq
    let G' := G.withVal v .independent
    have hg : GhostExtends G G' (EngineRd en) :=
      Ghost.withVal_extends (slotVal_none_of_ge (Nat.le_of_eq hvLen.symm))
    have hGv : G'.handles.val v = .independent := by simp [G', Ghost.withVal]
    have hc' : CacheOK W G' (EngineRd en') :=
      hinv.cache.of_growth hx hg (by rw [heq])
        (whnf_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.whnfMemo]))
        (dom_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo]))
        (red_memo_push_blank hinv.cache hx hg hvalsEq rfl)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq]) (by rw [heq]) (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hheads', fun k w hk => by
          rcases hheadsHas k w hk with rfl | hold
          · exact ⟨by simp [hslot], hGv⟩
          · obtain ⟨hvS, ho⟩ := hinv.cache.headsOrigin k w hold
            obtain ⟨xv, hxv⟩ := Option.isSome_iff_exists.mp hvS
            exact ⟨by simp [hx.vals w xv hxv], (hg.vals w xv hxv).trans ho⟩⟩
        ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.listTables.mono hx
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.imported.mono hx (by rw [heq]))
        (hinv.cache.constLists.mono hx (by rw [heq]))
        (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.substLevels.mono hx (by rw [heq]))
        (hinv.cache.substLists.mono hx (by rw [heq]))
        ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.envChain.mono_same_envs (by rw [heq]))
        (hinv.cache.substRoots_mono hx hg (by rw [heq]))
        (by rw [heq])
        (hinv.cache.keyEnv.mono_same hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
        (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
    refine ⟨G', c, ⟨?_, hx, hg, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by
        rw [heq] at hx ⊢
        exact Region.Effect.growth hx (.edit edit)
          (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
          (fresh := .other hvalsEq (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
          (tables := by intro f hf _; rw [Region.edited_table edit hf]; rfl)⟩,
      hfit, hvRead, hGv⟩
    exact
      { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        intern := hinv.intern.addHead hx hg (by rw [heq]) hslot hcCls hGv edit
        binders := hinv.binders.mono hx hg (by rw [heq])
        reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) edit.mark
        levels := by rw [heq]; exact hinv.levels
        clearable := hcl'
        localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
        cache := hc'
        valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hvRead
        envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
        envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by rw [heq])
        valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun n' ls' c' sp' h' => by
          cases h'; exact hfit)
        closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') hvLen (fun _ _ _ h' => by cases h') (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') (fun _ _ _ h' => by cases h')
        neuOrigin := neuOrigin_push_one hinv.neuOrigin hinv.valsRead hinv.localHead hx hg hvalsEq hvLen (fun h0 sp0 vs h' hsp => by
          cases h'
          have hnil : vs = [] := hsp.functional (SpineHandles.zero (hx.spines _ _ hinv.cache.spines0))
          subst hnil
          exact ⟨by simpa [headOrigin, LocalOrigin.joinList, LocalOrigin.join] using hGv,
            (fun _ hm => nomatch hm), trivial⟩)
        localHead := localHead_mono hinv.localHead hx hg (by rw [heq])
        frame := frame_mono hinv.frame hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        localEval := localEval_mono hinv.localEval hx hg (by rw [heq])
        trialEvals := trialEvals_mono hinv.trialEvals hx hg (by rw [heq])
        spinesPos := by rw [heq]; exact hinv.spinesPos
        extra := hinv.extra.mono hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
          (.inr (valsStr_push_one hinv.extra.valsStr hvalsEq (fun _ h' => by cases h')))
          (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

private theorem Inv.literalNat {W G Δ} {en e1 : nbe.Engine} {id : U32} {v1 : nbe.V}
    {out : nbe.Engine} {k} (hinv : Inv W G Δ en) (hWnode : W.node id = some (.Nat k))
    (hnat : nbe.Engine.nat en k = ok (v1, e1))
    (hhm : nbe.region.Engine.insert_literal e1 id v1 = ok out) :
    ∃ G' a, EnginePost W G Δ en out G' ∧ ReadsVal (EngineRd out) v1 a ∧
      ((∃ k, W.node id = some (.Nat k) ∧ a = .nat k.val) ∨
       (∃ s, W.node id = some (.Str s) ∧ a = .str id)) ∧
      G'.handles.val v1 = .independent := by
  obtain ⟨shape, hlitMem, edit⟩ := literal_engine_eq hhm
  rw [shape]
  let hm := out.s.literals
  obtain ⟨G1, hp1, hr1, hgo1⟩ := Inv.of_nat hinv hnat
  have hx2 : StoreExtends (EngineRd e1) (EngineRd { e1 with s := { e1.s with literals := hm }, region := out.region }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hc2 : CacheOK W G1 (EngineRd { e1 with s := { e1.s with literals := hm }, region := out.region }) :=
    hp1.inv.cache.of_growth hx2 (.refl _ _) rfl
      (same_vals_whnf hp1.inv.cache hx2 (.refl _ _) rfl)
      (same_vals_dom hp1.inv.cache hx2 (.refl _ _) rfl)
      (same_vals_red hp1.inv.cache hx2 (.refl _ _) rfl)
      rfl (fun _ _ hk => hk) (fun _ _ hk => hk) rfl (fun _ _ hk => hk) (fun _ _ hk => hk)
      rfl rfl rfl (fun _ _ hk => hk)
      ⟨hp1.inv.cache.sorts.mono hx2 (fun _ _ hk => hk),
        hp1.inv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => hk)⟩
      ⟨hp1.inv.cache.vars.mono hx2 (fun _ _ hk => hk),
        hp1.inv.cache.varsOrigin_mono hx2 (.refl _ _) (fun _ _ hk => hk)⟩
      ⟨hp1.inv.cache.heads.mono hx2 rfl (fun _ _ hk => hk),
        hp1.inv.cache.headsOrigin_mono hx2 (.refl _ _) (fun _ _ hk => hk)⟩
      ⟨fun e0 w hm' => by
        rcases hlitMem e0 w hm' with ⟨rfl, rfl⟩ | hold
        · exact .inl ⟨k, hWnode, hr1.mono hx2⟩
        · rcases hp1.inv.cache.literals e0 w hold with ⟨k0, hn0, hr0⟩ | ⟨s0, hn0, hr0⟩
          · exact .inl ⟨k0, hn0, hr0.mono hx2⟩
          · exact .inr ⟨s0, hn0, hr0.mono hx2⟩,
       fun e0 w hm' => by
        rcases hlitMem e0 w hm' with ⟨rfl, rfl⟩ | hold
        · exact hgo1
        · exact hp1.inv.cache.literalsOrigin e0 w hold⟩
      ⟨hp1.inv.cache.natIds.mono hx2 (fun _ _ hk => hk),
        hp1.inv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => hk)⟩
      (hp1.inv.cache.listTables.mono hx2 (fun _ _ hk => hk) (fun _ _ hk => hk) (fun _ _ hk => hk))
      (hp1.inv.cache.imported.mono hx2 rfl) (hp1.inv.cache.constLists.mono hx2 rfl)
      (hp1.inv.cache.constSubstLists.mono hx2 (fun _ _ hk => hk))
      (hp1.inv.cache.substLevels.mono hx2 rfl) (hp1.inv.cache.substLists.mono hx2 rfl)
      ⟨hp1.inv.cache.extended.mono hx2 (fun _ hk => hk),
        hp1.inv.cache.extendedOrigin_mono hx2 (.refl _ _) (fun _ hk => hk)⟩
      hp1.inv.cache.envChain (hp1.inv.cache.substRoots_mono hx2 (.refl _ _) rfl) rfl
      (hp1.inv.cache.keyEnv.mono_same hx2 (.refl _ _) rfl rfl rfl rfl rfl rfl)
      rfl (hp1.inv.cache.substIds.mono hx2 (fun _ _ h => h))
  have hp2 : EnginePost W G1 Δ e1 { e1 with s := { e1.s with literals := hm }, region := out.region } G1 :=
    ⟨{ world := hp1.inv.world.of_same_static rfl rfl rfl rfl rfl rfl rfl
       intern := hp1.inv.intern.addLiteral hx2 (.refl _ _) rfl (.inl ⟨k, hWnode, hr1.mono hx2⟩) hgo1 edit
       binders := hp1.inv.binders.mono hx2 (.refl _ _) rfl
       reverseKeys := hp1.inv.reverseKeys.same hx2 rfl rfl edit.mark
       levels := hp1.inv.levels
       clearable := by cases hp1.inv.clearable; constructor <;> assumption
       localEvalClearable := hp1.inv.localEvalClearable
       cache := hc2
       valsRead := valsRead_same_vals hp1.inv.valsRead hx2 rfl
       envsRead := envsRead_same_envs hp1.inv.envsRead hx2 rfl
       envOrigin := envOrigin_same_envs hp1.inv.envOrigin hp1.inv.envsRead hx2 (.refl _ _) rfl
       valsClass := hp1.inv.valsClass
       closureOrigin := closureOrigin_same_vals hp1.inv.closureOrigin hp1.inv.valsRead (.refl _ _) rfl
       neuOrigin := neuOrigin_same_vals hp1.inv.neuOrigin hp1.inv.valsRead hp1.inv.localHead hx2 (.refl _ _) rfl
       localHead := localHead_mono hp1.inv.localHead hx2 (.refl _ _) rfl
       frame := frame_mono hp1.inv.frame (.refl _ _) rfl rfl rfl rfl
       localEval := localEval_mono hp1.inv.localEval hx2 (.refl _ _) rfl
       trialEvals := trialEvals_mono hp1.inv.trialEvals hx2 (.refl _ _) rfl
       spinesPos := hp1.inv.spinesPos
       extra := hp1.inv.extra.mono hx2 (.refl _ _) },
     hx2, .refl _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     .growth hx2 (.edit edit) (tables := by intro f hf _; unfold hm; rw [Region.edited_table edit hf]; rfl)⟩
  exact ⟨G1, .nat k.val, hp1.trans hp2, hr1.mono hx2, .inl ⟨k, hWnode, rfl⟩, hgo1⟩

theorem Inv.literalStr {W G Δ} {en e1 : nbe.Engine} {id : U32} {v1 : nbe.V}
    {out : nbe.Engine} {s} (hinv : Inv W G Δ en) (hWnode : W.node id = some (.Str s))
    (hpush : nbe.Engine.push en (.Str id) = ok (v1, e1))
    (hhm : nbe.region.Engine.insert_literal e1 id v1 = ok out) :
    ∃ G' a, EnginePost W G Δ en out G' ∧ ReadsVal (EngineRd out) v1 a ∧
      ((∃ k, W.node id = some (.Nat k) ∧ a = .nat k.val) ∨
       (∃ s, W.node id = some (.Str s) ∧ a = .str id)) ∧
      G'.handles.val v1 = .independent := by
  obtain ⟨shape, hlitMem, edit⟩ := literal_engine_eq hhm
  rw [shape]
  let hm := out.s.literals
  obtain ⟨hvLen, hvalsEq, hslot, he1, hx1, hcl1⟩ := push_spec hpush
  have hx2 : StoreExtends (EngineRd e1) (EngineRd { e1 with s := { e1.s with literals := hm }, region := out.region }) :=
    StoreExtends.of_same_arenas rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hx := hx1.trans hx2
  have hcl' : StoreClearable { e1.s with literals := hm } := by
    have h1 := hcl1 hinv.clearable; cases h1; constructor <;> assumption
  have heq : { e1 with s := { e1.s with literals := hm }, region := out.region } =
      { en with s := { en.s with vals := e1.s.vals, literals := hm }, region := out.region } := by rw [he1]
  let G' := G.withVal v1 .independent
  have hg : GhostExtends G G' (EngineRd en) :=
    Ghost.withVal_extends (slotVal_none_of_ge (Nat.le_of_eq hvLen.symm))
  have frame : e1.region = en.region := by rw [he1]
  have literals : e1.s.literals = en.s.literals := by rw [he1]
  rw [frame, literals] at edit
  have hGv : G'.handles.val v1 = .independent := by simp [G', Ghost.withVal]
  have hvRead : ReadsVal (EngineRd { e1 with s := { e1.s with literals := hm }, region := out.region }) v1 (.str id) :=
    .str (hx2.vals v1 _ hslot)
  have hc' : CacheOK W G' (EngineRd { e1 with s := { e1.s with literals := hm }, region := out.region }) :=
    hinv.cache.of_growth hx hg (by rw [heq])
      (whnf_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.whnfMemo]))
      (dom_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo]))
      (red_memo_push_blank hinv.cache hx hg hvalsEq rfl)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨fun e0 w hm' => by
        rcases hlitMem e0 w hm' with ⟨rfl, rfl⟩ | hold
        · exact .inr ⟨s, hWnode, hvRead⟩
        · rw [he1] at hold
          rcases hinv.cache.literals e0 w hold with ⟨k0, hn0, hr0⟩ | ⟨s0, hn0, hr0⟩
          · exact .inl ⟨k0, hn0, hr0.mono hx⟩
          · exact .inr ⟨s0, hn0, hr0.mono hx⟩,
       fun e0 w hm' => by
        rcases hlitMem e0 w hm' with ⟨rfl, rfl⟩ | hold
        · exact hGv
        · rw [he1] at hold
          rcases hinv.cache.literals e0 w hold with ⟨_, _, hr0⟩ | ⟨_, _, hr0⟩
          · exact (hg.valOrigin hr0).trans (hinv.cache.literalsOrigin e0 w hold)
          · exact (hg.valOrigin hr0).trans (hinv.cache.literalsOrigin e0 w hold)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.listTables.mono hx
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.imported.mono hx (by rw [heq]))
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.substLevels.mono hx (by rw [heq]))
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx hg (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
    (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  refine ⟨G', .str id, ⟨?_, hx, hg, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by
      rw [heq] at hx ⊢
      exact Region.Effect.growth hx (.edit edit)
        (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
        (fresh := .scalar hvalsEq hvLen hGv trivial)
        (tables := by intro f hf _; unfold hm; rw [Region.edited_table edit hf]; rfl)⟩,
    hvRead, .inr ⟨s, hWnode, rfl⟩, hGv⟩
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      intern := hinv.intern.addLiteral hx hg (by rw [heq]) (.inr ⟨s, hWnode, hvRead⟩) hGv edit
      binders := hinv.binders.mono hx hg (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) edit.mark
      levels := by rw [heq]; exact hinv.levels
      clearable := hcl'
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hvRead
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by rw [heq])
      valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun _ _ _ _ h' => by cases h')
      closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') hvLen (fun _ _ _ h' => by cases h') (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') (fun _ _ _ h' => by cases h')
      neuOrigin := neuOrigin_push_one hinv.neuOrigin hinv.valsRead hinv.localHead hx hg hvalsEq hvLen (fun _ _ _ h' => by cases h')
      localHead := localHead_mono hinv.localHead hx hg (by rw [heq])
      frame := frame_mono hinv.frame hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx hg (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx hg (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inr (valsStr_push_one hinv.extra.valsStr hvalsEq (fun _ h' => by cases h'; exact ⟨s, hWnode⟩)))
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_literal {W G Δ} {en en' : nbe.Engine} {id : U32} {v : nbe.V}
    (hinv : Inv W G Δ en)
    (hnd : (∃ k, W.node id = some (.Nat k)) ∨ (∃ s, W.node id = some (.Str s)))
    (h : nbe.Engine.literal en id = ok (v, en')) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v a ∧
      ((∃ k, W.node id = some (.Nat k) ∧ a = .nat k.val) ∨
       (∃ s, W.node id = some (.Str s) ∧ a = .str id)) ∧
      G'.handles.val v = .independent := by
  unfold nbe.Engine.literal at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | some v0 =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have found : LiteralEntry W (EngineRd en) id v0 ∧ G.handles.val v0 = .independent := by
      rcases lookup_literal_mem ho with mem | ⟨f, active, mem⟩
      · exact ⟨hinv.cache.literals id v0 mem, hinv.cache.literalsOrigin id v0 mem⟩
      · exact (hinv.intern f active).literals id v0 mem
    obtain ⟨entry, hgo⟩ := found
    rcases entry with ⟨k, hn, hr⟩ | ⟨s, hn, hr⟩
    · exact ⟨G, .nat k.val, EnginePost.refl hinv, hr, .inl ⟨k, hn, rfl⟩, hgo⟩
    · exact ⟨G, .str id, EnginePost.refl hinv, hr, .inr ⟨s, hn, rfl⟩, hgo⟩
  | none =>
    obtain ⟨vw, hvw, h⟩ := bind_eq_ok h
    obtain ⟨pn, hpn, h⟩ := bind_eq_ok h
    obtain ⟨pk, hpk, h⟩ := bind_eq_ok h
    have hpkEq : pk = pn.kind := (Result.ok_injective hpk).symm
    subst hpkEq
    obtain ⟨node, hWnode0, _, _, _, _, _, _, _, _, _, hNat, hStr⟩ := hinv.world.packed vw id pn hvw hpn
    cases hkind : pn.kind with
    | Nat =>
      simp only [hkind] at h
      obtain ⟨k, hkNode, hkAt⟩ := hNat hkind
      have hWnode : W.node id = some (.Nat k) := hkNode ▸ hWnode0
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨idx, hidx, h⟩ := bind_eq_ok h
      have hidxEq : idx = pn.a := (Result.ok_injective hidx).symm
      subst hidxEq
      obtain ⟨bu, hbu, h⟩ := bind_eq_ok h
      have hbuEq : bu = k := hkAt st bu hst hbu
      rw [hbuEq] at h
      obtain ⟨n2, hn2, h⟩ := bind_eq_ok h
      rw [num_bigint.biguint.BigUint.Insts.CoreCloneClone.clone_spec] at hn2
      cases Result.ok_injective hn2
      obtain ⟨⟨v1, e1⟩, hnat, h⟩ := bind_eq_ok h
      obtain ⟨_, hhm, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hinv.literalNat hWnode hnat hhm
    | Str =>
      simp only [hkind] at h
      obtain ⟨s, hsNode, _⟩ := hStr hkind
      have hWnode : W.node id = some (.Str s) := hsNode ▸ hWnode0
      obtain ⟨⟨v1, e1⟩, hpush, h⟩ := bind_eq_ok h
      obtain ⟨_, hhm, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact hinv.literalStr hWnode hpush hhm
    | Bound =>
      obtain ⟨_, hWnode1, h1, _⟩ := hinv.world.packed vw id pn hvw hpn
      have := h1 hkind; subst this; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn
    | Free =>
      obtain ⟨_, hWnode1, _, h2, _⟩ := hinv.world.packed vw id pn hvw hpn
      have := h2 hkind; subst this; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn
    | «Sort» =>
      obtain ⟨_, hWnode1, _, _, h3, _⟩ := hinv.world.packed vw id pn hvw hpn
      have := h3 hkind; subst this; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn
    | Const =>
      obtain ⟨_, hWnode1, _, _, _, h4, _⟩ := hinv.world.packed vw id pn hvw hpn
      obtain ⟨_, h0, _⟩ := h4 hkind; subst h0; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn
    | App =>
      obtain ⟨_, hWnode1, _, _, _, _, h5, _⟩ := hinv.world.packed vw id pn hvw hpn
      have := h5 hkind; subst this; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn
    | Lam =>
      obtain ⟨_, hWnode1, _, _, _, _, _, h6, _⟩ := hinv.world.packed vw id pn hvw hpn
      have := h6 hkind; subst this; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn
    | Pi =>
      obtain ⟨_, hWnode1, _, _, _, _, _, _, h7, _⟩ := hinv.world.packed vw id pn hvw hpn
      have := h7 hkind; subst this; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn
    | Let =>
      obtain ⟨_, hWnode1, _, _, _, _, _, _, _, h8, _⟩ := hinv.world.packed vw id pn hvw hpn
      obtain ⟨_, _, h0, _⟩ := h8 hkind; subst h0; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn
    | Proj =>
      obtain ⟨_, hWnode1, _, _, _, _, _, _, _, _, h9, _⟩ := hinv.world.packed vw id pn hvw hpn
      obtain ⟨_, _, h0, _⟩ := h9 hkind; subst h0; rcases hnd with ⟨_, hwn⟩ | ⟨_, hwn⟩ <;> rw [hWnode1] at hwn <;> cases hwn

theorem Inv.of_import_level_src {W G Δ} {en en' : nbe.Engine} {l r : U32} {u : Lvl}
    (hinv : Inv W G Δ en) (hl : W.level l = some u)
    (h : nbe.Engine.import_level en l = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (EngineRd en').LvlReads r u ∧ LvlMatchesSrc W en'.s.u.levels r l := by
  obtain ⟨hw', hx, hcl', himp', hread, hmatch, heq⟩ :=
    import_level_spec hinv.world.srcLevels hinv.world.srcLevelCell hinv.levels hinv.clearable hinv.cache.imported hl h
  refine ⟨⟨?_, hx, .refl _ _, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by
      rw [heq] at hx ⊢
      exact Region.Effect.growth hx⟩, hread, hmatch⟩
  have hc' : CacheOK W G (EngineRd en') :=
    hinv.cache.of_growth hx (.refl _ _) (by rw [heq])
      (same_vals_whnf hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_dom hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_red hinv.cache hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.listTables.mono hx
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk))
      himp'
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.substLevels.mono hx (by rw [heq]))
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      intern := hinv.intern.same hx (.refl _ _) (by rw [heq]) (by rw [heq])
      binders := hinv.binders.mono hx (.refl _ _) (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (by rw [heq]; rfl)
      levels := hw'
      clearable := hcl'
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx (by rw [heq])
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) (by rw [heq])
      valsClass := valsClass_same_vals hinv.valsClass (by rw [heq])
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) (by rw [heq])
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (by rw [heq])
      localHead := localHead_mono hinv.localHead hx (.refl _ _) (by rw [heq])
      frame := frame_mono hinv.frame (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx (.refl _ _) (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_import_level {W G Δ} {en en' : nbe.Engine} {l r : U32} {u : Lvl}
    (hinv : Inv W G Δ en) (hl : W.level l = some u)
    (h : nbe.Engine.import_level en l = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (EngineRd en').LvlReads r u :=
  let ⟨hp, hr, _⟩ := Inv.of_import_level_src hinv hl h
  ⟨hp, hr⟩

theorem Inv.of_const_levels_src {W G Δ} {en en' : nbe.Engine} {id n : U32}
    {tus : expr_ast.universe_args.UniverseArgs} {r : nbe.List} {ls : List Lvl}
    (hinv : Inv W G Δ en) (hid : W.node id = some (.Const n tus)) (hargs : W.args tus = some ls)
    (h : nbe.Engine.const_levels en id = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (EngineRd en').LvlsReads r ls ∧
      LvlsMatchesSrc W (EngineRd en') r (Leap.EndStatement.UniverseArgs.toList tus) := by
  obtain ⟨hw', hx, hcl', himp', hlists', hclists', hread, hmatch, heq⟩ :=
    const_levels_spec hinv.world.srcLevels hinv.world.srcLevelCell
      (fun vw us hvw hus => hinv.world.universeArgs vw id n tus us hvw hid hus)
      hinv.levels hinv.clearable hinv.cache.imported hinv.cache.listTables hinv.cache.constLists
      hinv.cache.lists0 hid hargs h
  refine ⟨⟨?_, hx, .refl _ _, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by
      rw [heq] at hx ⊢
      exact Region.Effect.growth hx⟩, hread, hmatch⟩
  have hc' : CacheOK W G (EngineRd en') :=
    hinv.cache.of_growth hx (.refl _ _) (by rw [heq])
      (same_vals_whnf hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_dom hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_red hinv.cache hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      hlists' himp' hclists'
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.substLevels.mono hx (by rw [heq]))
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      intern := hinv.intern.same hx (.refl _ _) (by rw [heq]) (by rw [heq])
      binders := hinv.binders.mono hx (.refl _ _) (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (by rw [heq]; rfl)
      levels := hw'
      clearable := hcl'
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx (by rw [heq])
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) (by rw [heq])
      valsClass := valsClass_same_vals hinv.valsClass (by rw [heq])
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) (by rw [heq])
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (by rw [heq])
      localHead := localHead_mono hinv.localHead hx (.refl _ _) (by rw [heq])
      frame := frame_mono hinv.frame (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx (.refl _ _) (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_const_levels {W G Δ} {en en' : nbe.Engine} {id n : U32}
    {tus : expr_ast.universe_args.UniverseArgs} {r : nbe.List} {ls : List Lvl}
    (hinv : Inv W G Δ en) (hid : W.node id = some (.Const n tus)) (hargs : W.args tus = some ls)
    (h : nbe.Engine.const_levels en id = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (EngineRd en').LvlsReads r ls :=
  let ⟨hp, hr, _⟩ := Inv.of_const_levels_src hinv hid hargs h
  ⟨hp, hr⟩

theorem Inv.of_subst_level {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {l r : U32}
    {σ : CEnv} {u : Lvl}
    (hinv : Inv W G Δ en) (henv : EnvRep (EngineRd en) env1 σ) (hl : (EngineRd en).LvlReads l u)
    (h : nbe.Engine.subst_level en env1 l = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (EngineRd en').LvlReads r (u.under σ) := by
  obtain ⟨hw', hx, hcl', hslev', hread, stable, heq⟩ :=
    subst_level_spec hinv.levels hinv.clearable hinv.cache.substLevels henv hl h
  refine ⟨⟨?_, hx, .refl _ _, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by
      rw [heq] at hx ⊢
      exact Region.Effect.growth hx
        (tables := by intro f hf _; rw [stable f hf]; rfl)⟩, hread⟩
  have hc' : CacheOK W G (EngineRd en') :=
    hinv.cache.of_growth hx (.refl _ _) (by rw [heq])
      (same_vals_whnf hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_dom hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_red hinv.cache hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.listTables.mono hx
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.imported.mono hx (by rw [heq]))
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      hslev'
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      intern := hinv.intern.same hx (.refl _ _) (by rw [heq]) (by rw [heq])
      binders := hinv.binders.mono hx (.refl _ _) (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (by rw [heq]; rfl)
      levels := hw'
      clearable := hcl'
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx (by rw [heq])
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) (by rw [heq])
      valsClass := valsClass_same_vals hinv.valsClass (by rw [heq])
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) (by rw [heq])
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (by rw [heq])
      localHead := localHead_mono hinv.localHead hx (.refl _ _) (by rw [heq])
      frame := frame_mono hinv.frame (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx (.refl _ _) (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_subst_list {W G Δ} {en en' : nbe.Engine} {env1 : nbe.EnvId} {l r : nbe.List}
    {σ : CEnv} {us : List Lvl}
    (hinv : Inv W G Δ en) (henv : EnvRep (EngineRd en) env1 σ) (hl : (EngineRd en).LvlsReads l us)
    (h : nbe.Engine.subst_list en env1 l = ok (r, en')) :
    EnginePost W G Δ en en' G ∧ (EngineRd en').LvlsReads r (us.map (·.under σ)) := by
  obtain ⟨hw', hx, hcl', hlists', hslev', hslist', hread, stable, heq⟩ :=
    subst_list_spec hinv.levels hinv.clearable hinv.cache.listTables
      hinv.cache.substLevels hinv.cache.substLists henv hl hinv.cache.lists0 h
  refine ⟨⟨?_, hx, .refl _ _, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by
      rw [heq] at hx ⊢
      exact Region.Effect.growth hx
        (tables := by intro f hf _; rw [(stable f hf).1, (stable f hf).2]; rfl)⟩, hread⟩
  have hc' : CacheOK W G (EngineRd en') :=
    hinv.cache.of_growth hx (.refl _ _) (by rw [heq])
      (same_vals_whnf hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_dom hinv.cache hx (.refl _ _) (by rw [heq]))
      (same_vals_red hinv.cache hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      hlists'
      (hinv.cache.imported.mono hx (by rw [heq]))
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      hslev' hslist'
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx (.refl _ _) (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      intern := hinv.intern.same hx (.refl _ _) (by rw [heq]) (by rw [heq])
      binders := hinv.binders.mono hx (.refl _ _) (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (by rw [heq]; rfl)
      levels := hw'
      clearable := hcl'
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_same_vals hinv.valsRead hx (by rw [heq])
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) (by rw [heq])
      valsClass := valsClass_same_vals hinv.valsClass (by rw [heq])
      closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) (by rw [heq])
      neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (by rw [heq])
      localHead := localHead_mono hinv.localHead hx (.refl _ _) (by rw [heq])
      frame := frame_mono hinv.frame (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx (.refl _ _) (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_never_zero {W G Δ} {en en' : nbe.Engine} {n : U32}
    {res : core.result.Result Bool nbe.Fail}
    (hinv : Inv W G Δ en) (h : nbe.Engine.never_zero en n = ok (res, en')) :
    EnginePost W G Δ en en' G ∧ (res = .Ok true → NeverZeroOwner W n) := by
  have ⟨he, _, hnz⟩ := never_zero_spec hinv.world.srcLevels
    (fun d hd => let ⟨di, h1, _, _, h2, _, _⟩ := hinv.world.decl _ n d rfl hd; ⟨di, h1, h2⟩)
    (fun d np ni ctors rec refl nst all resLvl idx h1 h2 =>
      hinv.world.indResLevel n d np ni ctors rec refl nst all resLvl idx h1 h2) h
  exact ⟨hinv.of_control (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he])
    (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he])
    (by rw [he]) (by rw [he]; exact hinv.trialEvals)
    (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he])
    (by rw [he]; exact .growth (.refl _)), hnz⟩

theorem Inv.of_extend {W G Δ} {en en' : nbe.Engine} {parent e' : nbe.EnvId} {val : nbe.V}
    {σ : CEnv} {a : CVal}
    (hinv : Inv W G Δ en) (hp : EnvRep (EngineRd en) parent σ) (hv : ReadsVal (EngineRd en) val a)
    (hparAllow : (G.handles.env parent).Allows Δ) (hvalAllow : (G.handles.val val).Allows Δ)
    (h : nbe.Engine.extend en parent val = ok (e', en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      EnvRep (EngineRd en') e' (σ.push a) ∧
      UsableBy ((G.handles.env parent).join (G.handles.val val)) (G'.handles.env e') := by
  obtain ⟨hx, edit, envBound, hch', hext', hrep', heq, hcases⟩ :=
    extend_spec hinv.clearable.extended (fun f active => (hinv.intern f active).ready.extended)
      hinv.clearable.envsBound hinv.cache.envChain (hinv.intern.extended hinv.cache.extended) hp hv h
  have hready' := edit.base hinv.clearable.extended
  have hno : en'.s.envs.val[nbe.NONE.val]? = none :=
    List.getElem?_eq_none (by
      have noneVal : nbe.NONE.val = U32.max := by
        simp [nbe.NONE, core.num.U32.MAX, U32.max, U32.numBits, U32.rMax]
      rwa [noneVal])
  have hcl' : StoreClearable en'.s := by
    have envsNonempty : en'.s.envs.val ≠ [] := by
      intro empty
      obtain ⟨node, read, _, _⟩ := hrep'.node
      simp [Rd.envAt, empty] at read
    have sameSpines : en'.s.spines = en.s.spines := by rw [heq]
    have init : en'.s.spines.val ≠ [] → en'.s.vals.val ≠ [] ∧ en'.s.envs.val ≠ [] := by
      intro hs
      refine ⟨?_, envsNonempty⟩
      have sameVals : en'.s.vals = en.s.vals := by rw [heq]
      rw [sameVals]
      exact (hinv.clearable.initialized (sameSpines ▸ hs)).1
    rw [heq] at ⊢ hready' envBound init
    exact { hinv.clearable with extended := hready', envsBound := envBound, initialized := init }
  rcases hcases with ⟨hwasIn, hsub, he'Envs, _, nd0, hnd0, hpar0, hval0⟩ |
      ⟨hfresh, envPre, hidx, hnewAtOnly, hprunedNew, hnewCell, nd1, hnd1, hpar1, hval1⟩
  · -- Cache hit in `en.s.extended`: `G' = G`!
    obtain ⟨nd', hnd', _, _, hu⟩ := hinv.intern.origin hinv.cache e' hwasIn
    rw [hnd0] at hnd'; cases hnd'
    rw [hpar0, hval0] at hu
    have origins : ∀ x, ExtHas en' x → BindingOrigin G (EngineRd en') x :=
      fun x mem => (hinv.intern.origin hinv.cache x (hsub x mem)).mono hx (.refl _ _)
    have hc' : CacheOK W G (EngineRd en') :=
      hinv.cache.of_growth hx (.refl _ _) (by rw [heq])
        (same_vals_whnf hinv.cache hx (.refl _ _) (by rw [heq]))
        (same_vals_dom hinv.cache hx (.refl _ _) (by rw [heq]))
        (same_vals_red hinv.cache hx (.refl _ _) (by rw [heq]))
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq]) (by rw [heq]) (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.listTables.mono hx
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.imported.mono hx (by rw [heq]))
        (hinv.cache.constLists.mono hx (by rw [heq]))
        (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.substLevels.mono hx (by rw [heq]))
        (hinv.cache.substLists.mono hx (by rw [heq]))
        ⟨hext'.base, fun x mem => origins x (.inl mem)⟩
        hch' (hinv.cache.substRoots_mono hx (.refl _ _) (by rw [heq])) (by rw [heq])
        (hinv.cache.keyEnv.mono_same hx (.refl _ _) (by rw [heq]) (by rw [heq]) he'Envs (by rw [heq]) (by rw [heq]) (by rw [heq]))
        (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
    refine ⟨G, ⟨?_, hx, .refl _ _, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by
        rw [heq] at hx ⊢
        exact Region.Effect.growth hx (Region.ext_route edit).1
          (envs := fun _ _ _ _ p => by rw [he'Envs]; exact p.envs)
          (tables := by intro f hf _; rw [(Region.ext_route edit).2 f hf]; rfl)⟩,
      hrep', by rw [hu]; exact .refl _⟩
    exact
      { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        intern := hinv.intern.binding hx (.refl _ _) (by rw [heq]) edit hext' origins
        binders := hinv.binders.mono hx (.refl _ _) (by rw [heq])
        reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (ext_mark edit)
        levels := by rw [heq]; exact hinv.levels
        clearable := hcl'
        localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
        cache := hc'
        valsRead := valsRead_same_vals hinv.valsRead hx (by rw [heq])
        envsRead := envsRead_same_envs hinv.envsRead hx he'Envs
        envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) he'Envs
        valsClass := valsClass_same_vals hinv.valsClass (by rw [heq])
        closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) (by rw [heq])
        neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) (by rw [heq])
        localHead := localHead_mono hinv.localHead hx (.refl _ _) (by rw [heq])
        frame := frame_mono hinv.frame (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        localEval := localEval_mono hinv.localEval hx (.refl _ _) (by rw [heq])
        trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) (by rw [heq])
        spinesPos := by rw [heq]; exact hinv.spinesPos
        extra := hinv.extra.mono hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
          (.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }
  · -- Cache miss: freshly allocated `e'`!
    let oNew := (G.handles.env parent).join (G.handles.val val)
    let G' := G.withEnv e' oNew
    have hg : GhostExtends G G' (EngineRd en) := Ghost.withEnv_extends hfresh
    have hGe' : G'.handles.env e' = oNew := by simp [G', Ghost.withEnv]
    have hparEq : G'.handles.env parent = G.handles.env parent := hg.envOrigin hp
    have hvalEq : G'.handles.val val = G.handles.val val := hg.valOrigin hv
    have origins : ∀ x, ExtHas en' x → BindingOrigin G' (EngineRd en') x := by
      intro x mem
      rcases hidx x mem with rfl | old
      · refine ⟨nd1, hnd1, ?_, ?_, ?_⟩
        · rw [hpar1]; exact EnvRep.isSome (hp.mono hx)
        · rw [hval1]; exact ReadsVal.isSome (hv.mono hx)
        · rw [hpar1, hval1, hparEq, hvalEq, hGe']
      · exact (hinv.intern.origin hinv.cache x old).mono hx hg
    have hc' : CacheOK W G' (EngineRd en') :=
      hinv.cache.of_growth hx hg (by rw [heq])
        (same_vals_whnf hinv.cache hx hg (by rw [heq]))
        (same_vals_dom hinv.cache hx hg (by rw [heq]))
        (same_vals_red hinv.cache hx hg (by rw [heq]))
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq]) (by rw [heq]) (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.listTables.mono hx
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.imported.mono hx (by rw [heq]))
        (hinv.cache.constLists.mono hx (by rw [heq]))
        (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.substLevels.mono hx (by rw [heq]))
        (hinv.cache.substLists.mono hx (by rw [heq]))
        ⟨hext'.base, fun x mem => origins x (.inl mem)⟩
        hch' (hinv.cache.substRoots_mono hx hg (by rw [heq])) (by rw [heq])
        (hinv.cache.keyEnv.mono hx hg
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ hk => by rw [heq] at hk; exact hk)
          hprunedNew
          (fun _ hk _ => by rw [heq] at hk; exact hk)
          (fun _ _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk))
        (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
    refine ⟨G', ⟨?_, hx, hg, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by
        rw [heq] at hx ⊢
        exact Region.Effect.growth hx (Region.ext_route edit).1
          (envs := fun _ _ _ _ p => p.envs.trans envPre)
          (tables := by intro f hf _; rw [(Region.ext_route edit).2 f hf]; rfl)⟩,
      hrep', by rw [hGe']; exact .refl _⟩
    exact
      { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        intern := hinv.intern.binding hx hg (by rw [heq]) edit hext' origins
        binders := hinv.binders.mono hx hg (by rw [heq])
        reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (ext_mark edit)
        levels := by rw [heq]; exact hinv.levels
        clearable := hcl'
        localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
        cache := hc'
        valsRead := valsRead_same_vals hinv.valsRead hx (by rw [heq])
        envsRead := ⟨fun e0 nd hnd => by
          rcases hnewAtOnly e0 nd hnd with rfl | h0
          · exact ⟨σ.push a, hrep'⟩
          · obtain ⟨σ0, hσ0⟩ := hinv.envsRead.1 e0 nd h0
            exact ⟨σ0, hσ0.mono hx⟩,
          hno⟩
        envOrigin := fun e0 σ0 j v hrep0 hcell0 => by
          obtain ⟨nd, hnd', _, _⟩ := hrep0.node
          rcases hnewAtOnly e0 nd hnd' with rfl | h0
          · rcases hnewCell j v hcell0 with ⟨_, rfl⟩ | ⟨k, _, hparCell⟩
            · rw [hGe', hvalEq]
              exact (LocalOrigin.join_allows_refines hparAllow hvalAllow).2.2
            · obtain ⟨a0, _, hv0⟩ := hparCell.reads hp
              rw [hGe', hg.valOrigin hv0]
              exact (hinv.envOrigin parent σ k v hp hparCell).trans
                (LocalOrigin.join_allows_refines hparAllow hvalAllow).2.1
          · obtain ⟨σ1, hσ1⟩ := hinv.envsRead.1 e0 nd h0
            have hcell1 : EnvHasCell (EngineRd en) e0 j v := hcell0.back_of_envRep hx hσ1
            obtain ⟨a1, _, hv1⟩ := hcell1.reads hσ1
            rw [hg.envOrigin hσ1, hg.valOrigin hv1]
            exact hinv.envOrigin e0 σ1 j v hσ1 hcell1
        valsClass := valsClass_same_vals hinv.valsClass (by rw [heq])
        closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead hg (by rw [heq])
        neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx hg (by rw [heq])
        localHead := localHead_mono hinv.localHead hx hg (by rw [heq])
        frame := frame_mono hinv.frame hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        localEval := localEval_mono hinv.localEval hx hg (by rw [heq])
        trialEvals := trialEvals_mono hinv.trialEvals hx hg (by rw [heq])
        spinesPos := by rw [heq]; exact hinv.spinesPos
        extra := hinv.extra.mono hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
          (.inl (by rw [heq])) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_neutral_apply_slice {W G Δ} {en en' : nbe.Engine}
    {head : nbe.Head} {prefix_sp : U32} {extra : Slice nbe.V} {v : nbe.V}
    {ch : CHead} {base extraCodes : List CVal} {bvs : List nbe.V}
    (hinv : Inv W G Δ en)
    (hhead : Reads (EngineRd en) .head head ch)
    (hsp : Reads (EngineRd en) .spine prefix_sp base)
    (hbvs : SpineHandles (EngineRd en) prefix_sp bvs)
    (hextra : List.Forall₂ (ReadsVal (EngineRd en)) extra.val extraCodes)
    (hcls : ∀ n ls c, head = .Const n ls c → W.ClassFits n c)
    (hheadUsable : HeadChildrenUsable G (EngineRd en) head (headOrigin G (EngineRd en) head))
    (hcompat : ∀ u ∈ bvs ++ extra.val,
      UsableBy (((headOrigin G (EngineRd en) head).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList (extra.val.map G.handles.val))) (G.handles.val u))
    (h : nbe.Engine.neutral_apply_slice en head prefix_sp extra = ok (v, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.neutral ch (base ++ extraCodes)) ∧
      G'.handles.val v =
        ((headOrigin G (EngineRd en) head).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
          (LocalOrigin.joinList (extra.val.map G.handles.val)) := by
  obtain ⟨hx, hcl', hread, heq, edit, hspPos, hcases⟩ :=
    neutral_apply_slice_spec hinv.clearable (fun f active => (hinv.intern f active).ready.neus)
      ⟨0#u32, hinv.cache.spines0⟩ hhead hsp hextra h
  rcases hcases with ⟨hvalsSame, sp', hslot0, hspH⟩ | ⟨hvLen, sp', hvalsEq, hspH⟩
  · -- Cache hit: `en'.s.vals = en.s.vals`!
    have hsp' := hspH bvs hbvs
    have hGv : G.handles.val v =
        ((headOrigin G (EngineRd en) head).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
          (LocalOrigin.joinList (extra.val.map G.handles.val)) := by
      have h1 := (neuOrigin_existing hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) hslot0 hsp').1
      rw [headOrigin_mono hx (.refl _ _) hinv.localHead.head_isSome hhead, List.map_append, LocalOrigin.joinList_append,
        ← LocalOrigin.join_assoc] at h1
      exact h1
    have hc' : CacheOK W G (EngineRd en') :=
      hinv.cache.of_growth hx (.refl _ _) (by rw [heq])
        (same_vals_whnf hinv.cache hx (.refl _ _) hvalsSame)
        (same_vals_dom hinv.cache hx (.refl _ _) hvalsSame)
        (same_vals_red hinv.cache hx (.refl _ _) hvalsSame)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq]) (by rw [heq]) (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.sortsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.varsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.headsOrigin_mono hx (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.literalsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.natIdsOrigin_mono (.refl _ _) (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.listTables.mono hx
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.imported.mono hx (by rw [heq]))
        (hinv.cache.constLists.mono hx (by rw [heq]))
        (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.substLevels.mono hx (by rw [heq]))
        (hinv.cache.substLists.mono hx (by rw [heq]))
        ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.extendedOrigin_mono hx (.refl _ _) (fun _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.envChain.mono_same_envs (by rw [heq]))
        (hinv.cache.substRoots_mono hx (.refl _ _) (by rw [heq]))
        (by rw [heq])
        (hinv.cache.keyEnv.mono_same hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
      (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
    refine ⟨G, ⟨?_, hx, .refl _ _, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by
        rw [heq] at hx ⊢
        exact Region.Effect.growth hx (Region.neus_route edit).1
          (vals := by intro _ _ _ _ p; rw [hvalsSame]; exact p.vals)
          (fresh := .same (by intro v; rw [hvalsSame]; rfl))
          (tables := by intro f hf _; rw [(Region.neus_route edit).2 f hf]; rfl)⟩,
      hread, hGv⟩
    exact
      { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        intern := hinv.intern.neutral hx (.refl _ _) (by rw [heq]) edit
        binders := hinv.binders.mono hx (.refl _ _) (by rw [heq])
        reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (neus_mark edit)
        levels := by rw [heq]; exact hinv.levels
        clearable := hcl'
        localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
        cache := hc'
        valsRead := valsRead_same_vals hinv.valsRead hx hvalsSame
        envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
        envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx (.refl _ _) (by rw [heq])
        valsClass := valsClass_same_vals hinv.valsClass hvalsSame
        closureOrigin := closureOrigin_same_vals hinv.closureOrigin hinv.valsRead (.refl _ _) hvalsSame
        neuOrigin := neuOrigin_same_vals hinv.neuOrigin hinv.valsRead hinv.localHead hx (.refl _ _) hvalsSame
        localHead := localHead_mono hinv.localHead hx (.refl _ _) (by rw [heq])
        frame := frame_mono hinv.frame (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        localEval := localEval_mono hinv.localEval hx (.refl _ _) (by rw [heq])
        trialEvals := trialEvals_mono hinv.trialEvals hx (.refl _ _) (by rw [heq])
        spinesPos := fun idx nd hget hzero => hinv.spinesPos idx nd (hspPos idx nd hget hzero) hzero
        extra := hinv.extra.mono hx (.refl _ _) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
          (.inl hvalsSame) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }
  · -- Cache miss: freshly allocated `v`!
    let oNew :=
      ((headOrigin G (EngineRd en) head).join (LocalOrigin.joinList (bvs.map G.handles.val))).join
        (LocalOrigin.joinList (extra.val.map G.handles.val))
    let G' := G.withVal v oNew
    have hg : GhostExtends G G' (EngineRd en) :=
      Ghost.withVal_extends (slotVal_none_of_ge (Nat.le_of_eq hvLen.symm))
    have hGv : G'.handles.val v = oNew := by simp [G', Ghost.withVal]
    obtain ⟨bvs0, hbvs0, hforB⟩ := SpineHandles.of_reads hsp
    have hbvsEq : bvs = bvs0 := hbvs.functional hbvs0
    subst hbvsEq
    have hc' : CacheOK W G' (EngineRd en') :=
      hinv.cache.of_growth hx hg (by rw [heq])
        (whnf_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.whnfMemo]))
        (dom_memo_push_blank hinv.cache hx hg hvalsEq (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo]))
        (red_memo_push_blank hinv.cache hx hg hvalsEq rfl)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (by rw [heq]) (by rw [heq]) (by rw [heq])
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.listTables.mono hx
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk)
          (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.imported.mono hx (by rw [heq]))
        (hinv.cache.constLists.mono hx (by rw [heq]))
        (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
        (hinv.cache.substLevels.mono hx (by rw [heq]))
        (hinv.cache.substLists.mono hx (by rw [heq]))
        ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
          hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by rw [heq] at hk; exact hk)⟩
        (hinv.cache.envChain.mono_same_envs (by rw [heq]))
        (hinv.cache.substRoots_mono hx hg (by rw [heq]))
        (by rw [heq])
        (hinv.cache.keyEnv.mono_same hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
        (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
    refine ⟨G', ⟨?_, hx, hg, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
      by
        rw [heq] at hx ⊢
        exact Region.Effect.growth hx (Region.neus_route edit).1
          (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
          (fresh := .other hvalsEq (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
          (tables := by intro f hf _; rw [(Region.neus_route edit).2 f hf]; rfl)⟩,
      hread, hGv⟩
    exact
      { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        intern := hinv.intern.neutral hx hg (by rw [heq]) edit
        binders := hinv.binders.mono hx hg (by rw [heq])
        reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (neus_mark edit)
        levels := by rw [heq]; exact hinv.levels
        clearable := hcl'
        localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
        cache := hc'
        valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hread
        envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
        envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by rw [heq])
        valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun n' ls' c' sp0 h' => by
          cases h'; exact hcls n' ls' c' rfl)
        closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') hvLen (fun _ _ _ h' => by cases h') (fun _ _ _ h' => by rcases h' with h' | h' <;> cases h') (fun _ _ _ h' => by cases h')
        neuOrigin := neuOrigin_push_one hinv.neuOrigin hinv.valsRead hinv.localHead hx hg hvalsEq hvLen (fun h0 sp0 vs h' hsp0 => by
          cases h'
          have hvsEq : vs = bvs ++ extra.val := hsp0.functional (hspH bvs hbvs)
          subst hvsEq
          refine ⟨?_, fun w hw => ?_, ?_⟩
          · rw [hGv, headOrigin_mono hx hg hinv.localHead.head_isSome hhead, List.map_append,
              LocalOrigin.joinList_append, joinList_map_mono hg hforB, joinList_map_mono hg hextra,
              ← LocalOrigin.join_assoc]
          · rw [hGv]
            rcases List.mem_append.mp hw with hwb | hwe
            · rw [forall₂_valOrigin_eq hg hforB w hwb]
              exact hcompat w hw
            · rw [forall₂_valOrigin_eq hg hextra w hwe]
              exact hcompat w hw
          · rw [headOrigin_mono hx hg hinv.localHead.head_isSome hhead]
            exact headChildrenUsable_mono hg hhead hheadUsable)
        localHead := localHead_mono hinv.localHead hx hg (by rw [heq])
        frame := frame_mono hinv.frame hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
        localEval := localEval_mono hinv.localEval hx hg (by rw [heq])
        trialEvals := trialEvals_mono hinv.trialEvals hx hg (by rw [heq])
        spinesPos := fun idx nd hget hzero => hinv.spinesPos idx nd (hspPos idx nd hget hzero) hzero
        extra := hinv.extra.mono hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
          (.inr (valsStr_push_one hinv.extra.valsStr hvalsEq (fun _ h' => by cases h')))
          (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_neutral_proj {W G Δ} {en en' : nbe.Engine} {s : nbe.V} {n i : U32}
    {v : nbe.V} {recv : CVal}
    (hinv : Inv W G Δ en) (hrecv : ReadsVal (EngineRd en) s recv)
    (h : nbe.Engine.neutral_proj en s n i = ok (v, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.neutral (.proj n i.val recv) []) ∧
      G'.handles.val v = G.handles.val s := by
  unfold nbe.Engine.neutral_proj at h
  simp only [lift, bind_ok] at h
  have hspZero : Reads (EngineRd en) .spine 0#u32 [] := Reads.spine_zero hinv.cache.spines0
  have hbvsZero : SpineHandles (EngineRd en) 0#u32 [] := SpineHandles.zero hinv.cache.spines0
  have hempty : (Array.to_slice (Std.Array.empty nbe.V)).val = [] := by
    simp [Array.to_slice, Std.Array.empty]
  have hextra : List.Forall₂ (ReadsVal (EngineRd en)) (Array.to_slice (Std.Array.empty nbe.V)).val [] := by
    rw [hempty]; exact .nil
  obtain ⟨G', hpost, hread, hGv⟩ :=
    Inv.of_neutral_apply_slice hinv (.proj hrecv) hspZero hbvsZero hextra
      (fun _ _ _ h' => by cases h') trivial (fun _ hm => by rw [hempty] at hm; cases hm) (by
        rw [Physical.Region.neutral_apply_slice_route, nbe.Engine.neutral_apply_slice_inner]
        simpa only [↓reduceIte] using h)
  refine ⟨G', hpost, by simpa using hread, ?_⟩
  simpa [headOrigin, hempty, LocalOrigin.joinList, LocalOrigin.join_independent_right] using hGv

theorem Inv.of_neutral_let {W G Δ} {en en' : nbe.Engine} {x ty v : nbe.V} {xv tv : CVal}
    (hinv : Inv W G Δ en) (hx : ReadsVal (EngineRd en) x xv) (hty : ReadsVal (EngineRd en) ty tv)
    (hxA : (G.handles.val x).Allows Δ) (htyA : (G.handles.val ty).Allows Δ)
    (h : nbe.Engine.neutral_apply_head en (.Let x ty) (Array.to_slice (Std.Array.empty nbe.V)) = ok (v, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.neutral (.letVal xv tv) []) ∧
      G'.handles.val v = (G.handles.val x).join (G.handles.val ty) := by
  have hspZero : Reads (EngineRd en) .spine 0#u32 [] := Reads.spine_zero hinv.cache.spines0
  have hbvsZero : SpineHandles (EngineRd en) 0#u32 [] := SpineHandles.zero hinv.cache.spines0
  have hempty : (Array.to_slice (Std.Array.empty nbe.V)).val = [] := by
    simp [Array.to_slice, Std.Array.empty]
  have hextra : List.Forall₂ (ReadsVal (EngineRd en)) (Array.to_slice (Std.Array.empty nbe.V)).val [] := by
    rw [hempty]; exact .nil
  have hheadCh : HeadChildrenUsable G (EngineRd en) (.Let x ty) (headOrigin G (EngineRd en) (.Let x ty)) :=
    (LocalOrigin.join_allows_refines hxA htyA).2
  obtain ⟨G', hpost, hread, hGv⟩ :=
    Inv.of_neutral_apply_slice hinv (.letVal hx hty) hspZero hbvsZero hextra
      (fun _ _ _ h' => by cases h') hheadCh (fun _ hm => by rw [hempty] at hm; cases hm) (by
        rw [Physical.Region.neutral_apply_slice_route, nbe.Engine.neutral_apply_slice_inner]
        simpa only [↓reduceIte] using h)
  refine ⟨G', hpost, by simpa using hread, ?_⟩
  simpa [headOrigin, hempty, LocalOrigin.joinList, LocalOrigin.join_independent_right] using hGv

theorem Inv.of_push_closure {W G Δ} {en en' : nbe.Engine}
    {val : nbe.Val} {v : nbe.V} {a : CVal} {oNew : LocalOrigin}
    (hinv : Inv W G Δ en)
    (hpush : nbe.Engine.push en val = ok (v, en'))
    (hblankW : ({ val, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot).whnfMemo = nbe.NONE)
    (hblankD : ({ val, whnf_or_domain := nbe.NONE, red := nbe.NONE } : nbe.Slot).domainMemo = nbe.NONE)
    (hread : ReadsVal (EngineRd en') v a)
    (hnotNeu : ∀ h sp, val ≠ .Neutral h sp)
    (hnotLT : ∀ d env1 body, val ≠ .LamType d env1 body)
    (hnotStr : ∀ e, val ≠ .Str e) (notScalar : ¬ Region.Scalar val)
    (hclos : ∀ d env1 body, val = .Lam d env1 body ∨ val = .Pi d env1 body →
      UsableBy oNew (G.handles.env env1) ∧
      (HasFree W d → ∃ c, oNew = .dependent c) ∧
      (HasFree W body → ∃ c, oNew = .dependent c))
    (exactBinder : ∀ d env1 body, val = .Lam d env1 body ∨ val = .Pi d env1 body →
      ((EngineRd en).envAt env1).isSome ∧ oNew = binderOrigin W Δ.context (G.handles.env env1) d body)
    (hclosW : ∀ d env1 body, val = .Lam d env1 body ∨ val = .Pi d env1 body →
      (∃ N, Avoids W d N) ∧ ∃ N, Avoids W body N) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v a ∧ G'.handles.val v = oNew := by
  obtain ⟨hvLen, hvalsEq, hslot, heq, hx, hcl1⟩ := push_spec hpush
  let G' := G.withVal v oNew
  have hg : GhostExtends G G' (EngineRd en) :=
    Ghost.withVal_extends (slotVal_none_of_ge (Nat.le_of_eq hvLen.symm))
  have hGv : G'.handles.val v = oNew := by simp [G', Ghost.withVal]
  have exactOrigin : Region.Fresh W Δ.context G' (EngineRd en) (EngineRd en') := by
    apply Region.Fresh.push hvalsEq (fun _ _ h => False.elim (notScalar h))
    intro w pi d e b idx eq
    have same : w = v := UScalar.eq_of_val_eq (idx.trans hvLen.symm)
    subst w
    have hv : val = (if pi then .Pi d e b else .Lam d e b) := eq
    obtain ⟨live, origin⟩ := exactBinder d e b (by cases pi; exact .inl hv; exact .inr hv)
    obtain ⟨nd, read⟩ := Option.isSome_iff_exists.mp live
    refine ⟨hslot.trans (congrArg some hv), Option.isSome_iff_exists.mpr ⟨_, hx.envs _ _ read⟩, ?_⟩
    rw [hGv, hg.envs _ _ read, origin]
  have hc' : CacheOK W G' (EngineRd en') :=
    hinv.cache.of_growth hx hg (by rw [heq])
      (whnf_memo_push_blank hinv.cache hx hg hvalsEq hblankW)
      (dom_memo_push_blank hinv.cache hx hg hvalsEq hblankD)
      (red_memo_push_blank hinv.cache hx hg hvalsEq rfl)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      (by rw [heq]) (by rw [heq]) (by rw [heq])
      (fun _ _ hk => by rw [heq] at hk; exact hk)
      ⟨hinv.cache.sorts.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.sortsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.vars.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.varsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.heads.mono hx (by rw [heq]) (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.headsOrigin_mono hx hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.literals.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.literalsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      ⟨hinv.cache.natIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.natIdsOrigin_mono hg (fun _ _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.listTables.mono hx
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk)
        (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.imported.mono hx (by rw [heq]))
      (hinv.cache.constLists.mono hx (by rw [heq]))
      (hinv.cache.constSubstLists.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
      (hinv.cache.substLevels.mono hx (by rw [heq]))
      (hinv.cache.substLists.mono hx (by rw [heq]))
      ⟨hinv.cache.extended.mono hx (fun _ hk => by rw [heq] at hk; exact hk),
        hinv.cache.extendedOrigin_mono hx hg (fun _ hk => by rw [heq] at hk; exact hk)⟩
      (hinv.cache.envChain.mono_same_envs (by rw [heq]))
      (hinv.cache.substRoots_mono hx hg (by rw [heq]))
      (by rw [heq])
      (hinv.cache.keyEnv.mono_same hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]))
        (by rw [heq]) (hinv.cache.substIds.mono hx (fun _ _ hk => by rw [heq] at hk; exact hk))
  refine ⟨G', ⟨?_, hx, hg, by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq], by rw [heq],
    by
      rw [heq] at hx exactOrigin ⊢
      exact Region.Effect.growth hx
        (vals := fun _ _ _ _ p => p.vals.trans ⟨_, hvalsEq.symm⟩)
        (fresh := exactOrigin)⟩,
    hread, hGv⟩
  exact
    { world := hinv.world.of_same_static (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      intern := hinv.intern.same hx hg (by rw [heq]) (by rw [heq])
      binders := hinv.binders.mono hx hg (by rw [heq])
      reverseKeys := hinv.reverseKeys.same hx (by rw [heq]) (by rw [heq]) (by rw [heq]; rfl)
      levels := by rw [heq]; exact hinv.levels
      clearable := hcl1 hinv.clearable
      localEvalClearable := by rw [heq]; exact hinv.localEvalClearable
      cache := hc'
      valsRead := valsRead_push_one hinv.valsRead hx hvalsEq hvLen hread
      envsRead := envsRead_same_envs hinv.envsRead hx (by rw [heq])
      envOrigin := envOrigin_same_envs hinv.envOrigin hinv.envsRead hx hg (by rw [heq])
      valsClass := valsClass_push_one hinv.valsClass hvalsEq (fun n ls c sp h' => absurd h' (hnotNeu _ _))
      closureOrigin := closureOrigin_push_one hinv.closureOrigin hinv.valsRead hg hvalsEq (fun d env1 body h' => by
        rw [hGv]
        exact hclos d env1 body h') hvLen (fun d env1 body h' => absurd h' (hnotLT d env1 body))
        hclosW (fun d env1 body h' => absurd h' (hnotLT d env1 body))
      neuOrigin := neuOrigin_push_one hinv.neuOrigin hinv.valsRead hinv.localHead hx hg hvalsEq hvLen
        (fun h0 sp0 _ h' _ => absurd h' (hnotNeu _ _))
      localHead := localHead_mono hinv.localHead hx hg (by rw [heq])
      frame := frame_mono hinv.frame hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq])
      localEval := localEval_mono hinv.localEval hx hg (by rw [heq])
      trialEvals := trialEvals_mono hinv.trialEvals hx hg (by rw [heq])
      spinesPos := by rw [heq]; exact hinv.spinesPos
      extra := hinv.extra.mono hx hg (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) rfl
        (.inr (valsStr_push_one hinv.extra.valsStr hvalsEq (fun e' h' => absurd h' (hnotStr e'))))
        (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) (by rw [heq]) }

theorem Inv.of_push_lam {W G Δ} {en en' : nbe.Engine}
    {e d b : U32} {env1 : nbe.EnvId} {v : nbe.V} {σ : CEnv}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ) (hnd : W.node e = some (.Lam d b))
    (hpush : nbe.Engine.push en (.Lam d env1 b) = ok (v, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.lam d σ b) ∧
      G'.handles.val v = evalOrigin W Δ G.handles env1 e := by
  obtain ⟨_, _, hslot, _, hx, _⟩ := push_spec hpush
  refine Inv.of_push_closure hinv hpush (by simp [nbe.Slot.whnfMemo])
    (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo])
    (.lam hslot (hrep.mono hx)) (fun _ _ h' => by cases h') (fun _ _ _ h' => by cases h') (fun _ h' => by cases h') (fun h => h.elim) (fun d' env' body' h' => ?_)
    (fun d' env' body' h' => by rcases h' with h' | h' <;> cases h'; exact ⟨EnvRep.isSome hrep, evalOrigin_binder (.inl hnd)⟩)
    (fun d' env' body' h' => by rcases h' with h' | h' <;> cases h'; exact hinv.world.binder_avoids (.inl hnd))
  rcases h' with h' | h'
  · cases h'
    refine ⟨?_, fun hd => ⟨Δ.context, evalOrigin_has_free (.lamD hnd hd)⟩,
      fun hb => ⟨Δ.context, evalOrigin_has_free (.lamB hnd hb)⟩⟩
    unfold evalOrigin
    split
    · intro Δ' hΔ'
      cases ho : G.handles.env env1 with
      | independent => trivial
      | dependent c => rw [ho] at hallow; exact hΔ'.trans hallow
    · exact LocalOrigin.Refines.refl _
  · cases h'

theorem Inv.of_push_pi {W G Δ} {en en' : nbe.Engine}
    {e d b : U32} {env1 : nbe.EnvId} {v : nbe.V} {σ : CEnv}
    (hinv : Inv W G Δ en) (hrep : EnvRep (EngineRd en) env1 σ)
    (hallow : (G.handles.env env1).Allows Δ) (hnd : W.node e = some (.Pi d b))
    (hpush : nbe.Engine.push en (.Pi d env1 b) = ok (v, en')) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') v (.pi d σ b) ∧
      G'.handles.val v = evalOrigin W Δ G.handles env1 e := by
  obtain ⟨_, _, hslot, _, hx, _⟩ := push_spec hpush
  refine Inv.of_push_closure hinv hpush (by simp [nbe.Slot.whnfMemo])
    (by simp [nbe.Slot.domainMemo, nbe.Val.usesDomainMemo])
    (.pi hslot (hrep.mono hx)) (fun _ _ h' => by cases h') (fun _ _ _ h' => by cases h') (fun _ h' => by cases h') (fun h => h.elim) (fun d' env' body' h' => ?_)
    (fun d' env' body' h' => by rcases h' with h' | h' <;> cases h'; exact ⟨EnvRep.isSome hrep, evalOrigin_binder (.inr hnd)⟩)
    (fun d' env' body' h' => by rcases h' with h' | h' <;> cases h'; exact hinv.world.binder_avoids (.inr hnd))
  rcases h' with h' | h'
  · cases h'
  · cases h'
    refine ⟨?_, fun hd => ⟨Δ.context, evalOrigin_has_free (.piD hnd hd)⟩,
      fun hb => ⟨Δ.context, evalOrigin_has_free (.piB hnd hb)⟩⟩
    unfold evalOrigin
    split
    · intro Δ' hΔ'
      cases ho : G.handles.env env1 with
      | independent => trivial
      | dependent c => rw [ho] at hallow; exact hΔ'.trans hallow
    · exact LocalOrigin.Refines.refl _

end Layered.Nbe.Physical
