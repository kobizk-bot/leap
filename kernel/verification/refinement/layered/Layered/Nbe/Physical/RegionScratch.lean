import Layered.Nbe.Physical.RegionIntern

/-! # Interning evidence for the active region

The two indexes share one physical arena and one ghost assignment.
Every hit carries both its structural evidence and its origin, including
an exact origin for environments that may coalesce during evacuation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint

namespace Layered.Nbe.Physical

def BindingOrigin (G : Ghost) (R : Rd) (id : nbe.EnvId) : Prop :=
  ∃ node, R.envAt id = some node ∧ (R.envAt node.parent).isSome ∧ (R.slotVal node.value).isSome ∧
    G.handles.env id = (G.handles.env node.parent).join (G.handles.val node.value)

theorem BindingOrigin.mono {G G' R R' id} (h : BindingOrigin G R id)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : BindingOrigin G' R' id := by
  obtain ⟨node, read, hp, hv, eq⟩ := h
  obtain ⟨p, parent⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨v, value⟩ := Option.isSome_iff_exists.mp hv
  exact ⟨node, hx.envs _ _ read, by simp [hx.envs _ _ parent], by simp [hx.vals _ _ value],
    by rw [hg.envs _ _ read, hg.envs _ _ parent, hg.vals _ _ value, eq]⟩

def LiteralEntry (W : World) (R : Rd) (id : U32) (v : nbe.V) : Prop :=
  (∃ k, W.node id = some (.Nat k) ∧ ReadsVal R v (.nat k.val)) ∨
  (∃ s, W.node id = some (.Str s) ∧ ReadsVal R v (.str id))

/-- Each packed forward entry and its scratch reverse mapping name a single
declaration and level list. A stale reverse mapping is irrelevant outside its
frame's substitution range. -/
def SubstEntry (W : World) (R : Rd) (key : U64) (i : U32) : Prop :=
  ∃ (n : U32) (ls : nbe.List) (d : DeclInfo) (sb : nbe.Subst),
    key.val = n.val * 2 ^ 32 + ls.val ∧ i ≠ nbe.NONE ∧ W.decl n = some d ∧
    R.s.substs.val[i.val]? = some sb ∧ sb.params.val = d.params ∧ sb.levels = ls

theorem SubstEntry.mono {W : World} {R S : Rd} {key : U64} {i : U32}
    (entry : SubstEntry W R key i) (ext : StoreExtends R S) : SubstEntry W S key i := by
  obtain ⟨n, ls, d, sb, pack, live, decl, read, params, levels⟩ := entry
  exact ⟨n, ls, d, sb, pack, live, decl, ext.substs _ _ read, params, levels⟩

/-- A side stamp can only name a neutral in the protected prefix.
The target can be anywhere in the current value arena. -/
def ProtectedWhnf (W : World) (G : Ghost) (R : Rd) (mark : Usize) (key : U64) (w : nbe.V) : Prop :=
  ∃ (v : nbe.V), ∃ h sp a b, key.val = v.val ∧ v.val < mark.val ∧
    R.slotVal v = some (.Neutral h sp) ∧ ReadsVal R v a ∧ ReadsVal R w b ∧
    ScopedBy a.Below b ∧ UsableBy (G.handles.val v) (G.handles.val w) ∧
    Evidence W G.locals (G.handles.val v) (.whnf a b)

theorem ProtectedWhnf.mono {W G G' R R' mark key w}
    (h : ProtectedWhnf W G R mark key w) (hx : StoreExtends R R') (hg : GhostExtends G G' R) :
    ProtectedWhnf W G' R' mark key w := by
  obtain ⟨v, hd, sp, a, b, eq, lt, slot, va, wb, bound, usable, evidence⟩ := h
  refine ⟨v, hd, sp, a, b, eq, lt, hx.vals _ _ slot, va.mono hx, wb.mono hx, bound, ?_⟩
  rw [hg.valOrigin va, hg.valOrigin wb]
  exact ⟨usable, evidence.mono_locals hg.locals⟩

/-- The persistent map and the packed scratch table use the same evidence for an
unfolded definition. The source name and level-list handle survive rollback. -/
def UnfoldedEntry (W : World) (R : Rd) (G : Ghost) (n : U32) (l : nbe.List) (v : nbe.V) : Prop :=
  ∃ us d val hints a σ₀, R.LvlsReads l us ∧ W.decl n = some d ∧
    d.kind = .Definition val hints ∧ d.Safe ∧ d.params.length = us.length ∧
    ReadsVal R v a ∧ Closed a ∧ G.handles.val v = .independent ∧
    σ₀.IsRoot d.params us ∧ Evidence W G.locals .independent (.eval σ₀ val a)

def PropEntry (W : World) (R : Rd) (G : Ghost) (v : nbe.V) (b : Bool) : Prop :=
    ∃ a, ReadsVal R v a ∧ Evidence W G.locals (G.handles.val v) (.isProp a b)

theorem PropEntry.mono {W R G R' G' v b} (h : PropEntry W R G v b)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : PropEntry W R' G' v b := by
  obtain ⟨a, ha, hev⟩ := h
  exact ⟨a, ha.mono hx, by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩

def EvalEntry (W : World) (R : Rd) (G : Ghost) (k : U64) (v : nbe.V) : Prop :=
    ∃ (env : nbe.EnvId) (e : U32) (σ : CEnv) (a : CVal),
      k.val = env.val * 2 ^ 32 + e.val ∧ EnvRep R env σ ∧ ReadsVal R v a ∧
      ScopedBy σ.Below a ∧ UsableBy (G.handles.env env) (G.handles.val v) ∧
      Evidence W G.locals (G.handles.env env) (.eval σ e a)

theorem EvalEntry.mono {W R G R' G' k v} (h : EvalEntry W R G k v)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : EvalEntry W R' G' k v := by
  obtain ⟨env, e, σ, a, hkVal, henv, ha, hsc, hu, hev⟩ := h
  exact ⟨env, e, σ, a, hkVal, henv.mono hx, ha.mono hx, hsc,
    by rw [hg.envOrigin henv, hg.valOrigin ha]; exact hu,
    by rw [hg.envOrigin henv]; exact Evidence.mono_locals hg.locals hev⟩

def TypeEntry (W : World) (R : Rd) (G : Ghost) (v t : nbe.V) : Prop :=
    ∃ a τ, ReadsVal R v a ∧ ReadsVal R t τ ∧ ScopedBy a.Below τ ∧
      UsableBy (G.handles.val v) (G.handles.val t) ∧
      Evidence W G.locals (G.handles.val v) (.vtype .io a τ)

theorem TypeEntry.mono {W R G R' G' v t} (h : TypeEntry W R G v t)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : TypeEntry W R' G' v t := by
  obtain ⟨a, τ, ha, hτ, hsc, hu, hev⟩ := h
  exact ⟨a, τ, ha.mono hx, hτ.mono hx, hsc,
    by rw [hg.valOrigin ha, hg.valOrigin hτ]; exact hu,
    by rw [hg.valOrigin ha]; exact Evidence.mono_locals hg.locals hev⟩

def CheckedEntry (W : World) (R : Rd) (G : Ghost) (k : U64) (t : nbe.V) : Prop :=
    ∃ (sc : U32) (v : nbe.V) (a τ : CVal),
      k.val = v.val * 2 ^ 32 + sc.val ∧ ReadsVal R v a ∧ ReadsVal R t τ ∧
      ScopedBy a.Below τ ∧ UsableBy (G.handles.val v) (G.handles.val t) ∧
      ScopedEvidence W G (G.handles.val v) sc.val (.vtype .full a τ)

theorem CheckedEntry.mono {W R G R' G' k t} (h : CheckedEntry W R G k t)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : CheckedEntry W R' G' k t := by
  obtain ⟨sc, v, a, τ, hkVal, ha, hτ, hsc, hu, hev⟩ := h
  exact ⟨sc, v, a, τ, hkVal, ha.mono hx, hτ.mono hx, hsc,
    by rw [hg.valOrigin ha, hg.valOrigin hτ]; exact hu,
    by rw [hg.valOrigin ha]; exact hev.mono hg.locals hg.scopes⟩

def InferEntry (W : World) (R : Rd) (G : Ghost) (k : U64) (entry : nbe.V × U32) : Prop :=
    ∃ (env : nbe.EnvId) (e : U32) (σ : CEnv) (τ : CVal),
      k.val = env.val * 2 ^ 32 + e.val ∧ EnvRep R env σ ∧ ReadsVal R entry.1 τ ∧
      ScopedBy σ.Below τ ∧ UsableBy (G.handles.env env) (G.handles.val entry.1) ∧
      InferEvidence W G (G.handles.env env) entry.2.val σ e τ

theorem InferEntry.mono {W R G R' G' k entry} (h : InferEntry W R G k entry)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : InferEntry W R' G' k entry := by
  obtain ⟨env, e, σ, τ, hkVal, henv, hτ, hsc, hu, hev⟩ := h
  exact ⟨env, e, σ, τ, hkVal, henv.mono hx, hτ.mono hx, hsc,
    by rw [hg.envOrigin henv, hg.valOrigin hτ]; exact hu,
    by rw [hg.envOrigin henv]; exact hev.mono hg.locals hg.scopes⟩

def EqualEntry (W : World) (R : Rd) (G : Ghost) (k : U64) : Prop :=
      ∃ (x y : nbe.V) (a b : CVal), k.val = x.val * 2 ^ 32 + y.val ∧ ReadsVal R x a ∧ ReadsVal R y b ∧
        ConversionEvidence W G.locals ((G.handles.val x).join (G.handles.val y)) a b

theorem EqualEntry.mono {W R G R' G' k} (h : EqualEntry W R G k)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : EqualEntry W R' G' k := by
  obtain ⟨x, y, a, b, hkVal, ha, hb, hev⟩ := h
  exact ⟨x, y, a, b, hkVal, ha.mono hx, hb.mono hx,
    by rw [hg.valOrigin ha, hg.valOrigin hb]; exact ConversionEvidence.mono_locals hg.locals hev⟩

theorem UnfoldedEntry.mono {W R G R' G' n l v} (h : UnfoldedEntry W R G n l v)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : UnfoldedEntry W R' G' n l v := by
  obtain ⟨us, d, val, hints, a, σ₀, hl, hd, hk, hsafe, hlen, ha, hcl, ho, hroot, hev⟩ := h
  exact ⟨us, d, val, hints, a, σ₀, hx.lvls hl, hd, hk, hsafe, hlen, ha.mono hx, hcl,
    (hg.valOrigin ha).trans ho, hroot, Evidence.mono_locals hg.locals hev⟩

/-- Whether source term `e` mentions any `Node.Free` binder. -/
inductive HasFree (W : World) : U32 → Prop where
  | free {e i} : W.node e = some (.Free i) → HasFree W e
  | appL {e f a} : W.node e = some (.App f a) → HasFree W f → HasFree W e
  | appR {e f a} : W.node e = some (.App f a) → HasFree W a → HasFree W e
  | lamD {e d b} : W.node e = some (.Lam d b) → HasFree W d → HasFree W e
  | lamB {e d b} : W.node e = some (.Lam d b) → HasFree W b → HasFree W e
  | piD {e d b} : W.node e = some (.Pi d b) → HasFree W d → HasFree W e
  | piB {e d b} : W.node e = some (.Pi d b) → HasFree W b → HasFree W e
  | letT {e t v b} : W.node e = some (.Let t v b) → HasFree W t → HasFree W e
  | letV {e t v b} : W.node e = some (.Let t v b) → HasFree W v → HasFree W e
  | letB {e t v b} : W.node e = some (.Let t v b) → HasFree W b → HasFree W e
  | proj {e n i s} : W.node e = some (.Proj n i s) → HasFree W s → HasFree W e

/-- A closure key stores the two children of the binder. Its origin depends on those
children and the captured environment, independently of the binder's expression ID. -/
noncomputable def binderOrigin (W : World) (ctx : Nat) (env : LocalOrigin) (d b : U32) :
    LocalOrigin := by
  classical exact if HasFree W d ∨ HasFree W b then .dependent ctx else env

abbrev BinderKey := Bool × U32 × nbe.EnvId × U32
abbrev BinderTable := std.collections.hash.map.HashMap BinderKey nbe.V rustc_hash.FxBuildHasher alloc.alloc.Global

def BinderEntry (W : World) (G : Ghost) (ctx : Nat) (R : Rd) (key : BinderKey) (v : nbe.V) : Prop :=
  let (pi, d, e, b) := key
  R.slotVal v = some (if pi then .Pi d e b else .Lam d e b) ∧
  (R.envAt e).isSome ∧ G.handles.val v = binderOrigin W ctx (G.handles.env e) d b

theorem BinderEntry.mono {W G G' ctx R R' key v} (h : BinderEntry W G ctx R key v)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) : BinderEntry W G' ctx R' key v := by
  rcases key with ⟨pi, d, e, b⟩
  obtain ⟨slot, valid, origin⟩ := h
  obtain ⟨node, read⟩ := Option.isSome_iff_exists.mp valid
  refine ⟨hx.vals _ _ slot, Option.isSome_iff_exists.mpr ⟨_, hx.envs _ _ read⟩, ?_⟩
  rw [hg.vals _ _ slot, hg.envs _ _ read, origin]

def Binders (W : World) (G : Ghost) (ctx : Nat) (R : Rd) (table : BinderTable) : Prop :=
  ∀ k v, (k, v) ∈ table.contents.entries → BinderEntry W G ctx R k v

theorem Binders.mono {W G G' ctx R R' table table'} (h : Binders W G ctx R table)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) (same : table' = table) :
    Binders W G' ctx R' table' := by
  subst table'
  exact fun k v hit => (h k v hit).mono hx hg

structure InternOK (W : World) (G : Ghost) (ctx : Nat) (R : Rd) (mark : Usize) (t : nbe.region.ScratchTables) : Prop where
  closures : Binders W G ctx R t.closures
  props : ∀ (v : nbe.V) (b : Bool), (v, b) ∈ t.props.contents.entries →
    PropEntry W R G v b
  eval : ∀ (k : U64) (v : nbe.V), TableHas t.eval k v →
    EvalEntry W R G k v
  types : ∀ (v w : nbe.V), (v, w) ∈ t.types.contents.entries →
    TypeEntry W R G v w
  checked : ∀ (k : U64) (w : nbe.V), TableHas t.checked k w →
    CheckedEntry W R G k w
  infer : ∀ (k : U64) (entry : nbe.V × U32), TableHas t.infer k entry →
    InferEntry W R G k entry
  equal : ∀ (idx : Nat) (tbl : table.Table Unit), t.equal.val[idx]? = some tbl →
    ∀ (k : U64) (u : Unit), TableHas tbl k u →
    EqualEntry W R G k
  unfolded : ∀ k v, TableHas t.unfolded k v → ∃ n l, table.pack n l = ok k ∧ UnfoldedEntry W R G n l v
  sparseEnvs : ∀ s vs c, ((s, vs), c) ∈ t.sparse_envs.contents.entries → SparseEntry G R s vs c
  ready : Region.ScratchReady t
  frameIds : ∀ f, EnvIndexHas t.frame_ids f → FrameEntry G R f
  substIds : ∀ k i, TableHas t.subst_ids k i → SubstEntry W R k i
  whnf : ∀ k v, TableHas t.whnf k v → ProtectedWhnf W G R mark k v
  redo : ∀ p ∈ t.expensive_whnf.val, (R.slotVal p.2).isSome
  extended : ∀ id, EnvIndexHas t.extended id →
    ∃ node, R.envAt id = some node ∧
      ∀ R' : Rd, StoreExtends R R' →
        ∀ σ a, EnvRep R' node.parent σ → ReadsVal R' node.value a → EnvRep R' id (σ.push a)
  extOrigin : ∀ id, EnvIndexHas t.extended id → BindingOrigin G R id
  sorts : ∀ k v, TableHas t.sorts k v →
    (∃ l : U32, k.val = l.val ∧ R.slotVal v = some (.Sort l)) ∧ G.handles.val v = .independent
  nats : ∀ b v, (b, v) ∈ t.nat_ids.contents.entries →
    (∃ i, R.slotVal v = some (.Nat i) ∧ R.NatAt i b.val) ∧ G.handles.val v = .independent
  heads : ∀ k v, TableHas t.heads k v →
    (R.slotVal v).isSome ∧ G.handles.val v = .independent ∧
    ∀ n ls, table.pack n ls = ok k →
      ∃ c, R.slotVal v = some (.Neutral (.Const n ls c) 0#u32) ∧
        (∀ vw, vw.env = R.environment → vw.decl_meta.val = [] → nbe.View.class vw n = ok c) ∧
        env.Environment.contains_decl R.environment n = ok true
  vars : ∀ k v, TableHas t.vars k v →
    ∃ (l : U32) (ty : nbe.V), k.val = l.val * 2 ^ 32 + ty.val ∧
      R.slotVal v = some (.Neutral (.Var l ty) 0#u32) ∧ (R.slotVal ty).isSome ∧
      UsableBy (G.handles.val ty) (G.handles.val v)
  literals : ∀ k v, (k, v) ∈ t.literals.contents.entries →
    LiteralEntry W R k v ∧ G.handles.val v = .independent

theorem InternOK.mono {W G G' ctx R R' mark t} (ok : InternOK W G ctx R mark t)
    (hx : StoreExtends R R') (hg : GhostExtends G G' R) (env : R'.environment = R.environment) :
    InternOK W G' ctx R' mark t where
  closures := ok.closures.mono hx hg rfl
  props v b mem := (ok.props v b mem).mono hx hg
  eval k v mem := (ok.eval k v mem).mono hx hg
  types v t mem := (ok.types v t mem).mono hx hg
  checked k t mem := (ok.checked k t mem).mono hx hg
  infer k entry mem := (ok.infer k entry mem).mono hx hg
  equal idx tbl atIndex k u mem := (ok.equal idx tbl atIndex k u mem).mono hx hg
  unfolded k v mem := by
    obtain ⟨n, l, packed, hit⟩ := ok.unfolded k v mem
    exact ⟨n, l, packed, hit.mono hx hg⟩
  sparseEnvs s vs c mem := (ok.sparseEnvs s vs c mem).mono hx hg
  ready := ok.ready
  frameIds f mem := (ok.frameIds f mem).mono hx hg
  substIds k i mem := (ok.substIds k i mem).mono hx
  whnf k v mem := (ok.whnf k v mem).mono hx hg
  redo p mem := by
    obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp (ok.redo p mem)
    exact Option.isSome_iff_exists.mpr ⟨_, hx.vals _ _ read⟩
  extended id mem := by
    obtain ⟨n, read, extend⟩ := ok.extended id mem
    exact ⟨n, hx.envs _ _ read, fun S h => extend S (hx.trans h)⟩
  extOrigin id mem := (ok.extOrigin id mem).mono hx hg
  sorts k v mem := by
    obtain ⟨⟨l, key, read⟩, origin⟩ := ok.sorts k v mem
    exact ⟨⟨l, key, hx.vals _ _ read⟩, (hg.vals _ _ read).trans origin⟩
  nats b v mem := by
    obtain ⟨⟨i, read, bn, nat, val⟩, origin⟩ := ok.nats b v mem
    exact ⟨⟨i, hx.vals _ _ read, bn, hx.nats _ _ nat, val⟩, (hg.vals _ _ read).trans origin⟩
  heads k v mem := by
    obtain ⟨live, origin, entry⟩ := ok.heads k v mem
    obtain ⟨u, read⟩ := Option.isSome_iff_exists.mp live
    refine ⟨by simp [hx.vals _ _ read], (hg.vals _ _ read).trans origin, ?_⟩
    intro n ls key
    obtain ⟨c, slot, kind, declared⟩ := entry n ls key
    exact ⟨c, hx.vals _ _ slot, fun vw h => kind vw (h.trans env), by rw [env]; exact declared⟩
  vars k v mem := by
    obtain ⟨l, ty, key, slot, present, valid⟩ := ok.vars k v mem
    obtain ⟨_, read⟩ := Option.isSome_iff_exists.mp present
    exact ⟨l, ty, key, hx.vals _ _ slot, by simp [hx.vals _ _ read],
      by rw [hg.vals _ _ slot, hg.vals _ _ read]; exact valid⟩
  literals k v mem := by
    obtain ⟨entry, origin⟩ := ok.literals k v mem
    rcases entry with ⟨n, key, read⟩ | ⟨s, key, read⟩
    · exact ⟨.inl ⟨n, key, read.mono hx⟩, (hg.valOrigin read).trans origin⟩
    · exact ⟨.inr ⟨s, key, read.mono hx⟩, (hg.valOrigin read).trans origin⟩

def InternState (W : World) (G : Ghost) (ctx : Nat) (e : nbe.Engine) : Prop :=
  ∀ f, e.region = some f → InternOK W G ctx (EngineRd e) f.vals_mark f.scratch

namespace InternState

variable {W : World} {G G' : Ghost} {ctx : Nat} {e e' : nbe.Engine}

theorem update {change} (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (edit : ScratchEdit e.region e'.region change)
    (step : ∀ t u, change t u → ∀ mark,
      InternOK W G' ctx (EngineRd e') mark t → InternOK W G' ctx (EngineRd e') mark u) :
    InternState W G' ctx e' := by
  intro f active
  cases mode : e.region with
  | none => rw [mode] at edit; cases (show e'.region = none from edit).symm.trans active
  | some g =>
    rw [mode] at edit
    obtain ⟨t, after, applied⟩ := edit
    rw [after] at active
    cases active
    exact step g.scratch t applied g.vals_mark ((before g mode).mono hx hg env)

theorem same (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (frame : e'.region = e.region) : InternState W G' ctx e' :=
  fun f active => (before f (frame.symm.trans active)).mono hx hg env

theorem sorts (h : InternState W G ctx e) : ScratchOK e SortTableOK :=
  fun f hf k v mem => ((h f hf).sorts k v mem).1

theorem nats (h : InternState W G ctx e) : ScratchOK e NatIdsOK :=
  fun f hf b v mem => ((h f hf).nats b v mem).1

theorem heads (h : InternState W G ctx e) : ScratchOK e HeadsTableOK :=
  fun f hf k v n l key mem => ((h f hf).heads k v mem).2.2 n l key

theorem vars (h : InternState W G ctx e) : ScratchOK e VarsTableOK := by
  intro f hf k v l ty key mem
  obtain ⟨l', ty', eq, slot, _⟩ := (h f hf).vars k v mem
  obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val key).symm.trans eq)
  exact slot

theorem extended (h : InternState W G ctx e) (base : ExtendedOK (EngineRd e)) : ExtOK e := by
  intro id mem
  rcases mem with mem | ⟨f, active, mem⟩
  · exact base id mem
  · exact (h f active).extended id mem

theorem origin (h : InternState W G ctx e) (base : CacheOK W G (EngineRd e))
    (id : nbe.EnvId) (mem : ExtHas e id) : BindingOrigin G (EngineRd e) id := by
  rcases mem with mem | ⟨f, active, mem⟩
  · exact base.extendedOrigin id mem
  · exact (h f active).extOrigin id mem

theorem neutral (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (edit : NeusUpdate e e') : InternState W G' ctx e' := by
  obtain ⟨index, valid, _, frame⟩ := edit
  change e'.region = e.region.map (fun f =>
    { f with scratch := { f.scratch with neus := index } }) at frame
  intro f active
  rw [frame] at active
  obtain ⟨g, present, rfl⟩ := Option.map_eq_some_iff.mp active
  exact { (before g present).mono hx hg env with ready := { (before g present).ready with neus := valid } }

theorem binding (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (edit : ExtUpdate e e') (valid : ExtOK e')
    (origins : ∀ x, ExtHas e' x → BindingOrigin G' (EngineRd e') x) : InternState W G' ctx e' := by
  obtain ⟨index, ready, _, frame⟩ := edit
  change e'.region = e.region.map (fun f =>
    { f with scratch := { f.scratch with extended := index } }) at frame
  intro f active
  obtain ⟨g, present, rfl⟩ := Option.map_eq_some_iff.mp (frame.symm.trans active)
  exact { (before g present).mono hx hg env with
    ready := { (before g present).ready with extended := ready }
    extended := fun x mem => valid x (.inr ⟨_, active, mem⟩)
    extOrigin := fun x mem => origins x (.inr ⟨_, active, mem⟩) }

theorem addSort {v : nbe.V} {l : U32} (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (slot : (EngineRd e').slotVal v = some (.Sort l))
    (origin : G'.handles.val v = .independent)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.sorts = e.s.sorts ∧ u = { t with sorts := u.sorts } ∧
      (TableClearable t.sorts → TableClearable u.sorts) ∧
      ∀ k w, TableHas u.sorts k w → (k.val = l.val ∧ w = v) ∨ TableHas t.sorts k w)) :
    InternState W G' ctx e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, preserve, mem⟩ mark old
  rw [eq]
  refine { old with ready := { old.ready with sorts := preserve old.ready.sorts }, sorts := ?_ }
  intro k w hit
  rcases mem k w hit with ⟨key, rfl⟩ | keep
  · exact ⟨⟨l, key, slot⟩, origin⟩
  · exact old.sorts k w keep

theorem addNat {v : nbe.V} {i : U32} {n : num_bigint.biguint.BigUint}
    (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (slot : (EngineRd e').slotVal v = some (.Nat i))
    (value : (EngineRd e').NatAt i n.val) (origin : G'.handles.val v = .independent)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.nat_ids = e.s.nat_ids ∧ u = { t with nat_ids := u.nat_ids } ∧
      ∀ b w, (b, w) ∈ u.nat_ids.contents.entries →
        (b = alloc.sync.Arc.new n ∧ w = v) ∨ (b, w) ∈ t.nat_ids.contents.entries)) :
    InternState W G' ctx e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, mem⟩ mark old
  rw [eq]
  refine { old with ready := { old.ready with }, nats := ?_ }
  intro b w hit
  rcases mem b w hit with ⟨rfl, rfl⟩ | keep
  · exact ⟨⟨i, slot, value⟩, origin⟩
  · exact old.nats b w keep

theorem addHead {v : nbe.V} {n : U32} {ls : nbe.List} {c}
    (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (slot : (EngineRd e').slotVal v = some (.Neutral (.Const n ls c) 0#u32))
    (cls : ∀ vw, vw.env = e.env → vw.decl_meta.val = [] → nbe.View.class vw n = ok c)
    (origin : G'.handles.val v = .independent)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.heads = e.s.heads ∧ u = { t with heads := u.heads } ∧
      (TableClearable t.heads → TableClearable u.heads) ∧
      ∀ k w, TableHas u.heads k w →
        (table.pack n ls = ok k ∧ w = v ∧ Kernel.env.Environment.contains_decl e.env n = ok true) ∨
        TableHas t.heads k w)) :
    InternState W G' ctx e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, preserve, mem⟩ mark old
  rw [eq]
  refine { old with ready := { old.ready with heads := preserve old.ready.heads }, heads := ?_ }
  intro k w hit
  rcases mem k w hit with ⟨key, rfl, declared⟩ | keep
  · refine ⟨by simp [slot], origin, ?_⟩
    intro m ls' packed
    obtain ⟨rfl, rfl⟩ := pack_inj ((pack_val packed).symm.trans (pack_val key))
    exact ⟨c, slot, fun vw h => cls vw (h.trans env), by change Kernel.env.Environment.contains_decl e'.env m = ok true; rw [env]; exact declared⟩
  · exact old.heads k w keep

theorem addLiteral {id : U32} {v : nbe.V} (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (entry : LiteralEntry W (EngineRd e') id v)
    (origin : G'.handles.val v = .independent)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.literals = e.s.literals ∧ u = { t with literals := u.literals } ∧
      ∀ k w, (k, w) ∈ u.literals.contents.entries →
        (k = id ∧ w = v) ∨ (k, w) ∈ t.literals.contents.entries)) :
    InternState W G' ctx e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, mem⟩ mark old
  rw [eq]
  refine { old with ready := { old.ready with }, literals := ?_ }
  intro k w hit
  rcases mem k w hit with ⟨rfl, rfl⟩ | keep
  · exact ⟨entry, origin⟩
  · exact old.literals k w keep


theorem substId {key : U64} {i : U32}
    (h : InternState W G ctx e) (base : SubstIdsOK W (EngineRd e))
    (call : nbe.region.Engine.lookup_subst_id e key = ok (some i)) :
    SubstEntry W (EngineRd e) key i := by
  unfold nbe.region.Engine.lookup_subst_id at call
  obtain ⟨hit, get, call⟩ := bind_eq_ok call
  cases hit with
  | some x =>
    cases Result.ok_injective call
    exact base _ _ (table_get_has' get)
  | none =>
    cases active : e.region with
    | none => rw [active] at call; cases Result.ok_injective call
    | some f =>
      rw [active] at call
      obtain ⟨other, read, call⟩ := bind_eq_ok call
      cases other with
      | none => cases Result.ok_injective call
      | some x =>
        cases Result.ok_injective call
        exact (h f active).substIds _ _ (table_get_has' read)

theorem addSubst {key : U64} {i : U32} (before : InternState W G ctx e)
    (hx : StoreExtends (EngineRd e) (EngineRd e')) (hg : GhostExtends G G' (EngineRd e))
    (env : e'.env = e.env) (entry : SubstEntry W (EngineRd e') key i)
    (edit : ScratchEdit e.region e'.region (fun t u =>
      e'.s.subst_ids = e.s.subst_ids ∧ u = { t with subst_ids := u.subst_ids } ∧
      (TableClearable t.subst_ids → TableClearable u.subst_ids) ∧
      ∀ k w, TableHas u.subst_ids k w → (k = key ∧ w = i) ∨ TableHas t.subst_ids k w)) :
    InternState W G' ctx e' := by
  apply before.update hx hg env edit
  rintro t u ⟨_, eq, preserve, mem⟩ mark old
  rw [eq]
  refine { old with ready := { old.ready with subst_ids := preserve old.ready.subst_ids }, substIds := ?_ }
  intro k w hit
  rcases mem k w hit with ⟨rfl, rfl⟩ | keep
  · exact entry
  · exact old.substIds k w keep

end InternState

theorem insert_subst_effect {e out : nbe.Engine} {key : U64} {i : U32}
    (ready : TableClearable e.s.subst_ids) (live : key ≠ core.num.U64.MAX)
    (call : nbe.region.Engine.insert_subst_id e key i = ok out) :
    out = { e with s := { e.s with subst_ids := out.s.subst_ids },
                   region := out.region, region_subst_keys := out.region_subst_keys } ∧
    TableClearable out.s.subst_ids ∧
    (∀ k w, TableHas out.s.subst_ids k w → (k = key ∧ w = i) ∨ TableHas e.s.subst_ids k w) ∧
    ScratchEdit e.region out.region (fun t u =>
      out.s.subst_ids = e.s.subst_ids ∧ u = { t with subst_ids := u.subst_ids } ∧
      (TableClearable t.subst_ids → TableClearable u.subst_ids) ∧
      ∀ k w, TableHas u.subst_ids k w → (k = key ∧ w = i) ∨ TableHas t.subst_ids k w) ∧
    (∀ f, e.region = some f →
      ∃ old, std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher e.region_subst_keys i key =
          ok (old, out.region_subst_keys)) := by
  cases active : e.region <;>
    simp only [nbe.region.Engine.insert_subst_id, core.option.Option.as_mut, active, bind_ok] at call
  · obtain ⟨_, inserted, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, ready.insert live inserted, fun _ _ h => table_insert_has inserted h, rfl, fun _ h => nomatch h⟩
  · obtain ⟨⟨old, _⟩, put, call⟩ := bind_eq_ok call
    obtain ⟨_, inserted, call⟩ := bind_eq_ok call
    cases Result.ok_injective call
    exact ⟨rfl, ready, fun _ _ h => .inr h,
      ⟨_, rfl, rfl, rfl, fun r => r.insert live inserted, fun _ _ h => table_insert_has inserted h⟩, fun _ _ => ⟨old, put⟩⟩


def SameSubstMark (a b : Option nbe.region.RegionFrame) : Prop :=
  b.map nbe.region.RegionFrame.substs_mark = a.map nbe.region.RegionFrame.substs_mark

theorem ScratchEdit.mark {a b change} (edit : ScratchEdit a b change) : SameSubstMark a b := by
  cases a with
  | none => rw [show b = none from edit]; rfl
  | some f =>
    obtain ⟨_, rfl, _⟩ := edit
    rfl

theorem neus_mark {e e'} (edit : NeusUpdate e e') : SameSubstMark e.region e'.region := by
  obtain ⟨i, _, _, frame⟩ := edit
  change e'.region = e.region.map (fun f => { f with scratch := { f.scratch with neus := i } }) at frame
  rw [frame]
  cases e.region <;> rfl

theorem ext_mark {e e'} (edit : ExtUpdate e e') : SameSubstMark e.region e'.region := by
  obtain ⟨i, _, _, frame⟩ := edit
  change e'.region = e.region.map (fun f => { f with scratch := { f.scratch with extended := i } }) at frame
  rw [frame]
  cases e.region <;> rfl

/-- Only references in the active substitution suffix can be evacuated.
A reverse mapping outside this range is never used as evidence. -/
def ReverseKeys (W : World) (e : nbe.Engine) : Prop :=
  ∀ m, e.region.map nbe.region.RegionFrame.substs_mark = some m →
    ∀ i key, ¬ UScalar.cast .Usize i < m → i.val < e.s.substs.val.length →
      (i, key) ∈ e.region_subst_keys.contents.entries → SubstEntry W (EngineRd e) key i

theorem ReverseKeys.same {W e} {e' : nbe.Engine} (h : ReverseKeys W e) (ext : StoreExtends (EngineRd e) (EngineRd e'))
    (slots : e'.s.substs = e.s.substs) (keys : e'.region_subst_keys = e.region_subst_keys)
    (mark : SameSubstMark e.region e'.region) : ReverseKeys W e' := by
  intro m active i key ge live mem
  rw [keys] at mem
  rw [slots] at live
  exact (h m (mark.symm.trans active) i key ge live mem).mono ext

theorem ReverseKeys.insert {W e} {e' : nbe.Engine} {i : U32} {key : U64} (h : ReverseKeys W e)
    (ext : StoreExtends (EngineRd e) (EngineRd e'))
    (mark : SameSubstMark e.region e'.region)
    (next : i.val = e.s.substs.val.length)
    (size : e'.s.substs.val.length = i.val + 1)
    (entry : SubstEntry W (EngineRd e') key i)
    (put : ∀ f, e.region = some f →
      ∃ old, std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher e.region_subst_keys i key =
          ok (old, e'.region_subst_keys)) : ReverseKeys W e' := by
  intro m active j k ge live mem
  have before := mark.symm.trans active
  obtain ⟨f, present, _⟩ := Option.map_eq_some_iff.mp before
  obtain ⟨_, ins⟩ := put f present
  rcases hashmap_insert_distinct Leap.Refinement.Models.eqSpec_u32 ins j k mem with ⟨rfl, rfl⟩ | ⟨ne, old⟩
  · exact entry
  · have ne' : j.val ≠ i.val := fun eq => ne (UScalar.eq_of_val_eq eq)
    exact (h m before j k ge (by omega) old).mono ext

end Layered.Nbe.Physical
