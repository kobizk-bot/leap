import Model.ProofParts
import Model.Native.Ops
import LeapRefinement.Terms.Store
import Layered.Terms.MetaCell
import Layered.Terms.Store
import Layered.Nbe.Physical.InitEngine
import Layered.Nbe.Sound.DerivesSound
import Layered.Check.RowNodesCongr
import Layered.Check.RenameCtx
import Layered.Check.InductiveBridge
import Layered.Check.RecursorCanon
import Layered.Check.VerifierBuilders
import Layered.Check.VerifierBinders
import Layered.Check.VerifierTelescope
import Layered.Check.VerifierSchemaP
import Layered.Check.VerifierOpPrimP
import Layered.Check.SchemaClosed
import Layered.Check.StrengthenCore
import Layered.Stateful.WorkerTypedP

/-!
# Native Arithmetic Verifier Bridge — Core State, Builders, and `holds → ClosedCheck`

Packed-store (`termCell` / `TermCellsExtend`) foundation connecting `Kernel.native.Verifier`
(`kernel/src/native.rs`) to `Model.Native.ClosedCheck` (`theory/Model/Native/`):

1. `natFreeWorld` / `maskedNatFree`: nat-free physical world over packed `termCell t.scope` and
   `arenaCell t.u.levels`, with closed declaration mask `S_drop`.
2. `VState` / `VExt`: physical verifier invariant (wrapping `Layered.Check.VerifierState`) preserved
   across every builder and `Verifier.holds`, keeping `env`, `context`, `known`, `u`, `one`, `nat`,
   `zero`, `succ`, `boolean` fixed while growing `t.scope` monotonically (`TermCellsExtend`) and
   bumping `next`.
3. `DenotesHead` / `PeanoMatch` / `BoolsMatch` / `VWorld`: ties `Verifier`'s `U32` handles to
   `Model.Native.Peano` and `Model.Native.Bools` in any agreeing `LogicalWorld` `L`
   (`L.ps = List.nil`, `L.unsafe_ = false`) on `maskedNatFree`.
4. `VRead` & `VTeles`: reading open verifier terms under fresh placeholder IDs `ps : List U32`
   into `Expr L.ζ 0 ps.length` and `Ctx L.ζ 0 0 ps.length`, carrying constant footprint/retention and
   string-slot cleanliness, monotone under `TermCellsExtend` and weakening (`ps ++ [p]`).
5. Primitive builder lemmas (source `v_*` + Twin `v_*P`) and the Twin master schema theorem
   `holds_closedCheckP` (plus `holds_const_app_zero_arityP`, `typed_closedCheckP`, and
   `congruence_closedCheckP`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Model.Native

namespace Layered.Stateful.Native

open scoped Model.ProofParts

/-! ### 1. Nat-free physical world, masked world, and verifier state -/

/-- Convert an extracted `env.Decl` into the evaluator's `DeclInfo`. -/
def declInfoOf (d : env.Decl) : DeclInfo :=
  ⟨d.params.val, d.ty, d.kind, d.unsafe_, d.«partial»⟩

/-- Nat-free physical world read from packed `(t, ev, kn)` (`authorized := fun _ => False`). -/
noncomputable def natFreeWorld (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) :
    Layered.Nbe.World := by
  classical exact
  { node := fun e => termCell t.scope e.val
    srcLevel := fun l => arenaCell t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell t.u.levels) l u then some h.choose else none
    decl := fun n =>
      if h : ∃ d : env.Decl, env.Environment.get ev n = Result.ok (.Ok d)
      then some (declInfoOf h.choose) else none
    known := kn
    natOp := fun n =>
      if h : ∃ op s, arenaCell ev.names n.val = some s ∧ native.Op.of s = Result.ok (some op)
      then some h.choose else none
    authorized := fun _ => False }

/-- Masked nat-free physical world for a verifier `v` under dropped-constant mask `S_drop`. -/
noncomputable abbrev maskedNatFree (v : native.Verifier) (S_drop : U32 → Bool) :
    Layered.Nbe.World :=
  Layered.Check.maskWorld (natFreeWorld v.en.t v.en.env v.en.known) S_drop

/-- Update `L.nodes` to a newer packed term store while keeping `E`, `B`, `srcLevels`, `ps`, and flags fixed. -/
noncomputable def withTerms (L : LogicalWorld) (t : term.Terms) : LogicalWorld :=
  { L with nodes := termCell t.scope }

/-- Update both `L.nodes` and `L.srcLevels` to a newer term store (e.g. after `Terms.succ` appends
level `1`) while keeping `E`, `B`, `ps`, and flags fixed (`(withTermsLevels L t).E = L.E`,
`(withTermsLevels L t).B = L.B`, so `Peano L.E`, `Bools L.E`, `DenotesHead`, and `ClosedCheck L.E`
are definitionally unchanged). -/
noncomputable def withTermsLevels (L : LogicalWorld) (t : term.Terms) : LogicalWorld :=
  { L with nodes := termCell t.scope, srcLevels := arenaCell t.u.levels }

/-- Agreement between `env.Environment.impl.decls` (`storage.Map.get`, read by `Closure.of`,
`fix_functional`, `bitwise_function`, and `native.verify`) and `env.Environment.get` (used in
`natFreeWorld.decl`). -/
def DeclsMapAgree (ev : env.Environment) : Prop :=
  ∀ n d,
    (do let m ← env.Environment.impl.decls ev
        storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
          core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket Std.U32)
          PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m n) = Result.ok (some d) ↔
    env.Environment.get ev n = Result.ok (.Ok d)

/-- Reflexive-transitive closure of constants mentioned in `Definition` bodies reachable from
`root` (the exact worklist walked by `native.Closure.of`). -/
inductive DefWalk (W : Layered.Nbe.World) (root : U32) : U32 → Prop where
  | root : DefWalk W root root
  | step {m k : U32} {d : DeclInfo} {val : U32} {hints} :
      DefWalk W root m → W.decl m = some d → d.kind = .Definition val hints →
      CTermNames W.node val k → DefWalk W root k

/-- Every declaration term handle (`d.ty`, `Definition.value`, `Recursor.rule.rhs`) in `ev`
is already allocated below `termLen t.scope`, so extending `t.scope` adds no new `CRowEdge`. -/
def DeclsTermsIn (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) : Prop :=
  ∀ n d, (natFreeWorld t ev kn).decl n = some d →
    d.ty.val < termLen t.scope ∧
    (∀ val hints, d.kind = .Definition val hints → val.val < termLen t.scope) ∧
    (∀ np ni nm nmin rules k ind r, d.kind = .Recursor np ni nm nmin rules k ind →
      r ∈ rules.val → r.rhs.val < termLen t.scope)

private theorem viewNameCell_iff {en : nbe.Engine}
    (n : U32) (s : Str) :
    nbe.View.name (Layered.Check.engineView en) n = Result.ok s ↔
      arenaCell en.env.names n.val = some s := by
  unfold nbe.View.name env.Environment.impl.names
  simp only [Layered.Check.engineView, bind_ok, lift, alloc.sync.Arc.deref]
  constructor
  · intro h
    obtain ⟨nm, read, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    simpa only [Layered.Terms.cast_usize_val] using arenaCell_of_index read
  · intro h
    have read := Layered.Terms.arena_index_of_cell (i := UScalar.cast .Usize n)
      (by rwa [Layered.Terms.cast_usize_val])
    change (do
      let a ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index ArenaRecord.record
        en.env.names (UScalar.cast .Usize n)
      Result.ok a) = Result.ok s
    rw [read, bind_ok]

/-- `natFreeWorld` agrees definitionally with `natFree (engineWorld en)` under `EnvRows`. -/
theorem natFreeWorld_eq_natFree_engineWorld {en : nbe.Engine} {rows : U32 → Option env.Decl}
    (table : Layered.Check.EnvRows en.env rows) :
    natFreeWorld en.t en.env en.known = Layered.Check.natFree (Layered.Check.engineWorld en) := by
  have decl (n : U32) (d : env.Decl) : env.Environment.get en.env n = Result.ok (.Ok d) ↔
      nbe.View.decl (Layered.Check.engineView en) n = Result.ok (some d) :=
    (Layered.Check.env_get_rows table n d).trans (Layered.Check.view_decl_rows table n d).symm
  unfold natFreeWorld Layered.Check.natFree Layered.Check.engineWorld
  congr 1
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · have eq := Result.ok_injective (((decl n _).mp left.choose_spec).symm.trans right.choose_spec)
      exact congrArg (fun d => some (declInfoOf d)) (Option.some.inj eq)
    · exact (right ⟨_, (decl n _).mp left.choose_spec⟩).elim
    · exact (left ⟨_, (decl n _).mpr right.choose_spec⟩).elim
    · rfl
  · funext n
    dsimp only
    split <;> rename_i left <;> split <;> rename_i right
    · obtain ⟨sl, readl, opl⟩ := left.choose_spec
      obtain ⟨sr, readr, opr⟩ := right.choose_spec
      have eq := Result.ok_injective (((viewNameCell_iff n _).mpr readl).symm.trans readr)
      cases eq
      exact congrArg some (Option.some.inj (Result.ok_injective (opl.symm.trans opr)))
    · obtain ⟨s, read, spell⟩ := left.choose_spec
      exact (right ⟨_, s, (viewNameCell_iff n _).mpr read, spell⟩).elim
    · obtain ⟨s, read, spell⟩ := right.choose_spec
      exact (left ⟨_, s, (viewNameCell_iff n _).mp read, spell⟩).elim
    · rfl

/-- Physical invariant of a `native.Verifier` engine in a closed nat-free checking frame:
wraps `Layered.Check.VerifierState` together with `DeclsTermsIn`, closed `Δ`, and levels `0`/`1`. -/
structure VState (G : Ghost) (Δ : Layered.Nbe.Ctx) (v : native.Verifier) : Prop where
  vs : ∃ rows, Layered.Check.VerifierState rows G Δ v.en
  declsIn : DeclsTermsIn v.en.t v.en.env v.en.known
  closed : Δ.params = List.nil ∧ Δ.unsafe_ = false ∧ Δ.partial_ = false ∧
    Δ.depth = 0 ∧ Δ.context = 0
  levelZero : arenaCell v.en.t.u.levels 0 = some .Zero
  levelOne : arenaCell v.en.t.u.levels v.one.val = some (.Succ 0#u32)

theorem VState.storeOK {G Δ v} (hst : VState G Δ v) :
    Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope :=
  hst.vs.choose_spec.store

theorem VState.levelsWF {G Δ v} (hst : VState G Δ v) :
    LevelArenaWF v.en.t.u.levels :=
  hst.vs.choose_spec.levels

theorem VState.instOK {G Δ v} (hst : VState G Δ v) :
    Layered.Check.InstOK v.en.t :=
  hst.vs.choose_spec.inst

theorem VState.privBase {G Δ v} (hst : VState G Δ v) :
    Layered.Check.TermsPrivExt v.en.t v.en.t :=
  Layered.Check.TermsPrivExt.of_base hst.storeOK hst.levelsWF hst.instOK

theorem VState.empty_table {G Δ v} (hst : VState G Δ v) :
    ∀ lid, G.locals Δ.context lid = none :=
  hst.vs.choose_spec.empty_table

theorem VState.inv {G Δ v} (hst : VState G Δ v) :
    Inv (natFreeWorld v.en.t v.en.env v.en.known) G Δ v.en := by
  obtain ⟨rows, state⟩ := hst.vs
  rw [natFreeWorld_eq_natFree_engineWorld state.envOK.table]
  exact state.inv

/-- Monotonicity relation between two `native.Verifier` states within one `Verifier.op` run:
only `v.en.t.scope` grows and `v.next` advances (never wrapping). -/
structure VExt (v w : native.Verifier) : Prop where
  cells : TermCellsExtend v.en.t.scope w.en.t.scope
  uEq : w.en.t.u = v.en.t.u
  envEq : w.en.env = v.en.env
  ctxEq : w.en.context = v.en.context
  knownEq : w.en.known = v.en.known
  oneEq : w.one = v.one
  natEq : w.nat = v.nat
  zeroEq : w.zero = v.zero
  succEq : w.succ = v.succ
  boolEq : w.boolean = v.boolean
  nextLe : v.next.val ≤ w.next.val

theorem VExt.refl (v : native.Verifier) : VExt v v :=
  ⟨fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem VExt.trans {u v w : native.Verifier} (h₁ : VExt u v) (h₂ : VExt v w) : VExt u w :=
  ⟨fun i nd hi => h₂.cells i nd (h₁.cells i nd hi),
   h₂.uEq.trans h₁.uEq, h₂.envEq.trans h₁.envEq, h₂.ctxEq.trans h₁.ctxEq,
   h₂.knownEq.trans h₁.knownEq, h₂.oneEq.trans h₁.oneEq, h₂.natEq.trans h₁.natEq,
   h₂.zeroEq.trans h₁.zeroEq, h₂.succEq.trans h₁.succEq, h₂.boolEq.trans h₁.boolEq,
   Nat.le_trans h₁.nextLe h₂.nextLe⟩

/-- Lift `VState` across a `TermsPrivExt` on the term store (for any builder step). -/
theorem VState.of_privExt {G Δ} {v w : native.Verifier} (hst : VState G Δ v)
    (hw : w = { v with en := { v.en with t := w.en.t }, next := w.next })
    (ext : Layered.Check.TermsPrivExt v.en.t w.en.t) (hu : w.en.t.u = v.en.t.u) :
    VState G Δ w := by
  obtain ⟨rows, state⟩ := hst.vs
  have hen : w.en = { v.en with t := w.en.t } := congrArg native.Verifier.en hw
  have nodes : Layered.Check.NodeOverlayOK v.en :=
    ⟨(fun _ _ h => by rw [state.noNodes.1] at h; cases h),
     (fun _ _ h => by rw [state.noNodes.2] at h; cases h)⟩
  obtain ⟨inv1, -⟩ := Layered.Check.verifier_term_step state.inv state.store state.levels
    state.envOK state.known nodes state.declMeta ext.1 ext.2.1 ext.nodesExt ext.levelsExt
    state.inst ext.2.2.1
  have st1 : Layered.Check.VerifierState rows G Δ w.en := by
    rw [hen]
    exact ⟨inv1, ext.1, ext.2.1, ext.2.2.1,
      state.envOK.grow ext.nodesExt state.levels.mem ext.2.1.mem ext.levelsExt,
      state.known, state.declMeta, state.noNodes, state.noLocals⟩
  have hlen : ∀ {e : U32}, e.val < termLen v.en.t.scope → e.val < termLen w.en.t.scope :=
    fun h => Layered.Check.nodes_mono state.store ext h
  have hdi : DeclsTermsIn w.en.t w.en.env w.en.known := by
    intro n d hd
    have hdeq : (natFreeWorld w.en.t w.en.env w.en.known).decl =
        (natFreeWorld v.en.t v.en.env v.en.known).decl := by
      unfold natFreeWorld; rw [hen]
    rw [hdeq] at hd
    obtain ⟨h1, h2, h3⟩ := hst.declsIn n d hd
    exact ⟨hlen h1, fun val hints hk => hlen (h2 val hints hk),
      fun np ni nm nmin rules k ind r hk hr => hlen (h3 np ni nm nmin rules k ind r hk hr)⟩
  refine ⟨⟨rows, st1⟩, hdi, hst.closed, ?_, ?_⟩
  · rw [hu]; exact hst.levelZero
  · rw [hu, show w.one = v.one by rw [hw]]; exact hst.levelOne

private theorem cTermNames_mono {node node' : U32 → Option expr_ast.Node}
    (hn : ∀ i x, node i = some x → node' i = some x) {e c : U32} (h : CTermNames node e c) :
    CTermNames node' e c := by
  induction h with
  | const hc => exact .const (hn _ _ hc)
  | projOwner hc => exact .projOwner (hn _ _ hc)
  | projRecv hc _ ih => exact .projRecv (hn _ _ hc) ih
  | appL hc _ ih => exact .appL (hn _ _ hc) ih
  | appR hc _ ih => exact .appR (hn _ _ hc) ih
  | lamDom hc _ ih => exact .lamDom (hn _ _ hc) ih
  | lamBody hc _ ih => exact .lamBody (hn _ _ hc) ih
  | piDom hc _ ih => exact .piDom (hn _ _ hc) ih
  | piBody hc _ ih => exact .piBody (hn _ _ hc) ih
  | letTy hc _ ih => exact .letTy (hn _ _ hc) ih
  | letVal hc _ ih => exact .letVal (hn _ _ hc) ih
  | letBody hc _ ih => exact .letBody (hn _ _ hc) ih

private theorem natFreeWorld_decl_vext {v w : native.Verifier} (hext : VExt v w) :
    (natFreeWorld w.en.t w.en.env w.en.known).decl = (natFreeWorld v.en.t v.en.env v.en.known).decl := by
  unfold natFreeWorld
  rw [hext.envEq]

private theorem maskedNatFree_decl_vext {v w : native.Verifier} {S_drop : U32 → Bool} (hext : VExt v w) :
    (maskedNatFree w S_drop).decl = (maskedNatFree v S_drop).decl := by
  unfold maskedNatFree Layered.Check.maskWorld
  dsimp only
  rw [natFreeWorld_decl_vext hext]

private theorem natFreeWorld_node_vext {v w : native.Verifier} (hext : VExt v w) :
    ∀ i x, (natFreeWorld v.en.t v.en.env v.en.known).node i = some x →
      (natFreeWorld w.en.t w.en.env w.en.known).node i = some x :=
  fun i x h => hext.cells i.val x h

private theorem cRowEdge_masked_vext {v w : native.Verifier} {S_drop : U32 → Bool} (hext : VExt v w)
    {n m : U32} (h : CRowEdge (maskedNatFree v S_drop) n m) :
    CRowEdge (maskedNatFree w S_drop) n m := by
  have hd := maskedNatFree_decl_vext (S_drop := S_drop) hext
  have hn : ∀ i x, (maskedNatFree v S_drop).node i = some x → (maskedNatFree w S_drop).node i = some x :=
    natFreeWorld_node_vext hext
  cases h with
  | ty hd' ht => exact .ty (hd ▸ hd') (cTermNames_mono hn ht)
  | defVal hd' hs hk ht => exact .defVal (hd ▸ hd') hs hk (cTermNames_mono hn ht)
  | recRuleCtor hd' hk hr => exact .recRuleCtor (hd ▸ hd') hk hr
  | recRuleRhs hd' hk hr ht => exact .recRuleRhs (hd ▸ hd') hk hr (cTermNames_mono hn ht)
  | ctorInduct hd' hk => exact .ctorInduct (hd ▸ hd') hk
  | recInduct hd' hk => exact .recInduct (hd ▸ hd') hk
  | indCtor hd' hk hc => exact .indCtor (hd ▸ hd') hk hc
  | indAll hd' hk hm => exact .indAll (hd ▸ hd') hk hm

/-- `CFootprint` on `maskedNatFree` is monotone under `VExt`. -/
theorem cfootprint_of_vext {v w : native.Verifier} {S_drop : U32 → Bool} {g : GenContextC}
    {K : U32 → Prop} {n : U32}
    (h : CFootprint (maskedNatFree v S_drop) g K n) (hext : VExt v w) :
    CFootprint (maskedNatFree w S_drop) g K n := by
  induction h with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ he ih => exact .step ih (cRowEdge_masked_vext hext he)

/-! ### Reading a row's declaration terms in a grown store -/

section Grown

/-- Some `ExprDenotes` over `nodes` reads the handle `e`. -/
private def ReadAt {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (ps : List U32) (hnd : ps.Nodup) (e : U32) : Prop :=
  ∃ (n m : Nat) (Ξ : Leap.EndStatement.LocalContext ζ ps.length n m) (φ : U32 → Option (Var n)) (t : Expr ζ ps.length n),
    ExprDenotes E K B nodes levels ps hnd Ξ φ e t

variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
  {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
  {ps : List U32} {hnd : ps.Nodup}

private theorem readAt_children {p : U32} {x : expr_ast.Node} (h : ReadAt E K B nodes levels ps hnd p)
    (hc : nodes p.val = some x) :
    match x with
    | .App f a => ReadAt E K B nodes levels ps hnd f ∧ ReadAt E K B nodes levels ps hnd a
    | .Lam d b => ReadAt E K B nodes levels ps hnd d ∧ ReadAt E K B nodes levels ps hnd b
    | .Pi d b => ReadAt E K B nodes levels ps hnd d ∧ ReadAt E K B nodes levels ps hnd b
    | .Let a v b => ReadAt E K B nodes levels ps hnd a ∧ ReadAt E K B nodes levels ps hnd v ∧
        ReadAt E K B nodes levels ps hnd b
    | .Proj _ _ s => ReadAt E K B nodes levels ps hnd s
    | _ => True := by
  obtain ⟨n, m, Ξ, φ, t, hd⟩ := h
  cases hd with
  | bound _ hcell => rw [hcell] at hc; cases hc; trivial
  | free hcell _ => rw [hcell] at hc; cases hc; trivial
  | sort hcell _ => rw [hcell] at hc; cases hc; trivial
  | const hcell _ _ _ _ => rw [hcell] at hc; cases hc; trivial
  | app hcell hf ha => rw [hcell] at hc; cases hc; exact ⟨⟨_, _, _, _, _, hf⟩, ⟨_, _, _, _, _, ha⟩⟩
  | lam hcell ht hb => rw [hcell] at hc; cases hc; exact ⟨⟨_, _, _, _, _, ht⟩, ⟨_, _, _, _, _, hb⟩⟩
  | pi hcell ht hb => rw [hcell] at hc; cases hc; exact ⟨⟨_, _, _, _, _, ht⟩, ⟨_, _, _, _, _, hb⟩⟩
  | letE hcell ht hv hb =>
    rw [hcell] at hc; cases hc
    exact ⟨⟨_, _, _, _, _, ht⟩, ⟨_, _, _, _, _, hv⟩, ⟨_, _, _, _, _, hb⟩⟩
  | natLit hcell _ => rw [hcell] at hc; cases hc; trivial
  | strLit hcell _ => rw [hcell] at hc; cases hc; trivial
  | proj hcell _ _ _ _ _ _ hs _ _ _ => rw [hcell] at hc; cases hc; exact ⟨_, _, _, _, _, hs⟩

private theorem readAt_cell {p : U32} (h : ReadAt E K B nodes levels ps hnd p) : ∃ x, nodes p.val = some x := by
  obtain ⟨n, m, Ξ, φ, t, hd⟩ := h
  cases hd <;> exact ⟨_, ‹_›⟩

private theorem nodesV_some {p : U32} {X : Leap.SessionTheory.NodeView U32}
    (h : Layered.Session.nodesV nodes (Layered.Session.index p) = some X) :
    ∃ Y, nodes p.val = some Y ∧ Layered.Session.nodeV Y = X :=
  Option.map_eq_some_iff.mp h

/-- Every slot the cell walks from a read handle reach is read. -/
private theorem readAt_below {t : U32} (ht : ReadAt E K B nodes levels ps hnd t) :
    ∀ {h : U32}, Layered.Check.SlotBelow Layered.Session.index (Layered.Session.nodesV nodes) t h →
      ReadAt E K B nodes levels ps hnd h := by
  intro h hb
  induction hb with
  | refl => exact ht
  | appF _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.app.inj hv
    exact (readAt_children ih hY).1
  | appA _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.app.inj hv
    exact (readAt_children ih hY).2
  | lamD _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.lam.inj hv
    exact (readAt_children ih hY).1
  | lamB _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.lam.inj hv
    exact (readAt_children ih hY).2
  | piD _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.pi.inj hv
    exact (readAt_children ih hY).1
  | piB _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.pi.inj hv
    exact (readAt_children ih hY).2
  | letT _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := Leap.SessionTheory.NodeView.letE.inj hv
    exact (readAt_children ih hY).1
  | letV _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := Leap.SessionTheory.NodeView.letE.inj hv
    exact (readAt_children ih hY).2.1
  | letB _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := Leap.SessionTheory.NodeView.letE.inj hv
    exact (readAt_children ih hY).2.2
  | projS _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, -, rfl⟩ := Leap.SessionTheory.NodeView.proj.inj hv
    exact readAt_children ih hY

end Grown

/-- A row a store reads keeps its reading in a grown store. -/
private theorem rowReadsAsC_vext {v w : native.Verifier} (hext : VExt v w) {L : LogicalWorld}
    {d : DeclInfo} {occ : Occurrence} (h : RowReadsAsC (withTerms L v.en.t) d occ) :
    RowReadsAsC (withTerms L w.en.t) d occ := by
  have hn : ∀ i x, termCell v.en.t.scope i = some x → termCell w.en.t.scope i = some x := hext.cells
  obtain ⟨rc, hnd, ty₀, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hA : ∀ hh, Layered.Check.SlotBelow Layered.Session.index
      (Layered.Session.nodesV (termCell v.en.t.scope)) d.ty hh →
      Layered.Session.nodesV (termCell w.en.t.scope) (Layered.Session.index hh) =
        Layered.Session.nodesV (termCell v.en.t.scope) (Layered.Session.index hh) := by
    intro hh hb
    obtain ⟨x, hx⟩ := readAt_cell (readAt_below ⟨_, _, _, _, _, h2⟩ hb)
    have hx' : termCell v.en.t.scope hh.val = some x := hx
    simp only [Layered.Session.nodesV, Layered.Session.index, hx', hn _ _ hx']
  refine ⟨rc, hnd, ty₀, u, h1, ExprDenotes.mono_nodes hn h2, ExprProjTeleOK.mono_nodes hn h3, h4, h5, ?_, h7,
    ?_, ?_, h10⟩
  · intro val hints hk hs
    obtain ⟨v₀, a, b, c, e⟩ := h6 val hints hk hs
    exact ⟨v₀, ExprDenotes.mono_nodes hn a, ExprProjTeleOK.mono_nodes hn b, c, e⟩
  · intro ind np nf hk
    obtain ⟨ι, η, sSort, c, occInd, e1, e2, e3, e4, e5, f⟩ := h8 ind np nf hk
    refine ⟨ι, η, sSort, c, occInd, e1, e2, e3, e4, e5, fun hz hc hi dec hdec => ?_⟩
    obtain ⟨hEq, hw⟩ := f hz hc hi dec hdec
    exact ⟨hEq, Layered.Check.writtenCtorTele_below hA hw⟩
  · intro np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, e1, e2, e3, e4, e5, e6, e7, e8, e9, f⟩ :=
      h9 np ni nm nmin rules k ind hk
    refine ⟨ι, η, sSort, dec, occInd, hpsLen, e1, e2, e3, e4, e5, e6, e7, e8, e9, ?_⟩
    intro _ _ r hr
    obtain ⟨c, occC, rhs₀, a1, a2, a3, a4, a5, a6, a7⟩ := f r hr
    exact ⟨c, occC, rhs₀, a1, a2, a3, ExprDenotes.mono_nodes hn a4, ExprProjTeleOK.mono_nodes hn a5, a6, a7⟩

/-- Extension of a `nbe.Known` record along a positive receipt transport (`HeadsKept` plus
`nat_succ` equality from the positive verifier run). -/
structure KnownExtends (k₁ k₂ : nbe.Known) : Prop where
  nat : ∀ n, k₁.nat = some n → k₂.nat = some n
  nat_zero : ∀ n, k₁.nat_zero = some n → k₂.nat_zero = some n
  nat_succ : k₂.nat_succ = k₁.nat_succ
  string : ∀ n, k₁.string = some n → k₂.string = some n
  string_of_list : ∀ n, k₁.string_of_list = some n → k₂.string_of_list = some n
  char_ : ∀ n, k₁.char_ = some n → k₂.char_ = some n
  char_of_nat : ∀ n, k₁.char_of_nat = some n → k₂.char_of_nat = some n
  list : ∀ n, k₁.list = some n → k₂.list = some n
  list_nil : ∀ n, k₁.list_nil = some n → k₂.list_nil = some n
  list_cons : ∀ n, k₁.list_cons = some n → k₂.list_cons = some n
  bool_true : ∀ n, k₁.bool_true = some n → k₂.bool_true = some n
  bool_false : ∀ n, k₁.bool_false = some n → k₂.bool_false = some n
  eager_reduce : ∀ n, k₁.eager_reduce = some n → k₂.eager_reduce = some n
  and_ : ∀ n, k₁.and = some n → k₂.and = some n

theorem KnownExtends.refl (k : nbe.Known) : KnownExtends k k :=
  ⟨fun _ h => h, fun _ h => h, rfl, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
   fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- Masked native-free verifier world at an extended `nbe.Known` record `knW`. -/
noncomputable def maskedNatFreeAt (v : native.Verifier) (S_drop : U32 → Bool)
    (knW : nbe.Known) : Layered.Nbe.World :=
  Layered.Check.maskWorld (natFreeWorld v.en.t v.en.env knW) S_drop

theorem cfootprint_of_known_eq {W : Layered.Nbe.World} {knW : nbe.Known}
    {g : GenContextC} {K : U32 → Prop} {n : U32} :
    CFootprint { W with known := knW } g K n ↔ CFootprint W g K n := by
  constructor
  · intro h
    induction h with
    | ofKey hk => exact .ofKey hk
    | ofSpelling hs => exact .ofSpelling hs
    | step _ he ih =>
      exact .step ih (by cases he with
        | ty h1 h2 => exact .ty h1 h2
        | defVal h1 h2 h3 h4 => exact .defVal h1 h2 h3 h4
        | recRuleCtor h1 h2 h3 => exact .recRuleCtor h1 h2 h3
        | recRuleRhs h1 h2 h3 h4 => exact .recRuleRhs h1 h2 h3 h4
        | ctorInduct h1 h2 => exact .ctorInduct h1 h2
        | recInduct h1 h2 => exact .recInduct h1 h2
        | indCtor h1 h2 h3 => exact .indCtor h1 h2 h3
        | indAll h1 h2 h3 => exact .indAll h1 h2 h3)
  · intro h
    induction h with
    | ofKey hk => exact .ofKey hk
    | ofSpelling hs => exact .ofSpelling hs
    | step _ he ih =>
      exact .step ih (by cases he with
        | ty h1 h2 => exact .ty h1 h2
        | defVal h1 h2 h3 h4 => exact .defVal h1 h2 h3 h4
        | recRuleCtor h1 h2 h3 => exact .recRuleCtor h1 h2 h3
        | recRuleRhs h1 h2 h3 h4 => exact .recRuleRhs h1 h2 h3 h4
        | ctorInduct h1 h2 => exact .ctorInduct h1 h2
        | recInduct h1 h2 => exact .recInduct h1 h2
        | indCtor h1 h2 h3 => exact .indCtor h1 h2 h3
        | indAll h1 h2 h3 => exact .indAll h1 h2 h3)

private theorem stringKnownClean_of_knownExtends {W : Layered.Nbe.World} {knW : nbe.Known}
    {S_drop : U32 → Bool} (hExt : KnownExtends W.known knW)
    (h : Layered.Check.StringKnownClean { W with known := knW } S_drop) :
    Layered.Check.StringKnownClean W S_drop :=
  ⟨fun n hn => h.1 n (hExt.string n hn),
   fun n hn => h.2.1 n (hExt.string_of_list n hn),
   fun n hn => h.2.2.1 n (hExt.char_ n hn),
   fun n hn => h.2.2.2.1 n (hExt.char_of_nat n hn),
   fun n hn => h.2.2.2.2.1 n (hExt.list n hn),
   fun n hn => h.2.2.2.2.2.1 n (hExt.list_nil n hn),
   fun n hn => h.2.2.2.2.2.2 n (hExt.list_cons n hn)⟩

private theorem cleanTerm_of_knownExtends {W : Layered.Nbe.World} {knW : nbe.Known}
    {S_drop : U32 → Bool} {F_ok : Nat → Prop} {e : U32} (hExt : KnownExtends W.known knW)
    (h : Layered.Check.CleanTerm { W with known := knW } S_drop F_ok e) :
    Layered.Check.CleanTerm W S_drop F_ok e :=
  ⟨h.1, h.2.1, fun hs => stringKnownClean_of_knownExtends hExt (h.2.2 hs)⟩

private theorem stringTypeSchema_mono_known {W : Layered.Nbe.World} {knW : nbe.Known}
    (hExt : KnownExtends W.known knW) {e : U32} (h : W.StringTypeSchema e) :
    ({ W with known := knW } : Layered.Nbe.World).StringTypeSchema e := by
  obtain ⟨hstr, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, rest⟩ := h
  exact ⟨hstr, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    hExt.string _ h1, h2, h3, hExt.string_of_list _ h4, h5, h6, hExt.char_ _ h7, h8, h9,
    hExt.char_of_nat _ h10, h11, h12, hExt.list _ h13, h14, h15, hExt.list_nil _ h16, h17, h18,
    hExt.list_cons _ h19, h20, h21, hExt.nat _ h22, h23, h24, hExt.nat_zero _ h25, h26, h27,
    hExt.nat_succ.trans h28, h29, h30, rest⟩

private theorem natCtor_mono_known {W : Layered.Nbe.World} {knW : nbe.Known}
    (hExt : KnownExtends W.known knW) {k : Nat} {c : CVal} (h : NatCtor W k c) :
    NatCtor { W with known := knW } k c := by
  cases k with
  | zero =>
    obtain ⟨z, ⟨hz, hd⟩, hnm⟩ := h
    exact ⟨z, ⟨hExt.nat_zero _ hz, hd⟩, hnm⟩
  | succ k =>
    obtain ⟨s, ⟨hs, hd⟩, cls, hfit, heq⟩ := h
    exact ⟨s, ⟨hExt.nat_succ.trans hs, hd⟩, cls, hfit, heq⟩

private theorem natZeroV_mono_known {W : Layered.Nbe.World} {knW : nbe.Known}
    (hExt : KnownExtends W.known knW) {v : CVal} (h : NatZeroV W v) :
    NatZeroV { W with known := knW } v := by
  cases v with
  | nat k => cases k <;> exact h
  | neutral hd args =>
    cases hd with
    | const z us cls =>
      cases cls <;> cases args <;> try exact h
      exact hExt.nat_zero _ h
    | _ => exact h
  | _ => exact h

private theorem natPredV_mono_known {W : Layered.Nbe.World} {knW : nbe.Known}
    (hExt : KnownExtends W.known knW) {v r : CVal} (h : NatPredV W v r) :
    NatPredV { W with known := knW } v r := by
  cases v with
  | nat k => cases k <;> exact h
  | neutral hd args =>
    cases hd with
    | const s us cls =>
      cases cls <;> cases args <;> try exact h
      rename_i a tl
      cases tl with
      | nil => exact ⟨hExt.nat_succ.trans h.1, h.2⟩
      | cons _ _ => exact h
    | _ => exact h
  | _ => exact h

private theorem nativeResult_mono_known {W : Layered.Nbe.World} {knW : nbe.Known}
    (hExt : KnownExtends W.known knW) {op : native.Op} {x y : Nat} {r : CVal}
    (h : NativeResult W op x y r) : NativeResult { W with known := knW } op x y r := by
  cases op <;> simp only [NativeResult] at h ⊢ <;> try exact h
  · by_cases hxy : (x == y) = true
    · simp only [hxy, ↓reduceIte] at h ⊢
      obtain ⟨b, ⟨hb, hd⟩, hnm⟩ := h; exact ⟨b, ⟨hExt.bool_true _ hb, hd⟩, hnm⟩
    · simp only [hxy] at h ⊢
      obtain ⟨b, ⟨hb, hd⟩, hnm⟩ := h; exact ⟨b, ⟨hExt.bool_false _ hb, hd⟩, hnm⟩
  · by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte] at h ⊢
      obtain ⟨b, ⟨hb, hd⟩, hnm⟩ := h; exact ⟨b, ⟨hExt.bool_true _ hb, hd⟩, hnm⟩
    · simp only [hxy] at h ⊢
      obtain ⟨b, ⟨hb, hd⟩, hnm⟩ := h; exact ⟨b, ⟨hExt.bool_false _ hb, hd⟩, hnm⟩

private theorem levelUsesOnly_mono_known {W : Layered.Nbe.World} {knW : nbe.Known}
    {l : U32} {ps : List U32} (h : W.LevelUsesOnly l ps) :
    ({ W with known := knW } : Layered.Nbe.World).LevelUsesOnly l ps := by
  induction h with
  | zero h1 => exact .zero h1
  | param h1 h2 => exact .param h1 h2
  | succ h1 _ ih => exact .succ h1 ih
  | max h1 _ _ ih1 ih2 => exact .max h1 ih1 ih2
  | imax h1 _ _ ih1 ih2 => exact .imax h1 ih1 ih2

private theorem avoids_iff_known {W : Layered.Nbe.World} {knW : nbe.Known} {e : U32} {i : Nat} :
    Avoids { W with known := knW } e i ↔ Avoids W e i := by
  constructor <;> intro h <;> induction h with
  | bound h1 h2 => exact .bound h1 h2
  | free h1 => exact .free h1
  | sort h1 => exact .sort h1
  | const h1 => exact .const h1
  | nat h1 => exact .nat h1
  | str h1 => exact .str h1
  | app h1 _ _ ih1 ih2 => exact .app h1 ih1 ih2
  | lam h1 _ _ ih1 ih2 => exact .lam h1 ih1 ih2
  | pi h1 _ _ ih1 ih2 => exact .pi h1 ih1 ih2
  | letE h1 _ _ _ ih1 ih2 ih3 => exact .letE h1 ih1 ih2 ih3
  | proj h1 _ ih => exact .proj h1 ih

private theorem piAvoids_mono_known {W : Layered.Nbe.World} {knW : nbe.Known} {v : CVal}
    (h : PiAvoids W v) : PiAvoids { W with known := knW } v := by
  cases v <;> simp only [PiAvoids] at h ⊢ <;> exact avoids_iff_known.mpr h

private theorem lamsTo_mono_known {W : Layered.Nbe.World} {knW : nbe.Known} {e b : U32} {k : Nat}
    (h : LamsTo W e k b) : LamsTo { W with known := knW } e k b := by
  induction h with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ h1 ih

private theorem pisTo_mono_known {W : Layered.Nbe.World} {knW : nbe.Known} {e b : U32} {k : Nat}
    (h : PisTo W e k b) : PisTo { W with known := knW } e k b := by
  induction h with
  | zero => exact .zero
  | succ h1 _ ih => exact .succ h1 ih

private theorem absentArg_mono_known {W : Layered.Nbe.World} {knW : nbe.Known} {n : U32} {i : Nat}
    (h : AbsentArg W n i) : AbsentArg { W with known := knW } n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨d, value, hints, k, body, t, dom, rest, h1, h2, h3, lamsTo_mono_known h4, h5,
    avoids_iff_known.mpr h6, pisTo_mono_known h7, h8, avoids_iff_known.mpr h9⟩

private theorem agree_mono_known {W : Layered.Nbe.World} {knW : nbe.Known} {e : U32} {σ σ' : CEnv}
    (h : Agree W e σ σ') : Agree { W with known := knW } e σ σ' :=
  ⟨h.1, fun i hi => h.2 i (fun ha => hi (avoids_iff_known.mpr ha))⟩

private theorem sameClosure_mono_known {W : Layered.Nbe.World} {knW : nbe.Known} {a b : CVal}
    (h : SameClosure W a b) : SameClosure { W with known := knW } a b := by
  cases a <;> cases b <;> simp only [SameClosure] at h ⊢
  all_goals
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, fun i hi => h3 i (fun ha => hi (avoids_iff_known.mpr ha)),
      fun i hi => h4 i (fun ha => hi (avoids_iff_known.mpr ha)), h5⟩

private theorem sameHead_mono_known {W : Layered.Nbe.World} {knW : nbe.Known} {a b : CHead}
    (h : SameHead W a b) : SameHead { W with known := knW } a b := by
  cases a <;> cases b <;> exact h

/-- `Derives` is monotone when `W.known` extends positively while preserving `W.known.nat_succ`. -/
theorem derives_mono_known {W : Layered.Nbe.World} {knW : nbe.Known}
    (hExt : KnownExtends W.known knW) {Δ : Layered.Nbe.Ctx} {f : Form}
    (h : Derives W Δ f) : Derives { W with known := knW } Δ f := by
  induction h with
  | bound h1 h2 => exact .bound h1 h2
  | free h1 h2 h3 => exact .free h1 h2 h3
  | sort h1 h2 h3 => exact .sort h1 h2 h3
  | const h1 h2 h3 h4 => exact .const h1 h2 h3 h4
  | nat h1 => exact .nat h1
  | str h1 => exact .str h1
  | lam h1 h2 h3 => exact .lam h1 (agree_mono_known h2) h3
  | pi h1 h2 h3 => exact .pi h1 (agree_mono_known h2) h3
  | app h1 _ _ _ ih1 ih2 ih3 => exact .app h1 ih1 ih2 ih3
  | letE h1 _ _ ih1 ih2 => exact .letE h1 ih1 ih2
  | proj h1 _ _ ih1 ih2 => exact .proj h1 ih1 ih2
  | beta _ ih => exact .beta ih
  | stuckApp h1 => exact .stuckApp h1
  | neutralApp h1 => exact .neutralApp h1
  | applySpineNil => exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 => exact .applySpineCons ih1 ih2
  | ctorProjNever h1 h2 h3 h4 h5 => exact .ctorProjNever h1 h2 h3 h4 h5
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 => exact .ctorProjChecked h1 h2 h3 h4 ih1 ih2
  | neutralProj h1 => exact .neutralProj h1
  | strProj _ _ _ ih1 ih2 ih3 => exact .strProj ih1 ih2 ih3
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    exact .strNil ⟨hExt.char_ _ h1.1, h1.2⟩ ⟨hExt.list_nil _ h2.1, h2.2⟩
      (hExt.list_cons _ h3) (hExt.char_of_nat _ h4) ⟨hExt.string_of_list _ h5.1, h5.2⟩
      h6 h7 ih1 ih2
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .strCons ih1 ⟨hExt.char_ _ h2.1, h2.2⟩ ⟨hExt.list_cons _ h3.1, h3.2⟩
      ⟨hExt.char_of_nat _ h4.1, h4.2⟩ h5 h6 h7 ih2 ih3 ih4 ih5 ih6
  | strCtor h1 _ h3 h4 _ ih1 ih2 =>
    exact .strCtor h1 ih1 ⟨hExt.string_of_list _ h3.1, h3.2⟩ h4 ih2
  | stringIO h1 h2 h3 => exact .stringIO ⟨hExt.string _ h1.1, h1.2⟩ h2 (stringTypeSchema_mono_known hExt h3)
  | stringFullSchema h1 h2 h3 =>
    exact .stringFullSchema ⟨hExt.string _ h1.1, h1.2⟩ h2 (stringTypeSchema_mono_known hExt h3)
  | asNatLit _ ih => exact .asNatLit ih
  | asNatZero _ h2 ih => exact .asNatZero ih ⟨hExt.nat_zero _ h2.1, h2.2⟩
  | asNatSucc _ h2 _ ih1 ih2 => exact .asNatSucc ih1 ⟨hExt.nat_succ.trans h2.1, h2.2⟩ ih2
  | whnfRefl => exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => exact .whnfStep ih1 ih2
  | stepLocal _ _ h3 ih1 ih2 => exact .stepLocal ih1 ih2 h3
  | stepLet _ ih => exact .stepLet ih
  | stepProj _ _ _ ih1 ih2 ih3 => exact .stepProj ih1 ih2 ih3
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    exact .stepNative h1 h2 h3 ih1 ih2 (nativeResult_mono_known hExt h6)
  | stepSucc h1 h2 h3 h4 h5 _ ih =>
    exact .stepSucc (hExt.nat_succ.trans h1) h2 h3 h4 (hExt.nat _ h5) ih
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 => exact .stepDelta h1 h2 h3 h4 h5 ih1 ih2
  | stepIota h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .stepIota h1 h2 h3 h4 ih1 ih2 ih3 ih4 h9 h10 h11 h12 h13 ih5 h15 ih6 ih7
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    exact .stepQuot h1 h2 h3 ih1 ih2 h6 ih3 ih4 h9
  | iotaPlain => exact .iotaPlain
  | iotaKLike _ ih => exact .iotaKLike ih
  | etaSame => exact .etaSame
  | etaExpand h1 _ ih => exact .etaExpand h1 ih
  | litSame => exact .litSame
  | litNat h1 => exact .litNat (natCtor_mono_known hExt h1)
  | litStr _ _ ih1 ih2 => exact .litStr ih1 ih2
  | checkK => exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    exact .checkPositive ih1 ih2 ih3 h4 h5 h6 h7 ih4 h9 ih5
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact .checkFamily ih1 ih2 ih3 ih4 ih5
  | quotPositive h1 h2 h3 _ ih => exact .quotPositive h1 h2 h3 ih
  | quotFamily _ _ _ ih1 ih2 ih3 => exact .quotFamily ih1 ih2 ih3
  | kCtor _ _ h3 h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .kCtor ih1 ih2 h3 h4 h5 h6 h7 h8 ih3 ih4 ih5 ih6
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .structEta h1 h2 ih1 ih2 ih3 h6 h7 h8 h9 h10 h11 h12 h13 ih4 ih5
  | etaNotProp _ ih => exact .etaNotProp ih
  | etaProofOnly _ _ ih1 ih2 => exact .etaProofOnly ih1 ih2
  | etaFieldsDone => exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => exact .etaFieldsNext h1 ih1 ih2 ih3
  | proofOnly h1 h2 h3 h4 _ _ _ ih1 ih2 ih3 => exact .proofOnly h1 h2 h3 h4 ih1 ih2 ih3
  | fieldsEnd _ h2 ih => exact .fieldsEnd ih h2
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .fieldsStep ih1 h2 ih2 ih3 h5 h6 ih4 ih5
  | instManyNil => exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 => exact .instManyCons ih1 h2 ih2 ih3
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 => exact .majorPremise ih1 ih2 ih3 h4 ih4
  | sameFamily _ _ h3 _ ih1 ih2 ih3 => exact .sameFamily ih1 ih2 h3 ih3
  | convArgsNil => exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 => exact .convArgsCons ih1 ih2 ih3
  | convRefl => exact .convRefl
  | convCong _ ih => exact .convCong ih
  | convStepL _ _ _ ih1 ih2 ih3 => exact .convStepL ih1 ih2 ih3
  | convStepR _ _ _ ih1 ih2 ih3 => exact .convStepR ih1 ih2 ih3
  | convWhnfL _ _ _ ih1 ih2 ih3 => exact .convWhnfL ih1 ih2 ih3
  | convWhnfR _ _ _ ih1 ih2 ih3 => exact .convWhnfR ih1 ih2 ih3
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convLam ih1 ih2 ih3 ih4 h5 h6 h7 h8 ih5 ih6 ih7 ih8
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convPi h1 h2 ih1 ih2 ih3 ih4 h7 h8 h9 h10 ih5 ih6 ih7 ih8
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convPiUnused h1 h2 (piAvoids_mono_known h3) (piAvoids_mono_known h4)
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | convNeutral h1 _ ih => exact .convNeutral (sameHead_mono_known h1) ih
  | convProj _ _ _ ih1 ih2 ih3 => exact .convProj ih1 ih2 ih3
  | convStuck _ _ _ ih1 ih2 ih3 => exact .convStuck ih1 ih2 ih3
  | convStrEq h1 h2 => exact .convStrEq h1 h2
  | convNatZero h1 h2 => exact .convNatZero (natZeroV_mono_known hExt h1) (natZeroV_mono_known hExt h2)
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    exact .convNatPred (natPredV_mono_known hExt h1) (natPredV_mono_known hExt h2) ih1 ih2
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact .convProof h1 h2 ih1 ih2 ih3 ih4 ih5
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    exact .convEta ih1 ih2 h3 ih3 ih4 ih5 ih6 h8 h9 h10 h11 h12
      ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    exact .convEtaR ih1 ih2 h3 ih3 ih4 ih5 ih6 h8 h9 h10 h11 h12
      ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14
  | convNatL h1 _ ih => exact .convNatL (natCtor_mono_known hExt h1) ih
  | convNatR h1 _ ih => exact .convNatR (natCtor_mono_known hExt h1) ih
  | convStrL _ _ _ ih1 ih2 ih3 => exact .convStrL ih1 ih2 ih3
  | convStrR _ _ _ ih1 ih2 ih3 => exact .convStrR ih1 ih2 ih3
  | convStructEta _ ih => exact .convStructEta ih
  | convStructEtaR _ ih => exact .convStructEtaR ih
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .convUnit h1 h2 ih1 ih2 h5 h6 h7 h8 h9 h10 h11 ih3 ih4 ih5
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .etaConv h1 h2 h3 h4 h5 ih1 ih2 ih3 ih4 ih5
  | etaConvFieldsNil => exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 => exact .etaConvFieldsCons ih1 ih2 ih3 ih4
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .etaConvPartial h1 h2 h3 h4 h5 ih1 ih2 ih3 ih4 ih5
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .etaConvUnderStep ih1 h2 ih2 h4 h5 h6 h7 h8 ih3 ih4 ih5 ih6
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 => exact .etaConvUnderDone h1 h2 h3 h4 ih1
  | spinesNil => exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 => exact .spinesApp ih1 ih2 ih3
  | spinesProof _ h2 _ ih1 ih2 => exact .spinesProof ih1 h2 ih2
  | spinesAbsent _ h2 h3 ih => exact .spinesAbsent ih h2 (absentArg_mono_known h3)
  | sigArg h1 _ _ ih1 ih2 => exact .sigArg h1 ih1 ih2
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 => exact .teleHere ih1 h2 ih2 ih3 h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 => exact .teleNext h1 ih1 h3 ih2 h5 h6 ih3 ih4
  | congRefl => exact .congRefl
  | congClosure h1 => exact .congClosure (sameClosure_mono_known h1)
  | congConv _ _ ih1 ih2 => exact .congConv ih1 ih2
  | congOfBody _ ih => exact .congOfBody ih
  | congNeutral h1 _ ih => exact .congNeutral (sameHead_mono_known h1) ih
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .congPi ih1 ih2 ih3 ih4 h5 h6 h7 h8 ih5 ih6 ih7 ih8
  | congArgsNil => exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => exact .congArgsCons ih1 ih2 ih3
  | congBodyRefl => exact .congBodyRefl
  | congBodyClosure h1 => exact .congBodyClosure (sameClosure_mono_known h1)
  | congBodyNeutral h1 _ ih => exact .congBodyNeutral (sameHead_mono_known h1) ih
  | congBodyProj _ _ _ ih1 ih2 ih3 => exact .congBodyProj ih1 ih2 ih3
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .congBodyLam ih1 ih2 ih3 ih4 h5 h6 h7 h8 ih5 ih6 ih7 ih8
  | congBodyPi _ ih => exact .congBodyPi ih
  | domLam _ ih => exact .domLam ih
  | domPi _ ih => exact .domPi ih
  | domLamType => exact .domLamType
  | constType h1 h2 h3 _ ih => exact .constType h1 h2 h3 ih
  | headRigid => exact .headRigid
  | headLoc => exact .headLoc
  | headConst h1 h2 h3 _ ih => exact .headConst h1 h2 h3 ih
  | headProj _ _ ih1 ih2 => exact .headProj ih1 ih2
  | headStuck _ ih => exact .headStuck ih
  | headLet => exact .headLet
  | inferBound h1 h2 _ ih => exact .inferBound h1 h2 ih
  | inferFree h1 h2 h3 => exact .inferFree h1 h2 h3
  | inferSort h1 h2 h3 =>
    exact .inferSort h1 h2 (fun hg => ⟨(h3 hg).1, fun hs => levelUsesOnly_mono_known ((h3 hg).2 hs)⟩)
  | inferConst h1 h2 h3 h4 h5 _ ih =>
    exact .inferConst h1 h2 h3 h4 (fun hg => ⟨(h5 hg).1, (h5 hg).2.1,
      fun hs j hj => levelUsesOnly_mono_known ((h5 hg).2.2 hs j hj)⟩) ih
  | inferNat h1 h2 h3 => exact .inferNat h1 ⟨hExt.nat _ h2.1, h2.2⟩ h3
  | inferStr h1 _ ih => exact .inferStr h1 ih
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 => exact .appIOUses h1 ih1 ih2 h4 ih3 ih4
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 => exact .appIOAvoids h1 ih1 ih2 h4 (piAvoids_mono_known h5) ih3
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .appFullUses h1 ih1 ih2 h4 ih3 ih4 ih5 ih6 ih7 ih8
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .appFullAvoids h1 ih1 ih2 h4 ih3 ih4 ih5 ih6 (piAvoids_mono_known h9) ih7
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .appFullLamClosed h1 h2 ih1 ih2 ih3 h6 h7 ih4 ih5 ih6 ih7 h12
  | inferAgree h1 h2 _ ih => exact .inferAgree (agree_mono_known h1) h2 ih
  | lamIO h1 _ h3 h4 ih => exact .lamIO h1 ih (agree_mono_known h3) h4
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    exact .lamFull h1 ih1 ih2 ih3 h5 h6 ih4 (agree_mono_known h8) h9
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 => exact .inferPi h1 ih1 ih2 ih3 h5 h6 ih4 ih5
  | letIO h1 _ _ ih1 ih2 => exact .letIO h1 ih1 ih2
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .letFull h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | inferProj h1 _ _ _ ih1 ih2 ih3 => exact .inferProj h1 ih1 ih2 ih3
  | ioOfFull _ ih => exact .ioOfFull ih
  | vSortIO => exact .vSortIO
  | vSortFull h1 => exact .vSortFull h1
  | vNat h1 h2 => exact .vNat ⟨hExt.nat _ h1.1, h1.2⟩ h2
  | vStr _ ih => exact .vStr ih
  | vLamIO _ ih => exact .vLamIO ih
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 => exact .vLamFull ih1 ih2 ih3 h4 h5 ih4
  | vPiIO h1 _ ih => exact .vPiIO h1 ih
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 => exact .vPiFull ih1 ih2 ih3 h4 h5 ih4 ih5
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 => exact .vLamTypeFull ih1 ih2 h3 h4 ih3 ih4 ih5
  | vNeutral _ _ ih1 ih2 => exact .vNeutral ih1 ih2
  | vtypeVariant h1 _ ih => exact .vtypeVariant h1 ih
  | vtypeIOOfFull _ ih => exact .vtypeIOOfFull ih
  | spineNil => exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 => exact .spineAppIO ih1 h2 ih2 ih3
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .spineAppFull ih1 h2 ih2 ih3 ih4 ih5 ih6 ih7
  | instPi _ ih => exact .instPi ih
  | instLamType _ ih => exact .instLamType ih
  | levelSort _ ih => exact .levelSort ih
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 => exact .levelPi ih1 h2 ih2 ih3 h5 h6 ih4 ih5
  | levelNeutral _ _ _ ih1 ih2 ih3 => exact .levelNeutral ih1 ih2 ih3
  | propSort _ ih => exact .propSort ih
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 => exact .propPi ih1 h2 ih2 h4 h5 ih3 ih4
  | propYes _ _ _ h4 ih1 ih2 ih3 => exact .propYes ih1 ih2 ih3 h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => exact .propNo ih1 ih2 ih3 h4
  | propGuardSkip => exact .propGuardSkip
  | propGuardCheck _ ih => exact .propGuardCheck ih
  | projPropIO => exact .projPropIO
  | projPropDeclared h1 => exact .projPropDeclared h1
  | projPropCheck h1 _ ih => exact .projPropCheck h1 ih
  | projType _ h2 hs h3 h4 h5 _ _ _ _ _ h11 _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .projType ih1 h2 hs h3 h4 h5 ih2 ih3 ih4 ih5 ih6 h11 ih7 ih8
  | projFieldsDone => exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .projFieldsUses h1 ih1 h3 ih2 ih3 ih4 ih5 ih6
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    exact .projFieldsAvoids h1 ih1 h3 (piAvoids_mono_known h4) ih2 ih3
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 => exact .checkValueBase ih1 ih2 ih3 ih4
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 => exact .checkValueLamSame h1 h2 ih1 h4 h5 ih2
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .checkValueLamDiff h1 h2 h3 ih1 ih2 ih3 ih4 ih5 ih6 h10 h11 ih7

theorem schemaCert_mono_known {W : Layered.Nbe.World} {knW : nbe.Known}
    (hExt : KnownExtends W.known knW) {T : LocalTable} {Δ : Layered.Nbe.Ctx} {pi l r : U32}
    (h : Layered.Check.SchemaCert W T Δ pi l r) :
    Layered.Check.SchemaCert { W with known := knW } T Δ pi l r := by
  obtain ⟨⟨τ, u, hTy⟩, hL, hR⟩ := h
  refine ⟨⟨τ, u, fun Δ' hsf => ?_⟩, fun Δ' hsf => derives_mono_known hExt (hL Δ' hsf), ?_⟩
  · obtain ⟨h1, h2⟩ := hTy Δ' hsf
    exact ⟨derives_mono_known hExt h1, derives_mono_known hExt h2⟩
  · rcases hR with rfl | ⟨hR1, a, b, ha, hb, hconv⟩
    · exact .inl rfl
    · exact .inr ⟨fun Δ' hsf => derives_mono_known hExt (hR1 Δ' hsf),
        a, b, fun Δ' hsf => derives_mono_known hExt (ha Δ' hsf),
        fun Δ' hsf => derives_mono_known hExt (hb Δ' hsf),
        fun Δ' hsf => (hconv Δ' hsf).elim
          (fun h => .inl (derives_mono_known hExt h))
          (fun h => .inr (derives_mono_known hExt h))⟩

/-- `VExt` lifts a `WorldAgreesC` witness on `maskedNatFreeAt` from `v` to `w`. -/
theorem worldAgreesC_of_vext {v w : native.Verifier} {S_drop : U32 → Bool} {knW : nbe.Known}
    {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    (hL : WorldAgreesC (maskedNatFreeAt v S_drop knW) g K (withTerms L v.en.t))
    (hext : VExt v w)
    (hclosed : ∀ n m, CRowEdge (maskedNatFreeAt w S_drop knW) n m →
      CRowEdge (maskedNatFreeAt v S_drop knW) n m) :
    WorldAgreesC (maskedNatFreeAt w S_drop knW) g K (withTerms L w.en.t) := by
  have hW : maskedNatFreeAt w S_drop knW =
      { maskedNatFreeAt v S_drop knW with node := fun e => termCell w.en.t.scope e.val } := by
    unfold maskedNatFreeAt Layered.Check.maskWorld natFreeWorld
    rw [hext.envEq, hext.uEq]
  have back : ∀ {n : U32}, CFootprint (maskedNatFreeAt w S_drop knW) g K n →
      CFootprint (maskedNatFreeAt v S_drop knW) g K n := by
    intro n h
    induction h with
    | ofKey hk => exact .ofKey hk
    | ofSpelling hs => exact .ofSpelling hs
    | step _ he ih => exact .step ih (hclosed _ _ he)
  rw [hW] at back ⊢
  exact
    { declSound := fun n d occ hdn hocc => rowReadsAsC_vext hext (hL.declSound n d occ hdn hocc)
      resolveSafe := hL.resolveSafe
      resolvesSafeFoot := fun n d hfoot hdn hs => hL.resolvesSafeFoot n d (back hfoot) hdn hs
      spellingsAgree := hL.spellingsAgree
      knownMatch := by obtain ⟨⟩ := hL.knownMatch; constructor <;> assumption
      nodesAgree := fun _ _ h => h
      nodesAgreeInv := fun _ _ h => h
      ctorCoordKind := hL.ctorCoordKind
      srcLevelsAgree := hL.srcLevelsAgree
      levelsAgree := hL.levelsAgree
      reservedBuiltins := hL.reservedBuiltins
      nativeSound := fun _ _ _ _ _ _ _ _ _ hauth => by
        simp only [maskedNatFreeAt, Layered.Check.maskWorld, natFreeWorld] at hauth
      propProjMotiveOK := hL.propProjMotiveOK }

/-! ### 2. Closed head denotations, masked Peano/Bools coupling, and open placeholder readings -/

/-- Constant handle `n` instantiated at `k` copies of level `1` (`Level.succ .zero`) denotes
closed expression `h : Expr L.ζ 0 0` in `L`. -/
def DenotesHead (L : LogicalWorld) (n : U32) (k : Nat) (h : Expr L.ζ 0 0) : Prop :=
  ∃ occ rc, L.B.resolve n = some occ ∧ L.B.coord occ = some rc ∧
    denoteCoord (ℓ := 0) L.E L.B rc (List.replicate k (.succ .zero)) = some h

/-- Every constant returned by `native.Closure.get c text = Result.ok (some d)` lies in `CFootprint`
of `K₀` in `maskedNatFree v S_drop` and is retained (`S_drop d = false`). -/
def ClosureInFootprint (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC)
    (K₀ : U32 → Prop) (c : native.Closure) : Prop :=
  ∀ text d, native.Closure.get c text = Result.ok (some d) →
    CFootprint (maskedNatFree v S_drop) g K₀ d ∧ S_drop d = false

/-- Any safe declaration `n` in `CFootprint` on `maskedNatFreeAt` with universe arity `k` denotes
a closed head `h : Expr L.ζ 0 0` at `k` copies of level `1`. -/
theorem denotesHead_of_safe_footprint {v : native.Verifier} {S_drop : U32 → Bool} {knW : nbe.Known}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {n : U32} {d : DeclInfo} {k : Nat}
    (hL : WorldAgreesC (maskedNatFreeAt v S_drop knW) g K₀ (withTerms L v.en.t))
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ n)
    (hdecl : (maskedNatFree v S_drop).decl n = some d)
    (hsafe : d.Safe) (harity : d.params.length = k) :
    ∃ h : Expr L.ζ 0 0, DenotesHead L n k h := by
  obtain ⟨occ, hocc⟩ := hL.resolvesSafeFoot n d (cfootprint_of_known_eq.mpr hfoot) hdecl hsafe
  obtain ⟨rc, hnd, ty₀, u, hco, -, -, -, hden, -⟩ := hL.declSound n d occ hdecl hocc
  obtain ⟨t, ht, -⟩ := hden (ℓ := 0) (List.replicate k (.succ .zero)) (by simp [harity])
  exact ⟨t, occ, rc, hocc, hco, ht⟩

/-- Coupling of `v`'s `Nat`/`Nat.zero`/`Nat.succ` handles to a `Model.Native.Peano L.E`
matching `litN L.E L.B`, with all three handles in `CFootprint` and retained by `S_drop`. -/
structure PeanoMatch (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC)
    (K₀ : U32 → Prop) (L : LogicalWorld) (P : Peano L.E) : Prop where
  footNat : CFootprint (maskedNatFree v S_drop) g K₀ v.nat
  footZero : CFootprint (maskedNatFree v S_drop) g K₀ v.zero
  footSucc : CFootprint (maskedNatFree v S_drop) g K₀ v.succ
  keptNat : S_drop v.nat = false
  keptZero : S_drop v.zero = false
  keptSucc : S_drop v.succ = false
  nat : DenotesHead L v.nat 0 P.nat
  zero : DenotesHead L v.zero 0 P.zero
  succ : DenotesHead L v.succ 0 P.succ
  litEq : ∀ k : Nat, litN L.E L.B k = some (P.lit k)

/-- Coupling of `v.boolean = some (b, ff, tt)` to `Bools L.E`, with all three handles in
`CFootprint` and retained by `S_drop`. -/
structure BoolsMatch (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC)
    (K₀ : U32 → Prop) (L : LogicalWorld) (b ff tt : U32) (Bl : Bools L.E) : Prop where
  footBool : CFootprint (maskedNatFree v S_drop) g K₀ b
  footFf : CFootprint (maskedNatFree v S_drop) g K₀ ff
  footTt : CFootprint (maskedNatFree v S_drop) g K₀ tt
  keptBool : S_drop b = false
  keptFf : S_drop ff = false
  keptTt : S_drop tt = false
  bool : DenotesHead L b 0 Bl.bool
  ff : DenotesHead L ff 0 Bl.ff
  tt : DenotesHead L tt 0 Bl.tt

/-- Bundle of a closed, safe `LogicalWorld` `L` coupled to `v` with Peano/Bool heads, closed
sub-world mask `S_drop`, clean known slots, and masked nat-free world agreement at `K₀`
over some extended known-constants record `knW`. -/
structure VWorld (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (P : Peano L.E) (Bl : Option (Bools L.E)) : Prop where
  psEmpty : L.ps = List.nil
  safe : L.unsafe_ = false
  srcLevels : L.srcLevels = arenaCell v.en.t.u.levels
  world : ∃ knW, KnownExtends v.en.known knW ∧
    Layered.Check.WorldSubClosed (maskedNatFreeAt v S_drop knW)
      (natFreeWorld v.en.t v.en.env knW) S_drop ∧
    Layered.Check.KnownClean (maskedNatFreeAt v S_drop knW) S_drop ∧
    WorldAgreesC (maskedNatFreeAt v S_drop knW) g K₀ (withTerms L v.en.t)
  peano : PeanoMatch v S_drop g K₀ L P
  bools : ∀ b ff tt, v.boolean = some (b, ff, tt) →
    ∃ B, Bl = some B ∧ BoolsMatch v S_drop g K₀ L b ff tt B

theorem worldSubClosed_of_knownExtends {v : native.Verifier} {S_drop : U32 → Bool} {knW : nbe.Known}
    (hExt : KnownExtends v.en.known knW)
    (hsub : Layered.Check.WorldSubClosed (maskedNatFreeAt v S_drop knW)
      (natFreeWorld v.en.t v.en.env knW) S_drop) :
    Layered.Check.WorldSubClosed (maskedNatFree v S_drop)
      (natFreeWorld v.en.t v.en.env v.en.known) S_drop where
  node_eq := rfl
  srcLevel_eq := rfl
  level_eq := rfl
  known_eq := rfl
  natOp_eq := rfl
  authorized_clean := fun _ _ => Iff.rfl
  decl_clean := hsub.decl_clean
  decl_new := hsub.decl_new
  row_closed := fun n d m hdn he =>
    hsub.row_closed n d m hdn (by cases he with
      | ty h1 h2 => exact .ty h1 h2
      | defVal h1 h2 h3 h4 => exact .defVal h1 h2 h3 h4
      | recRuleCtor h1 h2 h3 => exact .recRuleCtor h1 h2 h3
      | recRuleRhs h1 h2 h3 h4 => exact .recRuleRhs h1 h2 h3 h4
      | ctorInduct h1 h2 => exact .ctorInduct h1 h2
      | recInduct h1 h2 => exact .recInduct h1 h2
      | indCtor h1 h2 h3 => exact .indCtor h1 h2 h3
      | indAll h1 h2 h3 => exact .indAll h1 h2 h3)
  decl_ty_clean := fun n d hdn => cleanTerm_of_knownExtends hExt (hsub.decl_ty_clean n d hdn)
  decl_def_clean := fun n d val hints hdn hs hk =>
    cleanTerm_of_knownExtends hExt (hsub.decl_def_clean n d val hints hdn hs hk)
  decl_rec_clean := fun n d np ni nm nmin rules k ind r hdn hk hr =>
    cleanTerm_of_knownExtends hExt (hsub.decl_rec_clean n d np ni nm nmin rules k ind r hdn hk hr)

theorem knownClean_of_knownExtends {v : native.Verifier} {S_drop : U32 → Bool} {knW : nbe.Known}
    (hExt : KnownExtends v.en.known knW)
    (hclean : Layered.Check.KnownClean (maskedNatFreeAt v S_drop knW) S_drop) :
    Layered.Check.KnownClean (maskedNatFree v S_drop) S_drop :=
  ⟨fun n hn => hclean.1 n (hExt.nat n hn),
   fun n hn => hclean.2.1 n (hExt.nat_zero n hn),
   fun n hn => hclean.2.2.1 n (hExt.nat_succ.trans hn),
   fun n hn => hclean.2.2.2.1 n (hExt.bool_true n hn),
   fun n hn => hclean.2.2.2.2 n (hExt.bool_false n hn)⟩

theorem VWorld.subClosed₀ {v : native.Verifier} {S_drop : U32 → Bool} {g : GenContextC}
    {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    (hW : VWorld v S_drop g K₀ L P Bl) :
    Layered.Check.WorldSubClosed (maskedNatFree v S_drop)
      (natFreeWorld v.en.t v.en.env v.en.known) S_drop := by
  obtain ⟨_, hExt, hsub, _, _⟩ := hW.world
  exact worldSubClosed_of_knownExtends hExt hsub

theorem avoids_vext {v w : native.Verifier} (hext : VExt v w) {e : U32} {i : Nat}
    (h : Avoids (natFreeWorld v.en.t v.en.env v.en.known) e i) :
    Avoids (natFreeWorld w.en.t w.en.env w.en.known) e i := by
  have hn := natFreeWorld_node_vext hext
  induction h with
  | bound hc hj => exact .bound (hn _ _ hc) hj
  | free hc => exact .free (hn _ _ hc)
  | sort hc => exact .sort (hn _ _ hc)
  | const hc => exact .const (hn _ _ hc)
  | nat hc => exact .nat (hn _ _ hc)
  | str hc => exact .str (hn _ _ hc)
  | app hc _ _ ih1 ih2 => exact .app (hn _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hn _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hn _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hn _ _ hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj (hn _ _ hc) ih

/-- A name `CTermNames` finds in an extension of a store, below a handle the store reads, it finds
in the store itself. -/
private theorem cTermNames_of_denotes {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes nodes' : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {e c : U32}
    (hc : CTermNames (fun x => nodes' x.val) e c) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)} {t : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t → CTermNames (fun x => nodes x.val) e c := by
  induction hc with
  | const hcell =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .const ‹_›
  | projOwner hcell =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projOwner ‹_›
  | projRecv hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projRecv ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamDom hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamDom ‹_› (ih (by assumption))
  | lamBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamBody ‹_› (ih (by assumption))
  | piDom hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piDom ‹_› (ih (by assumption))
  | piBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piBody ‹_› (ih (by assumption))
  | letTy hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letTy ‹_› (ih (by assumption))
  | letVal hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letVal ‹_› (ih (by assumption))
  | letBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letBody ‹_› (ih (by assumption))

private theorem cTermHasStr_of_denotes {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes nodes' : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {e : U32}
    (hc : Layered.Check.CTermHasStr (fun x => nodes' x.val) e) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)} {t : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t →
      Layered.Check.CTermHasStr (fun x => nodes x.val) e := by
  induction hc with
  | str hcell =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .str ‹_›
  | projRecv hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projRecv ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamDom hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamDom ‹_› (ih (by assumption))
  | lamBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamBody ‹_› (ih (by assumption))
  | piDom hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piDom ‹_› (ih (by assumption))
  | piBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piBody ‹_› (ih (by assumption))
  | letTy hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letTy ‹_› (ih (by assumption))
  | letVal hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letVal ‹_› (ih (by assumption))
  | letBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letBody ‹_› (ih (by assumption))

/-- A name `CTermNames` finds in an extension of a store, below a handle the store decodes, it
finds in the store itself. -/
private theorem cTermNames_of_raw {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {e c : U32}
    (hc : CTermNames (fun x => nodes' x.val) e c) :
    ∀ {raw : RawTerm}, RawTermDenotes nodes e raw → CTermNames (fun x => nodes x.val) e c := by
  induction hc with
  | const hcell =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .const ‹_›
  | projOwner hcell =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projOwner ‹_›
  | projRecv hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projRecv ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamDom hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamDom ‹_› (ih (by assumption))
  | lamBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamBody ‹_› (ih (by assumption))
  | piDom hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piDom ‹_› (ih (by assumption))
  | piBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piBody ‹_› (ih (by assumption))
  | letTy hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letTy ‹_› (ih (by assumption))
  | letVal hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letVal ‹_› (ih (by assumption))
  | letBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letBody ‹_› (ih (by assumption))

private theorem cTermFrees_of_raw {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {e : U32} {idx : Nat}
    (hc : Layered.Check.CTermFrees (fun x => nodes' x.val) e idx) :
    ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      Layered.Check.CTermFrees (fun x => nodes x.val) e idx := by
  induction hc with
  | free hcell =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .free ‹_›
  | projRecv hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projRecv ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamDom hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamDom ‹_› (ih (by assumption))
  | lamBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamBody ‹_› (ih (by assumption))
  | piDom hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piDom ‹_› (ih (by assumption))
  | piBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piBody ‹_› (ih (by assumption))
  | letTy hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letTy ‹_› (ih (by assumption))
  | letVal hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letVal ‹_› (ih (by assumption))
  | letBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letBody ‹_› (ih (by assumption))

private theorem cTermHasStr_of_raw {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {e : U32}
    (hc : Layered.Check.CTermHasStr (fun x => nodes' x.val) e) :
    ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      Layered.Check.CTermHasStr (fun x => nodes x.val) e := by
  induction hc with
  | str hcell =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .str ‹_›
  | projRecv hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projRecv ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamDom hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamDom ‹_› (ih (by assumption))
  | lamBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamBody ‹_› (ih (by assumption))
  | piDom hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piDom ‹_› (ih (by assumption))
  | piBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piBody ‹_› (ih (by assumption))
  | letTy hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letTy ‹_› (ih (by assumption))
  | letVal hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letVal ‹_› (ih (by assumption))
  | letBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letBody ‹_› (ih (by assumption))

private theorem maskedNatFreeAt_decl_vext {v w : native.Verifier} {S_drop : U32 → Bool}
    {knW : nbe.Known} (hext : VExt v w) :
    (maskedNatFreeAt w S_drop knW).decl = (maskedNatFreeAt v S_drop knW).decl := by
  funext n
  unfold maskedNatFreeAt Layered.Check.maskWorld natFreeWorld
  dsimp only
  rw [hext.envEq]

theorem knownClean_of_known_eq {W₁ W₂ : Layered.Nbe.World} {S_drop : U32 → Bool}
    (hk : W₂.known = W₁.known) (h : Layered.Check.KnownClean W₁ S_drop) :
    Layered.Check.KnownClean W₂ S_drop := by
  unfold Layered.Check.KnownClean at h ⊢
  rw [hk]
  exact h

theorem stringKnownClean_of_known_eq {W₁ W₂ : Layered.Nbe.World} {S_drop : U32 → Bool}
    (hk : W₂.known = W₁.known) (h : Layered.Check.StringKnownClean W₁ S_drop) :
    Layered.Check.StringKnownClean W₂ S_drop := by
  unfold Layered.Check.StringKnownClean at h ⊢
  rw [hk]
  exact h

private theorem maskedNatFreeAt_known (v : native.Verifier) (S_drop : U32 → Bool) (knW : nbe.Known) :
    (maskedNatFreeAt v S_drop knW).known = knW := rfl

private theorem cleanTerm_of_vext {v w : native.Verifier} {S_drop : U32 → Bool} {knW : nbe.Known}
    (hstore : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope) (hext : VExt v w)
    {e : U32} (hlt : e.val < termLen v.en.t.scope)
    (hc : Layered.Check.CleanTerm (maskedNatFreeAt v S_drop knW) S_drop (fun _ => False) e) :
    Layered.Check.CleanTerm (maskedNatFreeAt w S_drop knW) S_drop (fun _ => False) e := by
  obtain ⟨raw, hraw⟩ := hstore.terms.decodes e hlt
  have hk : (maskedNatFreeAt w S_drop knW).known = (maskedNatFreeAt v S_drop knW).known :=
    (maskedNatFreeAt_known w S_drop knW).trans (maskedNatFreeAt_known v S_drop knW).symm
  exact ⟨fun c hcn => hc.1 c (cTermNames_of_raw hext.cells hcn hraw),
    fun i hcf => hc.2.1 i (cTermFrees_of_raw hext.cells hcf hraw),
    fun hcs => stringKnownClean_of_known_eq hk (hc.2.2 (cTermHasStr_of_raw hext.cells hcs hraw))⟩

private theorem maskedNatFreeAt_decl_raw {v : native.Verifier} {S_drop : U32 → Bool}
    {knW : nbe.Known} {n : U32} {d : DeclInfo}
    (h : (maskedNatFreeAt v S_drop knW).decl n = some d) :
    (natFreeWorld v.en.t v.en.env v.en.known).decl n = some d := by
  unfold maskedNatFreeAt Layered.Check.maskWorld at h
  dsimp only at h
  split at h
  · cases h
  · unfold natFreeWorld at h ⊢; exact h

/-- Under `VState`, `CRowEdge` on `maskedNatFreeAt` cannot gain new edges across `VExt`. -/
private theorem cRowEdge_maskedAt_back {G : Ghost} {Δ : Layered.Nbe.Ctx} {v w : native.Verifier}
    {S_drop : U32 → Bool} {knW : nbe.Known} (hst : VState G Δ v) (hext : VExt v w) {n m : U32}
    (he : CRowEdge (maskedNatFreeAt w S_drop knW) n m) :
    CRowEdge (maskedNatFreeAt v S_drop knW) n m := by
  have hd := maskedNatFreeAt_decl_vext (S_drop := S_drop) (knW := knW) hext
  have back : ∀ {e c : U32}, e.val < termLen v.en.t.scope →
      CTermNames (maskedNatFreeAt w S_drop knW).node e c →
      CTermNames (maskedNatFreeAt v S_drop knW).node e c := fun hlt hc => by
    obtain ⟨raw, hraw⟩ := hst.storeOK.terms.decodes _ hlt
    exact cTermNames_of_raw hext.cells hc hraw
  cases he with
  | ty hd' ht =>
    rw [hd] at hd'
    exact .ty hd' (back (hst.declsIn _ _ (maskedNatFreeAt_decl_raw hd')).1 ht)
  | defVal hd' hs hk ht =>
    rw [hd] at hd'
    exact .defVal hd' hs hk (back ((hst.declsIn _ _ (maskedNatFreeAt_decl_raw hd')).2.1 _ _ hk) ht)
  | recRuleCtor hd' hk hr => exact .recRuleCtor (hd ▸ hd') hk hr
  | recRuleRhs hd' hk hr ht =>
    rw [hd] at hd'
    exact .recRuleRhs hd' hk hr (back ((hst.declsIn _ _ (maskedNatFreeAt_decl_raw hd')).2.2 _ _ _ _ _ _ _ _ hk hr) ht)
  | ctorInduct hd' hk => exact .ctorInduct (hd ▸ hd') hk
  | recInduct hd' hk => exact .recInduct (hd ▸ hd') hk
  | indCtor hd' hk hc => exact .indCtor (hd ▸ hd') hk hc
  | indAll hd' hk hm => exact .indAll (hd ▸ hd') hk hm

/-- Under `VState`, `WorldSubClosed` is preserved across `VExt` at any `knW`. -/
theorem worldSubClosed_of_vext {G : Ghost} {Δ : Layered.Nbe.Ctx} {v w : native.Verifier}
    {S_drop : U32 → Bool} {knW : nbe.Known} (hst : VState G Δ v) (hext : VExt v w)
    (hsub : Layered.Check.WorldSubClosed (maskedNatFreeAt v S_drop knW)
      (natFreeWorld v.en.t v.en.env knW) S_drop) :
    Layered.Check.WorldSubClosed (maskedNatFreeAt w S_drop knW)
      (natFreeWorld w.en.t w.en.env knW) S_drop := by
  have hd := maskedNatFreeAt_decl_vext (S_drop := S_drop) (knW := knW) hext
  refine
    { node_eq := rfl
      srcLevel_eq := rfl
      level_eq := rfl
      known_eq := rfl
      natOp_eq := rfl
      authorized_clean := fun _ _ => Iff.rfl
      decl_clean := fun n hn => by
        unfold maskedNatFreeAt Layered.Check.maskWorld
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
      decl_new := fun n hn => by
        unfold maskedNatFreeAt Layered.Check.maskWorld
        simp only [hn, ↓reduceIte]
      row_closed := fun n d m hdn he =>
        hsub.row_closed n d m (hd ▸ hdn) (cRowEdge_maskedAt_back hst hext he)
      decl_ty_clean := fun n d hdn => by
        have hdn' : (maskedNatFreeAt v S_drop knW).decl n = some d := hd ▸ hdn
        exact cleanTerm_of_vext hst.storeOK hext (hst.declsIn n d (maskedNatFreeAt_decl_raw hdn')).1
          (hsub.decl_ty_clean n d hdn')
      decl_def_clean := fun n d val hints hdn hs hk => by
        have hdn' : (maskedNatFreeAt v S_drop knW).decl n = some d := hd ▸ hdn
        exact cleanTerm_of_vext hst.storeOK hext
          ((hst.declsIn n d (maskedNatFreeAt_decl_raw hdn')).2.1 val hints hk)
          (hsub.decl_def_clean n d val hints hdn' hs hk)
      decl_rec_clean := fun n d np ni nm nmin rules k ind r hdn hk hr => by
        have hdn' : (maskedNatFreeAt v S_drop knW).decl n = some d := hd ▸ hdn
        exact cleanTerm_of_vext hst.storeOK hext
          ((hst.declsIn n d (maskedNatFreeAt_decl_raw hdn')).2.2 np ni nm nmin rules k ind r hk hr)
          (hsub.decl_rec_clean n d np ni nm nmin rules k ind r hdn' hk hr) }

/-- Under `VState`, all declarations in `v.en.env` are closed in `v.en.t.scope`, so `VExt`
preserves `VWorld` with no extra `CRowEdge` side condition. -/
theorem VState.vworld_mono {G : Ghost} {Δ : Layered.Nbe.Ctx} {v w : native.Verifier}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl) (hext : VExt v w) :
    VWorld w S_drop g K₀ L P Bl where
  psEmpty := hW.psEmpty
  safe := hW.safe
  srcLevels := by rw [hext.uEq]; exact hW.srcLevels
  world := by
    obtain ⟨knW, hExt, hsub, hclean, hAg⟩ := hW.world
    have hk : (maskedNatFreeAt w S_drop knW).known = (maskedNatFreeAt v S_drop knW).known :=
      (maskedNatFreeAt_known w S_drop knW).trans (maskedNatFreeAt_known v S_drop knW).symm
    exact ⟨knW, by rw [hext.knownEq]; exact hExt,
      worldSubClosed_of_vext hst hext hsub,
      knownClean_of_known_eq hk hclean,
      worldAgreesC_of_vext hAg hext (fun _ _ he => cRowEdge_maskedAt_back hst hext he)⟩
  peano :=
    { footNat := by rw [hext.natEq]; exact cfootprint_of_vext hW.peano.footNat hext
      footZero := by rw [hext.zeroEq]; exact cfootprint_of_vext hW.peano.footZero hext
      footSucc := by rw [hext.succEq]; exact cfootprint_of_vext hW.peano.footSucc hext
      keptNat := by rw [hext.natEq]; exact hW.peano.keptNat
      keptZero := by rw [hext.zeroEq]; exact hW.peano.keptZero
      keptSucc := by rw [hext.succEq]; exact hW.peano.keptSucc
      nat := by rw [hext.natEq]; exact hW.peano.nat
      zero := by rw [hext.zeroEq]; exact hW.peano.zero
      succ := by rw [hext.succEq]; exact hW.peano.succ
      litEq := hW.peano.litEq }
  bools := by
    intro b ff tt hbw
    rw [hext.boolEq] at hbw
    obtain ⟨B, hB, hM⟩ := hW.bools b ff tt hbw
    exact ⟨B, hB, ⟨cfootprint_of_vext hM.footBool hext, cfootprint_of_vext hM.footFf hext,
      cfootprint_of_vext hM.footTt hext, hM.keptBool, hM.keptFf, hM.keptTt, hM.bool, hM.ff, hM.tt⟩⟩

theorem ClosureInFootprint.of_vext {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {c : native.Closure}
    (h : ClosureInFootprint v S_drop g K₀ c) (hext : VExt v w) :
    ClosureInFootprint w S_drop g K₀ c := fun text d hget =>
  let ⟨hf, hk⟩ := h text d hget
  ⟨cfootprint_of_vext hf hext, hk⟩

/-- Convert a `Metalean.Ctx` (no `let` bindings) into a `LocalTele`. -/
def localTeleOfCtx {ζ : Sigs} {ℓ : Nat} : {k : Nat} → Metalean.Ctx ζ ℓ 0 k → Leap.EndStatement.LocalContext ζ ℓ k k
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => (localTeleOfCtx Γ).snocVar A

/-- Map the `i`-th placeholder ID `ps[i]` to `Var i : Var ps.length` (`0` = outermost). -/
def placeholderMap : (ps : List U32) → U32 → Option (Var ps.length)
  | List.nil, _ => none
  | p :: ps, q =>
      if q = p then some ⟨0, by simp⟩
      else (placeholderMap ps q).map fun v => ⟨v.val + 1, by simp⟩

/-- Structural projection-safety for a verifier handle `e : U32` reading as `E_e : Expr L.ζ 0 k`:
every `.Proj` node reachable below `e` in `nodes` sits inside a closed, well-typed subterm in
`L.E[.nil]`. -/
inductive VClosedProj (L : LogicalWorld) (nodes : Nat → Option expr_ast.Node) :
    {k : Nat} → U32 → Expr L.ζ 0 k → Prop where
  | closedTyped {k : Nat} {e : U32} {E_e : Expr L.ζ 0 k} {E₀ T : Expr L.ζ 0 0} :
      E_e = E₀.rename (Fin.elim0 : Ren 0 k) →
      ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil .nil (fun _ => none) e E₀ →
      ExprProjTeleOK L.E L.B nodes e E₀ →
      (L.E[.nil] ⊢ E₀ : T) →
      VClosedProj L nodes (k := k) e E_e
  | bound {k : Nat} {e : U32} {i : U32} {v : Var k} :
      nodes e.val = some (.Bound i) → VClosedProj L nodes e (.var v)
  | free {k : Nat} {e : U32} {p : U32} {v : Var k} :
      nodes e.val = some (.Free p) → VClosedProj L nodes e (.var v)
  | sort {k : Nat} {e : U32} {l : U32} {lv : Level 0} :
      nodes e.val = some (.Sort l) → VClosedProj L nodes (k := k) e (.sort lv)
  | const {k : Nat} {e : U32} {n : U32} {us : expr_ast.universe_args.UniverseArgs} {t : Expr L.ζ 0 k} :
      nodes e.val = some (.Const n us) → VClosedProj L nodes e t
  | natLit {k : Nat} {e : U32} {n : BigUint} {t : Expr L.ζ 0 k} :
      nodes e.val = some (.Nat n) → VClosedProj L nodes e t
  | strLit {k : Nat} {e : U32} {s : String} {t : Expr L.ζ 0 k} :
      nodes e.val = some (.Str s) → VClosedProj L nodes e t
  | app {k : Nat} {e f a : U32} {fE aE : Expr L.ζ 0 k} :
      nodes e.val = some (.App f a) →
      VClosedProj L nodes f fE → VClosedProj L nodes a aE →
      VClosedProj L nodes e (.app fE aE)
  | lam {k : Nat} {e d b : U32} {dE : Expr L.ζ 0 k} {bE : Expr L.ζ 0 (k + 1)} :
      nodes e.val = some (.Lam d b) →
      VClosedProj L nodes d dE → VClosedProj L nodes b bE →
      VClosedProj L nodes e (.lam dE bE)
  | pi {k : Nat} {e d b : U32} {dE : Expr L.ζ 0 k} {bE : Expr L.ζ 0 (k + 1)} :
      nodes e.val = some (.Pi d b) →
      VClosedProj L nodes d dE → VClosedProj L nodes b bE →
      VClosedProj L nodes e (.forallE dE bE)
  | letE {k : Nat} {e t v b : U32} {tE vE : Expr L.ζ 0 k} {bE : Expr L.ζ 0 (k + 1)} :
      nodes e.val = some (.Let t v b) →
      VClosedProj L nodes t tE → VClosedProj L nodes v vE → VClosedProj L nodes b bE →
      VClosedProj L nodes e (.letE tE vE bE)

theorem VClosedProj.mono {L : LogicalWorld} {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x)
    {k : Nat} {e : U32} {E_e : Expr L.ζ 0 k} (h : VClosedProj L nodes e E_e) :
    VClosedProj L nodes' e E_e := by
  induction h with
  | @closedTyped k e E_e E₀ T hEq hd hp ht =>
    exact .closedTyped (k := k) hEq (ExprDenotes.mono_nodes hn hd) (ExprProjTeleOK.mono_nodes hn hp) ht
  | bound hc => exact .bound (hn _ _ hc)
  | free hc => exact .free (hn _ _ hc)
  | sort hc => exact .sort (hn _ _ hc)
  | const hc => exact .const (hn _ _ hc)
  | natLit hc => exact .natLit (hn _ _ hc)
  | strLit hc => exact .strLit (hn _ _ hc)
  | app hc _ _ ih1 ih2 => exact .app (hn _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hn _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hn _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hn _ _ hc) ih1 ih2 ih3

theorem VClosedProj.rename {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {k : Nat} {e : U32} {E_e : Expr L.ζ 0 k} (h : VClosedProj L nodes e E_e) :
    ∀ {k' : Nat} (ρ : Ren k k'), VClosedProj L nodes e (E_e.rename ρ) := by
  induction h with
  | @closedTyped k e E_e E₀ T hEq hd hp ht =>
    intro k' ρ
    have hEq' : E_e.rename ρ = E₀.rename (Fin.elim0 : Ren 0 k') := by
      rw [hEq, Expr.rename_rename]
      exact congrArg (fun r => E₀.rename r) (funext fun (v : Fin 0) => v.elim0)
    exact .closedTyped (k := k') hEq' hd hp ht
  | bound hc => intro k' ρ; exact .bound (k := k') hc
  | free hc => intro k' ρ; exact .free (k := k') hc
  | sort hc => intro k' ρ; exact .sort (k := k') hc
  | const hc => intro k' ρ; exact .const (k := k') hc
  | natLit hc => intro k' ρ; exact .natLit (k := k') hc
  | strLit hc => intro k' ρ; exact .strLit (k := k') hc
  | app hc _ _ ih1 ih2 => intro k' ρ; exact .app hc (ih1 ρ) (ih2 ρ)
  | lam hc _ _ ih1 ih2 => intro k' ρ; exact .lam hc (ih1 ρ) (ih2 ρ.lift)
  | pi hc _ _ ih1 ih2 => intro k' ρ; exact .pi hc (ih1 ρ) (ih2 ρ.lift)
  | letE hc _ _ _ ih1 ih2 ih3 => intro k' ρ; exact .letE hc (ih1 ρ) (ih2 ρ) (ih3 ρ.lift)

/-- Structural reading of physical handle `e : U32` in `t.scope` as open expression
`E_e : Expr L.ζ 0 ps.length` under placeholder list `ps` and telescope `Γ`: no loose bound
variables (`∀ i, Avoids ... e i`), all constants inside `CFootprint` and retained by `S_drop`,
string-slot cleanliness whenever a `.Str` node occurs, `ExprDenotes` + `ExprProjTeleOK`, and
projection-safety `VClosedProj`. -/
def VRead (L : LogicalWorld) (v : native.Verifier) (S_drop : U32 → Bool) (g : GenContextC)
    (K₀ : U32 → Prop) (ps : List U32) (Γ : Metalean.Ctx L.ζ 0 0 ps.length)
    (e : U32) (E_e : Expr L.ζ 0 ps.length) : Prop :=
  ps.Nodup ∧
  (∀ p ∈ ps, p.val < v.next.val) ∧
  (∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) e i) ∧
  (∀ c, CTermNames (fun x => termCell v.en.t.scope x.val) e c →
    CFootprint (maskedNatFree v S_drop) g K₀ c ∧ S_drop c = false) ∧
  (Layered.Check.CTermHasStr (fun x => termCell v.en.t.scope x.val) e →
    Layered.Check.StringKnownClean (maskedNatFree v S_drop) S_drop) ∧
  ExprDenotes L.E .all L.B (termCell v.en.t.scope) L.srcLevels List.nil List.nodup_nil
    (localTeleOfCtx Γ) (placeholderMap ps) e E_e ∧
  ExprProjTeleOK L.E L.B (termCell v.en.t.scope) e E_e ∧
  VClosedProj L (termCell v.en.t.scope) e E_e

/-- A telescope `ctx : List (U32 × U32)` matches `Γ : Ctx L.ζ 0 0 k` in `(L, v, S_drop)`:
distinct placeholders `< v.next`, and each domain `ctx[i].2` reads as `Γ`'s `i`-th binder domain
under the prefix `ps.take i`. -/
inductive VTeles (L : LogicalWorld) (v : native.Verifier) (S_drop : U32 → Bool)
    (g : GenContextC) (K₀ : U32 → Prop) :
    (ctx : List (U32 × U32)) → Metalean.Ctx L.ζ 0 0 ctx.length → Prop where
  | nil : VTeles L v S_drop g K₀ List.nil .nil
  | snoc {ctx : List (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.length}
      {p dom : U32} {D : Expr L.ζ 0 ctx.length} :
      VTeles L v S_drop g K₀ ctx Γ →
      p ∉ ctx.map Prod.fst →
      p.val < v.next.val →
      VRead L v S_drop g K₀ (ctx.map Prod.fst) (by simpa using Γ) dom (by simpa using D) →
      VTeles L v S_drop g K₀ (ctx ++ [(p, dom)]) (by simpa [List.length_append] using Γ.snoc D)

theorem VRead.mono {L : LogicalWorld} {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {e : U32} {E_e : Expr L.ζ 0 ps.length}
    (h : VRead L v S_drop g K₀ ps Γ e E_e) (hext : VExt v w) :
    VRead L w S_drop g K₀ ps Γ e E_e := by
  obtain ⟨hnd, hlt, hav, hct, hstr, hden, hpt, hcp⟩ := h
  have hn : ∀ i x, termCell v.en.t.scope i = some x → termCell w.en.t.scope i = some x := hext.cells
  have hkn : (maskedNatFree w S_drop).known = (maskedNatFree v S_drop).known := by
    simp [maskedNatFree, Layered.Check.maskWorld, natFreeWorld, hext.knownEq]
  refine ⟨hnd, fun p hp => Nat.lt_of_lt_of_le (hlt p hp) hext.nextLe, fun i => avoids_vext hext (hav i),
    fun c hc => ?_, fun hs => ?_, ExprDenotes.mono_nodes hn hden, ExprProjTeleOK.mono_nodes hn hpt, hcp.mono hn⟩
  · obtain ⟨hf, hk⟩ := hct c (cTermNames_of_denotes hn hc hden)
    exact ⟨cfootprint_of_vext hf hext, hk⟩
  · have h1 := hstr (cTermHasStr_of_denotes hn hs hden)
    unfold Layered.Check.StringKnownClean at h1 ⊢
    rwa [hkn]

/-! ### Weakening and closing readings -/

private theorem exprDenotes_raw {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes levels ps hnd Ξ φ e t) : ∃ r, RawTermDenotes nodes e r := by
  induction h with
  | bound _ hc => exact ⟨_, .bound hc⟩
  | free hc _ => exact ⟨_, .free hc⟩
  | sort hc _ => exact ⟨_, .sort hc⟩
  | const hc _ _ _ _ => exact ⟨_, .const hc⟩
  | app hc _ _ ih1 ih2 =>
    obtain ⟨r1, h1⟩ := ih1; obtain ⟨r2, h2⟩ := ih2; exact ⟨_, .app hc h1 h2⟩
  | lam hc _ _ ih1 ih2 =>
    obtain ⟨r1, h1⟩ := ih1; obtain ⟨r2, h2⟩ := ih2; exact ⟨_, .lam hc h1 h2⟩
  | pi hc _ _ ih1 ih2 =>
    obtain ⟨r1, h1⟩ := ih1; obtain ⟨r2, h2⟩ := ih2; exact ⟨_, .pi hc h1 h2⟩
  | letE hc _ _ _ ih1 ih2 ih3 =>
    obtain ⟨r1, h1⟩ := ih1; obtain ⟨r2, h2⟩ := ih2; obtain ⟨r3, h3⟩ := ih3
    exact ⟨_, .letE hc h1 h2 h3⟩
  | natLit hc _ => exact ⟨_, .natLit hc⟩
  | strLit hc _ => exact ⟨_, .strLit hc⟩
  | proj hc _ _ _ _ _ _ _ _ _ _ ih => obtain ⟨r, hr⟩ := ih; exact ⟨_, .proj hc hr⟩

theorem VRead.inNodes {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {e : U32} {E_e : Expr L.ζ 0 ps.length}
    (hstore : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (h : VRead L v S_drop g K₀ ps Γ e E_e) : e.val < termLen v.en.t.scope := by
  obtain ⟨r, hr⟩ := exprDenotes_raw h.2.2.2.2.2.1
  exact Layered.Check.rawTermDenotes_lt hstore.terms.store hr

private theorem exprDenotes_noFree_of_none {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes levels ps hnd Ξ φ e t) :
    (∀ fv, φ fv = none) → ∀ idx, ¬ Layered.Check.CTermFrees (fun x => nodes x.val) e idx := by
  induction h with
  | bound _ hc =>
    intro _ idx hf; cases hf <;> simp [hc] at *
  | free hc hv =>
    intro hnone; rw [hnone] at hv; cases hv
  | sort hc _ | const hc _ _ _ _ | natLit hc _ | strLit hc _ =>
    intro _ idx hf; cases hf <;> simp [hc] at *
  | app hc _ _ ih1 ih2 =>
    intro hnone idx hf
    cases hf with
    | appL hc' hf => rw [hc] at hc'; cases hc'; exact ih1 hnone idx hf
    | appR hc' hf => rw [hc] at hc'; cases hc'; exact ih2 hnone idx hf
    | _ => simp [hc] at *
  | lam hc _ _ ih1 ih2 =>
    intro hnone idx hf
    cases hf with
    | lamDom hc' hf => rw [hc] at hc'; cases hc'; exact ih1 hnone idx hf
    | lamBody hc' hf =>
      rw [hc] at hc'; cases hc'
      exact ih2 (fun fv => by simp only [liftFree, hnone, Option.map_none]) idx hf
    | _ => simp [hc] at *
  | pi hc _ _ ih1 ih2 =>
    intro hnone idx hf
    cases hf with
    | piDom hc' hf => rw [hc] at hc'; cases hc'; exact ih1 hnone idx hf
    | piBody hc' hf =>
      rw [hc] at hc'; cases hc'
      exact ih2 (fun fv => by simp only [liftFree, hnone, Option.map_none]) idx hf
    | _ => simp [hc] at *
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro hnone idx hf
    cases hf with
    | letTy hc' hf => rw [hc] at hc'; cases hc'; exact ih1 hnone idx hf
    | letVal hc' hf => rw [hc] at hc'; cases hc'; exact ih2 hnone idx hf
    | letBody hc' hf =>
      rw [hc] at hc'; cases hc'
      exact ih3 (fun fv => by simp only [liftFree, hnone, Option.map_none]) idx hf
    | _ => simp [hc] at *
  | proj hc _ _ _ _ _ _ _ _ _ _ ih =>
    intro hnone idx hf
    cases hf with
    | projRecv hc' hf => rw [hc] at hc'; cases hc'; exact ih hnone idx hf
    | _ => simp [hc] at *

/-- Any handle backed by `VRead` lies strictly within `termLen v.en.t.scope`. -/
theorem VRead.lt {L : LogicalWorld} {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {e : U32} {E_e : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (h : VRead L v S_drop g K₀ ps Γ e E_e) :
    e.val < termLen v.en.t.scope := by
  obtain ⟨r, hr⟩ := exprDenotes_raw h.2.2.2.2.2.1
  exact Layered.Check.rawTermDenotes_lt hst.storeOK.terms.store hr

/-- A closed `VRead` (at `ps = []`) directly supplies `CleanTerm` on `maskedNatFree`. -/
theorem VRead.cleanTerm_nil {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {e : U32} {E_e : Expr L.ζ 0 0}
    (h : VRead L v S_drop g K₀ List.nil .nil e E_e) :
    Layered.Check.CleanTerm (maskedNatFree v S_drop) S_drop (fun _ => False) e := by
  obtain ⟨-, -, -, hct, hstr, hden, -, -⟩ := h
  refine ⟨fun c hc => (hct c hc).2, fun idx hf => ?_, fun hs => hstr hs⟩
  exact False.elim (exprDenotes_noFree_of_none hden (fun _ => rfl) idx hf)


private theorem localTeleOfCtx_letSubst {ζ : Sigs} {ℓ : Nat} :
    ∀ {k : Nat} (Γ : Metalean.Ctx ζ ℓ 0 k), (localTeleOfCtx Γ).letSubst = Subst.id
  | 0, .nil => funext fun v => v.elim0
  | _ + 1, .snoc Γ _ => by
    simp only [localTeleOfCtx, LocalContext.letSubst, localTeleOfCtx_letSubst Γ, Subst.lift_id]

private theorem localTeleOfCtx_toCtx {ζ : Sigs} {ℓ : Nat} :
    ∀ {k : Nat} (Γ : Metalean.Ctx ζ ℓ 0 k), (localTeleOfCtx Γ).toCtx = Γ
  | 0, .nil => rfl
  | _ + 1, .snoc Γ _ => by
    simp only [localTeleOfCtx, LocalContext.toCtx, localTeleOfCtx_letSubst, Expr.subst_id, localTeleOfCtx_toCtx Γ]

private theorem placeholderMap_none_of_not_mem :
    ∀ {ps : List U32} {p : U32}, p ∉ ps → placeholderMap ps p = none
  | [], _, _ => rfl
  | a :: ps, p, h => by
    have hne : p ≠ a := fun heq => h (heq ▸ List.mem_cons_self)
    have hmem : p ∉ ps := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [placeholderMap, hne, placeholderMap_none_of_not_mem hmem]

private theorem placeholderMap_append {p : U32} :
    ∀ {ps : List U32} {q : U32} {v : Var ps.length}, placeholderMap ps q = some v →
      placeholderMap (ps ++ [p]) q = some ⟨v.val, by simp⟩
  | [], _, _, h => by simp [placeholderMap] at h
  | a :: ps, q, v, h => by
    change placeholderMap (a :: (ps ++ [p])) q = _
    unfold placeholderMap at h ⊢
    by_cases hq : q = a
    · subst hq
      simp only [↓reduceIte, Option.some.injEq] at h ⊢
      subst h; rfl
    · simp only [hq, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [placeholderMap_append hw]; rfl

private theorem placeholderMap_append_last {p : U32} :
    ∀ {ps : List U32}, p ∉ ps →
      placeholderMap (ps ++ [p]) p = some ⟨ps.length, by simp⟩
  | [], _ => by simp [placeholderMap]
  | a :: ps, h => by
    have hne : p ≠ a := fun heq => h (heq ▸ List.mem_cons_self)
    have hmem : p ∉ ps := fun hm => h (List.mem_cons_of_mem _ hm)
    change placeholderMap (a :: (ps ++ [p])) p = _
    simp only [placeholderMap, hne, ↓reduceIte, placeholderMap_append_last hmem, Option.map_some]
    rfl

private theorem placeholderMap_append_eq_extend {ps : List U32} {p : U32} (hfresh : p ∉ ps) :
    ∀ fv, (placeholderMap (ps ++ [p]) fv).map (fun v => (⟨v.val, by have := v.isLt; simp at this; omega⟩ : Var (ps.length + 1))) =
      Layered.Check.extendFreeStack (placeholderMap ps) ([p] : List U32) fv := by
  intro fv
  by_cases hfp : fv = p
  · subst hfp
    rw [placeholderMap_append_last hfresh]
    simp only [Option.map_some, Layered.Check.extendFreeStack, Layered.Check.extendFree, ↓reduceIte]
    rfl
  · cases h : placeholderMap ps fv with
    | none =>
      have hnone : placeholderMap (ps ++ [p]) fv = none := by
        clear hfresh
        induction ps with
        | nil => simp [placeholderMap, hfp]
        | cons a ps ih =>
          change placeholderMap (a :: (ps ++ [p])) fv = none
          unfold placeholderMap at h ⊢
          by_cases hfa : fv = a
          · simp [hfa] at h
          · simp only [hfa, ↓reduceIte, Option.map_eq_none_iff] at h ⊢
            exact ih h
      simp only [hnone, Option.map_none, Layered.Check.extendFreeStack, Layered.Check.extendFree,
        hfp, ↓reduceIte, liftFree, h]
    | some v =>
      rw [placeholderMap_append h]
      simp only [Option.map_some, Layered.Check.extendFreeStack, Layered.Check.extendFree,
        hfp, ↓reduceIte, liftFree, h]
      rfl

private theorem rename_succ_heq {ζ : Sigs} {ℓ n m : Nat} (hm : n + 1 = m) (e : Expr ζ ℓ n) :
    HEq (e.rename (fun v : Fin n => (⟨v.val, by omega⟩ : Fin m))) e.wk := by
  subst hm
  apply heq_of_eq
  simp only [Expr.wk, Expr.wkFrom]
  congr 1
  funext v
  exact Fin.ext (by simp [Ren.wkFrom, Fin.castSucc])

private theorem rename_closedTyped_vclosedProj
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {n₂ m₂ : Nat} {Ξ₂ : Leap.EndStatement.LocalContext L.ζ 0 n₂ m₂} {φ₂ : U32 → Option (Var n₂)}
    {e : U32} {E₀ T : Expr L.ζ 0 0} {r : RawTerm}
    (hd₀ : ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil .nil (fun _ => none) e E₀)
    (hp₀ : ExprProjTeleOK L.E L.B nodes e E₀)
    (ht₀ : L.E[.nil] ⊢ E₀ : T)
    (hr : RawTermDenotes nodes e r) :
    ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil Ξ₂ φ₂ e (E₀.rename (Fin.elim0 : Ren 0 n₂)) ∧
    ExprProjTeleOK L.E L.B nodes e (E₀.rename (Fin.elim0 : Ren 0 n₂)) := by
  have hmb₀ : r.maxBound ≤ 0 := Layered.Check.exprDenotes_maxBound_le hd₀ hr
  have he : (Fin.elim0 : Subst L.ζ 0 0 0) = Subst.id := funext fun (v : Fin 0) => v.elim0
  exact Layered.Check.exprDenotes_rename_ctx hd₀ hp₀ Ξ₂ φ₂ (Fin.elim0 : Ren 0 n₂) Fin.elim0 0 r hr hmb₀
    (Nat.zero_le _) (Nat.zero_le _)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ hv => by cases hv)
    (fun (v : Fin 0) => v.elim0)
    (fun (v : Fin 0) => v.elim0)
    .nil
    ⟨T, by simpa [LocalContext.toCtx, LocalContext.letSubst, he, Expr.subst_id] using ht₀⟩

start_proof exprDenotes_rename_vclosedProj
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {psL : List U32} {hndL : psL.Nodup}
    {n₁ m₁ : Nat} {Ξ₁ : Leap.EndStatement.LocalContext L.ζ psL.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
    {e : U32} {E_e : Expr L.ζ psL.length n₁}
    (hden : ExprDenotes L.E .all L.B nodes L.srcLevels psL hndL Ξ₁ φ₁ e E_e) :
    ∀ (hpsL : psL = List.nil) {n₂ m₂ : Nat} {Ξ₂ : Leap.EndStatement.LocalContext L.ζ 0 n₂ m₂} {φ₂ : U32 → Option (Var n₂)}
      {ρ : Ren n₁ n₂} {d : Nat} {r : RawTerm},
      ExprProjTeleOK L.E L.B nodes e E_e →
      VClosedProj L nodes e (hpsL ▸ E_e) →
      RawTermDenotes nodes e r → r.maxBound ≤ d → (hd₁ : d ≤ n₁) → (hd₂ : d ≤ n₂) →
      (∀ i (hi : i < d), ρ ⟨n₁ - 1 - i, by omega⟩ = ⟨n₂ - 1 - i, by omega⟩) →
      (∀ fv v, φ₁ fv = some v → φ₂ fv = some (ρ v)) →
      ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil Ξ₂ φ₂ e ((hpsL ▸ E_e).rename ρ) ∧
      ExprProjTeleOK L.E L.B nodes e ((hpsL ▸ E_e).rename ρ) := by
  induction hden
  case bound n₁ _ _ _ _ idx hlt hc =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ hr hmb hd₁ hd₂ hρb _
    obtain rfl := Layered.Check.rawTermDenotes_bound_inv hc hr
    have hi : idx.val < d := hmb
    have hren : (@Expr.var L.ζ 0 n₁ ⟨n₁ - 1 - idx.val, by omega⟩).rename ρ =
        .var ⟨n₂ - 1 - idx.val, by omega⟩ := by
      rw [← Expr.subst_vars, Expr.subst_var]
      exact congrArg Expr.var (hρb idx.val hi)
    rw [hren]
    exact ⟨.bound (Nat.lt_of_lt_of_le hi hd₂) hc, .bound hc⟩
  case free hc hv =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ hφ
    exact ⟨.free hc (hφ _ _ hv), .free hc⟩
  case sort hc hl =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ _
    exact ⟨.sort hc hl, .sort hc⟩
  case const hc hres hco hl hd =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.const hc hres hco hl hd, .const hc⟩
  case natLit hc hl =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.natLit hc hl, .natLit hc⟩
  case strLit hc hl =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.strLit hc hl, .strLit hc⟩
  case app n₁ _ _ _ _ _ _ _ _ hc _ _ ih1 ih2 =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r hpt hcp hr hmb hd₁ hd₂ hρb hφ
    cases hcp with
    | closedTyped hE hd₀ hp₀ ht₀ =>
      rw [hE, Expr.rename_rename]
      have hEq : ρ.comp (Fin.elim0 : Ren 0 n₁) = (Fin.elim0 : Ren 0 n₂) :=
        funext fun (v : Fin 0) => v.elim0
      rw [hEq]
      exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
    | app hc' hcf hca =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hc3 pf pa =>
        rw [hc] at hc3; cases hc3
        cases hr with
        | app hc'' rf ra =>
          rw [hc] at hc''; cases hc''
          simp only [RawTerm.maxBound, Nat.max_le] at hmb
          obtain ⟨df, pf'⟩ := ih1 rfl pf hcf rf hmb.1 hd₁ hd₂ hρb hφ
          obtain ⟨da, pa'⟩ := ih2 rfl pa hca ra hmb.2 hd₁ hd₂ hρb hφ
          exact ⟨.app hc df da, .app hc pf' pa'⟩
        | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
      | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  case' proj hc _ _ _ _ _ _ _ _ _ _ _ =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ hcp hr _ _ _ _ _
    revert hc Ξ₂ hcp hr
  case' letE n₁ _ _ φ₁ _ _ _ _ _ _ _ hc _ _ _ ih1 ih2 ih3 =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r hpt hcp hr hmb hd₁ hd₂ hρb hφ
    revert hc Ξ₂ hcp hr hpt hmb hρb hφ
  case' pi n₁ _ _ φ₁ _ _ _ _ _ hc _ _ ih1 ih2 =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r hpt hcp hr hmb hd₁ hd₂ hρb hφ
    revert hc Ξ₂ hcp hr hpt hmb hρb hφ
  case' lam n₁ _ _ φ₁ _ _ _ _ _ hc _ _ ih1 ih2 =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r hpt hcp hr hmb hd₁ hd₂ hρb hφ
    revert hc Ξ₂ hcp hr hpt hmb hρb hφ

resume_proof exprDenotes_rename_vclosedProj := by
  cases hcp with
  | closedTyped hE hd₀ hp₀ ht₀ =>
    rw [hE, Expr.rename_rename]
    have hEq : ρ.comp (Fin.elim0 : Ren 0 n₁) = (Fin.elim0 : Ren 0 n₂) :=
      funext fun (v : Fin 0) => v.elim0
    rw [hEq]
    exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
  | lam hc' hcd hcb =>
    rw [hc] at hc'; cases hc'
    cases hpt with
    | lam hc3 pt pb =>
      rw [hc] at hc3; cases hc3
      cases hr with
      | lam hc'' rt rb =>
        rw [hc] at hc''; cases hc''
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        obtain ⟨dt, pt'⟩ := ih1 rfl pt hcd rt hmb.1 hd₁ hd₂ hρb hφ
        have hρb' : ∀ i (_ : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
          intro i hi
          cases i with
          | zero => simp [Ren.lift, Fin.last]
          | succ j =>
            have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, Ren.lift_castSucc, hρb j (by omega)]
            exact Fin.ext (by dsimp; omega)
        have hφ' : ∀ fv u0, liftFree φ₁ fv = some u0 → liftFree φ₂ fv = some (ρ.lift u0) := by
          intro fv u0 hu0
          simp only [liftFree, Option.map_eq_some_iff] at hu0 ⊢
          obtain ⟨v₀, hv₀, rfl⟩ := hu0
          exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
        obtain ⟨db, pb'⟩ := ih2 rfl (Ξ₂ := Ξ₂.snocVar _) pb hcb rb (by omega) (by omega) (by omega) hρb' hφ'
        exact ⟨.lam hc dt db, .lam hc pt' pb'⟩
      | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *

resume_proof exprDenotes_rename_vclosedProj := by
  cases hcp with
  | closedTyped hE hd₀ hp₀ ht₀ =>
    rw [hE, Expr.rename_rename]
    have hEq : ρ.comp (Fin.elim0 : Ren 0 n₁) = (Fin.elim0 : Ren 0 n₂) :=
      funext fun (v : Fin 0) => v.elim0
    rw [hEq]
    exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
  | pi hc' hcd hcb =>
    rw [hc] at hc'; cases hc'
    cases hpt with
    | pi hc3 pt pb =>
      rw [hc] at hc3; cases hc3
      cases hr with
      | pi hc'' rt rb =>
        rw [hc] at hc''; cases hc''
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        obtain ⟨dt, pt'⟩ := ih1 rfl pt hcd rt hmb.1 hd₁ hd₂ hρb hφ
        have hρb' : ∀ i (_ : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
          intro i hi
          cases i with
          | zero => simp [Ren.lift, Fin.last]
          | succ j =>
            have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, Ren.lift_castSucc, hρb j (by omega)]
            exact Fin.ext (by dsimp; omega)
        have hφ' : ∀ fv u0, liftFree φ₁ fv = some u0 → liftFree φ₂ fv = some (ρ.lift u0) := by
          intro fv u0 hu0
          simp only [liftFree, Option.map_eq_some_iff] at hu0 ⊢
          obtain ⟨v₀, hv₀, rfl⟩ := hu0
          exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
        obtain ⟨db, pb'⟩ := ih2 rfl (Ξ₂ := Ξ₂.snocVar _) pb hcb rb (by omega) (by omega) (by omega) hρb' hφ'
        exact ⟨.pi hc dt db, .pi hc pt' pb'⟩
      | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *

resume_proof exprDenotes_rename_vclosedProj := by
  cases hcp with
  | closedTyped hE hd₀ hp₀ ht₀ =>
    rw [hE, Expr.rename_rename]
    have hEq : ρ.comp (Fin.elim0 : Ren 0 n₁) = (Fin.elim0 : Ren 0 n₂) :=
      funext fun (v : Fin 0) => v.elim0
    rw [hEq]
    exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
  | letE hc' hct hcv hcb =>
    rw [hc] at hc'; cases hc'
    cases hpt with
    | letE hc3 pt pv pb =>
      rw [hc] at hc3; cases hc3
      cases hr with
      | letE hc'' rt rv rb =>
        rw [hc] at hc''; cases hc''
        simp only [RawTerm.maxBound, Nat.max_le] at hmb
        obtain ⟨dt, pt'⟩ := ih1 rfl pt hct rt hmb.1 hd₁ hd₂ hρb hφ
        obtain ⟨dv, pv'⟩ := ih2 rfl pv hcv rv hmb.2.1 hd₁ hd₂ hρb hφ
        have hρb' : ∀ i (_ : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
          intro i hi
          cases i with
          | zero => simp [Ren.lift, Fin.last]
          | succ j =>
            have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [h1, Ren.lift_castSucc, hρb j (by omega)]
            exact Fin.ext (by dsimp; omega)
        have hφ' : ∀ fv u0, liftFree φ₁ fv = some u0 → liftFree φ₂ fv = some (ρ.lift u0) := by
          intro fv u0 hu0
          simp only [liftFree, Option.map_eq_some_iff] at hu0 ⊢
          obtain ⟨v₀, hv₀, rfl⟩ := hu0
          exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
        obtain ⟨db, pb'⟩ := ih3 rfl (Ξ₂ := Ξ₂.snocLet _ _) pb hcb rb (by omega) (by omega) (by omega) hρb' hφ'
        exact ⟨.letE hc dt dv db, .letE hc pt' pv' pb'⟩
      | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *

finish_proof exprDenotes_rename_vclosedProj := by
  cases hcp with
  | closedTyped hE hd₀ hp₀ ht₀ =>
    rw [hE, Expr.rename_rename]
    have hEq : ρ.comp (Fin.elim0 : Ren 0 _) = (Fin.elim0 : Ren 0 n₂) :=
      funext fun (v : Fin 0) => v.elim0
    rw [hEq]
    exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
  | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *

private theorem VRead.wk_heq {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p : U32}
    {e : U32} {E_e : Expr L.ζ 0 ps.length}
    (h : VRead L v S_drop g K₀ ps Γ e E_e) (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    {Γ' : Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length} {E' : Expr L.ζ 0 (ps ++ [p]).length}
    (hE' : HEq E' E_e.wk) :
    VRead L v S_drop g K₀ (ps ++ [p]) Γ' e E' := by
  obtain ⟨hnd, hlt, hav, hct, hstr, hden, hpt, hcp⟩ := h
  obtain ⟨r, hr⟩ := exprDenotes_raw hden
  have hmb : r.maxBound ≤ 0 :=
    Layered.Check.maxBound_le_of_avoids (W := natFreeWorld v.en.t v.en.env v.en.known) (fun _ => rfl) hr (fun i _ => hav i)
  have hm : ps.length + 1 = (ps ++ [p]).length := by simp
  obtain rfl : E' = E_e.rename (fun v => ⟨v.val, by omega⟩) :=
    eq_of_heq (hE'.trans (rename_succ_heq hm E_e).symm)
  refine ⟨?_, fun q hq => ?_, hav, hct, hstr, ?_⟩
  · simp only [List.nodup_append, hnd, List.nodup_singleton, true_and]
    simp only [List.mem_singleton]
    exact fun a ha b hb => hb ▸ fun h => hfresh (h ▸ ha)
  · simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hlt q hq
    · exact hp
  obtain ⟨hden', hpt'⟩ := exprDenotes_rename_vclosedProj hden rfl hpt hcp hr hmb
    (Nat.zero_le _) (Nat.zero_le _)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ hv => placeholderMap_append hv)
  exact ⟨hden', hpt', hcp.rename _⟩

theorem VRead.wk {L : LogicalWorld} {v : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p : U32}
    {D : Expr L.ζ 0 ps.length} {e : U32} {E_e : Expr L.ζ 0 ps.length}
    (h : VRead L v S_drop g K₀ ps Γ e E_e) (hfresh : p ∉ ps) (hp : p.val < v.next.val) :
    VRead L v S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc D) e
      (by simpa [List.length_append] using E_e.wk) :=
  VRead.wk_heq h hfresh hp (cast_heq _ _)

theorem VTeles.mono {L : LogicalWorld} {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ctx : List (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.length}
    (h : VTeles L v S_drop g K₀ ctx Γ) (hext : VExt v w) :
    VTeles L w S_drop g K₀ ctx Γ := by
  induction h with
  | nil => exact .nil
  | snoc _ hp hlt hd ih => exact .snoc ih hp (Nat.lt_of_lt_of_le hlt hext.nextLe) (hd.mono hext)

/-! ### Helpers for closing a placeholder (`RawTerm.close`) -/

private theorem raw_noFree_of_denotes_none {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {t : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ e t) :
    ∀ {r : RawTerm}, (∀ fv, φ fv = none) → RawTermDenotes nodes e r →
      ∀ (p : U32) (d : Nat), r.close p d = r := by
  induction hd with
  | bound _ hc =>
    intro r _ hr p d
    cases hr with | bound hc' => rfl | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | free hc hv =>
    intro r hnone; rw [hnone] at hv; cases hv
  | sort hc _ =>
    intro r _ hr p d
    cases hr with | sort _ => rfl | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | const hc _ _ _ _ =>
    intro r _ hr p d
    cases hr with | const _ => rfl | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | natLit hc _ =>
    intro r _ hr p d
    cases hr with | natLit _ => rfl | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | strLit hc _ =>
    intro r _ hr p d
    cases hr with | strLit _ => rfl | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | app hc _ _ ih1 ih2 =>
    intro r hnone hr p d
    cases hr with
    | app hc' hf ha =>
      rw [hc] at hc'; cases hc'
      simp [RawTerm.close, ih1 hnone hf p d, ih2 hnone ha p d]
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | lam hc _ _ ih1 ih2 =>
    intro r hnone hr p d
    cases hr with
    | lam hc' ht hb =>
      rw [hc] at hc'; cases hc'
      simp [RawTerm.close, ih1 hnone ht p d,
        ih2 (fun fv => by simp only [liftFree, hnone, Option.map_none]) hb p (d + 1)]
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | pi hc _ _ ih1 ih2 =>
    intro r hnone hr p d
    cases hr with
    | pi hc' ht hb =>
      rw [hc] at hc'; cases hc'
      simp [RawTerm.close, ih1 hnone ht p d,
        ih2 (fun fv => by simp only [liftFree, hnone, Option.map_none]) hb p (d + 1)]
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro r hnone hr p d
    cases hr with
    | letE hc' ht hv hb =>
      rw [hc] at hc'; cases hc'
      simp [RawTerm.close, ih1 hnone ht p d, ih2 hnone hv p d,
        ih3 (fun fv => by simp only [liftFree, hnone, Option.map_none]) hb p (d + 1)]
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | proj hc _ _ _ _ _ _ _ _ _ _ ih =>
    intro r hnone hr p d
    cases hr with
    | proj hc' hs =>
      rw [hc] at hc'; cases hc'
      simp [RawTerm.close, ih hnone hs p d]
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *

private theorem rawDenotes_inv_bound {nodes e idx} (h : RawTermDenotes nodes e (.bound idx)) :
    ∃ j : U32, nodes e.val = some (.Bound j) ∧ j.val = idx := by
  generalize hq : RawTerm.bound idx = r at h
  cases h with | bound hc => cases hq; exact ⟨_, hc, rfl⟩ | _ => cases hq

private theorem rawDenotes_inv_free {nodes e p} (h : RawTermDenotes nodes e (.free p)) :
    nodes e.val = some (.Free p) := by
  generalize hq : RawTerm.free p = r at h
  cases h with | free hc => cases hq; exact hc | _ => cases hq

private theorem rawDenotes_inv_sort {nodes e l} (h : RawTermDenotes nodes e (.sort l)) :
    nodes e.val = some (.Sort l) := by
  generalize hq : RawTerm.sort l = r at h
  cases h with | sort hc => cases hq; exact hc | _ => cases hq

private theorem rawDenotes_inv_const {nodes e n ls} (h : RawTermDenotes nodes e (.const n ls)) :
    ∃ us, nodes e.val = some (.Const n us) ∧ UniverseArgs.toList us = ls := by
  generalize hq : RawTerm.const n ls = r at h
  cases h with | const hc => cases hq; exact ⟨_, hc, rfl⟩ | _ => cases hq

private theorem rawDenotes_inv_natLit {nodes e k} (h : RawTermDenotes nodes e (.natLit k)) :
    ∃ b : BigUint, nodes e.val = some (.Nat b) ∧ b.val = k := by
  generalize hq : RawTerm.natLit k = r at h
  cases h with | natLit hc => cases hq; exact ⟨_, hc, rfl⟩ | _ => cases hq

private theorem rawDenotes_inv_strLit {nodes e s} (h : RawTermDenotes nodes e (.strLit s)) :
    nodes e.val = some (.Str s) := by
  generalize hq : RawTerm.strLit s = r at h
  cases h with | strLit hc => cases hq; exact hc | _ => cases hq

private theorem rawDenotes_inv_app {nodes e rf ra} (h : RawTermDenotes nodes e (.app rf ra)) :
    ∃ f a, nodes e.val = some (.App f a) ∧ RawTermDenotes nodes f rf ∧ RawTermDenotes nodes a ra := by
  generalize hq : RawTerm.app rf ra = r at h
  cases h with | app hc hf ha => cases hq; exact ⟨_, _, hc, hf, ha⟩ | _ => cases hq

private theorem rawDenotes_inv_lam {nodes e rd rb} (h : RawTermDenotes nodes e (.lam rd rb)) :
    ∃ d b, nodes e.val = some (.Lam d b) ∧ RawTermDenotes nodes d rd ∧ RawTermDenotes nodes b rb := by
  generalize hq : RawTerm.lam rd rb = r at h
  cases h with | lam hc hd hb => cases hq; exact ⟨_, _, hc, hd, hb⟩ | _ => cases hq

private theorem rawDenotes_inv_pi {nodes e rd rb} (h : RawTermDenotes nodes e (.pi rd rb)) :
    ∃ d b, nodes e.val = some (.Pi d b) ∧ RawTermDenotes nodes d rd ∧ RawTermDenotes nodes b rb := by
  generalize hq : RawTerm.pi rd rb = r at h
  cases h with | pi hc hd hb => cases hq; exact ⟨_, _, hc, hd, hb⟩ | _ => cases hq

private theorem rawDenotes_inv_letE {nodes e rt rv rb} (h : RawTermDenotes nodes e (.letE rt rv rb)) :
    ∃ t v b, nodes e.val = some (.Let t v b) ∧ RawTermDenotes nodes t rt ∧ RawTermDenotes nodes v rv ∧ RawTermDenotes nodes b rb := by
  generalize hq : RawTerm.letE rt rv rb = r at h
  cases h with | letE hc ht hv hb => cases hq; exact ⟨_, _, _, hc, ht, hv, hb⟩ | _ => cases hq

private theorem rawDenotes_inv_proj {nodes e n idx rs} (h : RawTermDenotes nodes e (.proj n idx rs)) :
    ∃ s, nodes e.val = some (.Proj n idx s) ∧ RawTermDenotes nodes s rs := by
  generalize hq : RawTerm.proj n idx rs = r at h
  cases h with | proj hc hs => cases hq; exact ⟨_, hc, hs⟩ | _ => cases hq

private theorem exprDenotes_of_raw_eq_den {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {t : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ e t) :
    ∀ {r : RawTerm} {e' : U32}, RawTermDenotes nodes e r → RawTermDenotes nodes e' r →
      ExprDenotes E K B nodes levels ps hnd Ξ φ e' t := by
  induction hd with
  | bound hlt hc =>
    intro r e' hr hr'
    cases hr with
    | bound hc1 =>
      rw [hc] at hc1; cases hc1
      obtain ⟨j, hc2, hj⟩ := rawDenotes_inv_bound hr'
      have hjEq : j = _ := UScalar.eq_of_val_eq hj
      subst hjEq
      exact .bound hlt hc2
    | _ => simp [hc] at *
  | free hc hv =>
    intro r e' hr hr'
    cases hr with
    | free hc1 =>
      rw [hc] at hc1; cases hc1
      exact .free (rawDenotes_inv_free hr') hv
    | _ => simp [hc] at *
  | sort hc hl =>
    intro r e' hr hr'
    cases hr with
    | sort hc1 =>
      rw [hc] at hc1; cases hc1
      exact .sort (rawDenotes_inv_sort hr') hl
    | _ => simp [hc] at *
  | const hc hres hco hl hden =>
    intro r e' hr hr'
    cases hr with
    | const hc1 =>
      rw [hc] at hc1; cases hc1
      obtain ⟨us2, hc2, hEq⟩ := rawDenotes_inv_const hr'
      exact .const hc2 hres hco (hEq ▸ hl) hden
    | _ => simp [hc] at *
  | natLit hc hl =>
    intro r e' hr hr'
    cases hr with
    | natLit hc1 =>
      rw [hc] at hc1; cases hc1
      obtain ⟨b2, hc2, hb⟩ := rawDenotes_inv_natLit hr'
      exact .natLit hc2 (hb ▸ hl)
    | _ => simp [hc] at *
  | strLit hc hl =>
    intro r e' hr hr'
    cases hr with
    | strLit hc1 =>
      rw [hc] at hc1; cases hc1
      exact .strLit (rawDenotes_inv_strLit hr') hl
    | _ => simp [hc] at *
  | app hc _ _ ih1 ih2 =>
    intro r e' hr hr'
    cases hr with
    | app hc1 rf ra =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rf', ra'⟩ := rawDenotes_inv_app hr'
      exact .app hc2 (ih1 rf rf') (ih2 ra ra')
    | _ => simp [hc] at *
  | lam hc _ _ ih1 ih2 =>
    intro r e' hr hr'
    cases hr with
    | lam hc1 rt rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rt', rb'⟩ := rawDenotes_inv_lam hr'
      exact .lam hc2 (ih1 rt rt') (ih2 rb rb')
    | _ => simp [hc] at *
  | pi hc _ _ ih1 ih2 =>
    intro r e' hr hr'
    cases hr with
    | pi hc1 rt rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rt', rb'⟩ := rawDenotes_inv_pi hr'
      exact .pi hc2 (ih1 rt rt') (ih2 rb rb')
    | _ => simp [hc] at *
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro r e' hr hr'
    cases hr with
    | letE hc1 rt rv rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, _, hc2, rt', rv', rb'⟩ := rawDenotes_inv_letE hr'
      exact .letE hc2 (ih1 rt rt') (ih2 rv rv') (ih3 rb rb')
    | _ => simp [hc] at *
  | proj hc hres hco hkind hctor hl htele _ hinst hty hproj ih =>
    intro r e' hr hr'
    cases hr with
    | proj hc1 rs =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, hc2, rs'⟩ := rawDenotes_inv_proj hr'
      exact .proj hc2 hres hco hkind hctor hl htele (ih rs rs') hinst hty hproj
    | _ => simp [hc] at *

private theorem exprProjTeleOK_of_raw_eq {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {ℓ n : Nat} {e : U32} {t : Expr ζ ℓ n}
    (hp : ExprProjTeleOK E B nodes e t) :
    ∀ {r : RawTerm} {e' : U32}, RawTermDenotes nodes e r → RawTermDenotes nodes e' r →
      ExprProjTeleOK E B nodes e' t := by
  induction hp with
  | bound hc =>
    intro r e' hr hr'
    cases hr with
    | bound hc1 =>
      rw [hc] at hc1; cases hc1
      obtain ⟨j, hc2, hj⟩ := rawDenotes_inv_bound hr'
      have hjEq : j = _ := UScalar.eq_of_val_eq hj
      subst hjEq; exact .bound hc2
    | _ => simp [hc] at *
  | free hc =>
    intro r e' hr hr'
    cases hr with | free hc1 => rw [hc] at hc1; cases hc1; exact .free (rawDenotes_inv_free hr') | _ => simp [hc] at *
  | sort hc =>
    intro r e' hr hr'
    cases hr with | sort hc1 => rw [hc] at hc1; cases hc1; exact .sort (rawDenotes_inv_sort hr') | _ => simp [hc] at *
  | const hc =>
    intro r e' hr hr'
    cases hr with
    | const hc1 =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, hc2, _⟩ := rawDenotes_inv_const hr'; exact .const hc2
    | _ => simp [hc] at *
  | natLit hc =>
    intro r e' hr hr'
    cases hr with
    | natLit hc1 =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, hc2, _⟩ := rawDenotes_inv_natLit hr'; exact .natLit hc2
    | _ => simp [hc] at *
  | strLit hc =>
    intro r e' hr hr'
    cases hr with | strLit hc1 => rw [hc] at hc1; cases hc1; exact .strLit (rawDenotes_inv_strLit hr') | _ => simp [hc] at *
  | app hc _ _ ih1 ih2 =>
    intro r e' hr hr'
    cases hr with
    | app hc1 rf ra =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rf', ra'⟩ := rawDenotes_inv_app hr'
      exact .app hc2 (ih1 rf rf') (ih2 ra ra')
    | _ => simp [hc] at *
  | lam hc _ _ ih1 ih2 =>
    intro r e' hr hr'
    cases hr with
    | lam hc1 rt rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rt', rb'⟩ := rawDenotes_inv_lam hr'
      exact .lam hc2 (ih1 rt rt') (ih2 rb rb')
    | _ => simp [hc] at *
  | pi hc _ _ ih1 ih2 =>
    intro r e' hr hr'
    cases hr with
    | pi hc1 rt rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rt', rb'⟩ := rawDenotes_inv_pi hr'
      exact .pi hc2 (ih1 rt rt') (ih2 rb rb')
    | _ => simp [hc] at *
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro r e' hr hr'
    cases hr with
    | letE hc1 rt rv rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, _, hc2, rt', rv', rb'⟩ := rawDenotes_inv_letE hr'
      exact .letE hc2 (ih1 rt rt') (ih2 rv rv') (ih3 rb rb')
    | _ => simp [hc] at *
  | proj hc h1 h2 h3 h4 h5 h6 _ h7 ih =>
    intro r e' hr hr'
    cases hr with
    | proj hc1 rs =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, hc2, rs'⟩ := rawDenotes_inv_proj hr'
      exact .proj hc2 h1 h2 h3 h4 h5 h6 (ih rs rs') h7
    | _ => simp [hc] at *

private theorem exprDenotes_of_raw_eq {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {t : Expr ζ ps.length n}
    (hd : ExprDenotes E K B nodes levels ps hnd Ξ φ e t)
    {r : RawTerm} {e' : U32} (hp : ExprProjTeleOK E B nodes e t)
    (hr : RawTermDenotes nodes e r) (hr' : RawTermDenotes nodes e' r) :
    ExprDenotes E K B nodes levels ps hnd Ξ φ e' t ∧ ExprProjTeleOK E B nodes e' t :=
  ⟨exprDenotes_of_raw_eq_den hd hr hr', exprProjTeleOK_of_raw_eq hp hr hr'⟩

private theorem vClosedProj_close {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {k : Nat} {e : U32} {E_e : Expr L.ζ 0 k}
    (hcp : VClosedProj L nodes e E_e) :
    ∀ {r : RawTerm} {e' : U32} (p : U32) (d : Nat),
      RawTermDenotes nodes e r → RawTermDenotes nodes e' (r.close p d) →
      VClosedProj L nodes e' E_e := by
  induction hcp with
  | closedTyped hEq hd₀ hp₀ ht₀ =>
    intro r e' p d hr hr'
    rw [raw_noFree_of_denotes_none hd₀ (fun _ => rfl) hr p d] at hr'
    obtain ⟨hd', hp'⟩ := exprDenotes_of_raw_eq hd₀ hp₀ hr hr'
    exact .closedTyped hEq hd' hp' ht₀
  | bound hc =>
    intro r e' p d hr hr'
    cases hr with
    | bound hc1 =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, hc2, -⟩ := rawDenotes_inv_bound hr'
      exact .bound hc2
    | _ => simp [hc] at *
  | free hc =>
    intro r e' p d hr hr'
    cases hr with
    | free hc1 =>
      rw [hc] at hc1; cases hc1
      unfold RawTerm.close at hr'
      split at hr'
      · obtain ⟨_, hc2, -⟩ := rawDenotes_inv_bound hr'; exact .bound hc2
      · exact .free (rawDenotes_inv_free hr')
    | _ => simp [hc] at *
  | sort hc =>
    intro r e' p d hr hr'
    cases hr with
    | sort _ => exact .sort (rawDenotes_inv_sort hr')
    | _ => simp [hc] at *
  | const hc =>
    intro r e' p d hr hr'
    cases hr with
    | const _ => obtain ⟨_, hc2, -⟩ := rawDenotes_inv_const hr'; exact .const hc2
    | _ => simp [hc] at *
  | natLit hc =>
    intro r e' p d hr hr'
    cases hr with
    | natLit _ => obtain ⟨_, hc2, -⟩ := rawDenotes_inv_natLit hr'; exact .natLit hc2
    | _ => simp [hc] at *
  | strLit hc =>
    intro r e' p d hr hr'
    cases hr with
    | strLit _ => exact .strLit (rawDenotes_inv_strLit hr')
    | _ => simp [hc] at *
  | app hc _ _ ih1 ih2 =>
    intro r e' p d hr hr'
    cases hr with
    | app hc1 rf ra =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rf', ra'⟩ := rawDenotes_inv_app hr'
      exact .app hc2 (ih1 p d rf rf') (ih2 p d ra ra')
    | _ => simp [hc] at *
  | lam hc _ _ ih1 ih2 =>
    intro r e' p d hr hr'
    cases hr with
    | lam hc1 rd rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rd', rb'⟩ := rawDenotes_inv_lam hr'
      exact .lam hc2 (ih1 p d rd rd') (ih2 p (d + 1) rb rb')
    | _ => simp [hc] at *
  | pi hc _ _ ih1 ih2 =>
    intro r e' p d hr hr'
    cases hr with
    | pi hc1 rd rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, hc2, rd', rb'⟩ := rawDenotes_inv_pi hr'
      exact .pi hc2 (ih1 p d rd rd') (ih2 p (d + 1) rb rb')
    | _ => simp [hc] at *
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro r e' p d hr hr'
    cases hr with
    | letE hc1 rt rv rb =>
      rw [hc] at hc1; cases hc1
      obtain ⟨_, _, _, hc2, rt', rv', rb'⟩ := rawDenotes_inv_letE hr'
      exact .letE hc2 (ih1 p d rt rt') (ih2 p d rv rv') (ih3 p (d + 1) rb rb')
    | _ => simp [hc] at *

private theorem cTermNames_of_close {nodes : Nat → Option expr_ast.Node} {r : RawTerm} {e : U32}
    (hr : RawTermDenotes nodes e r) :
    ∀ {e' c : U32} (p : U32) (d : Nat),
      RawTermDenotes nodes e' (r.close p d) →
      CTermNames (fun x => nodes x.val) e' c →
      CTermNames (fun x => nodes x.val) e c := by
  induction hr with
  | bound hc =>
    intro e' c p d hr' hct
    obtain ⟨_, hc', -⟩ := rawDenotes_inv_bound hr'
    cases hct <;> simp [hc'] at *
  | free hc =>
    intro e' c p d hr' hct
    unfold RawTerm.close at hr'
    split at hr'
    · obtain ⟨_, hc', -⟩ := rawDenotes_inv_bound hr'; cases hct <;> simp [hc'] at *
    · have hc' := rawDenotes_inv_free hr'; cases hct <;> simp [hc'] at *
  | sort hc =>
    intro e' c p d hr' hct
    have hc' := rawDenotes_inv_sort hr'; cases hct <;> simp [hc'] at *
  | natLit hc =>
    intro e' c p d hr' hct
    obtain ⟨_, hc', -⟩ := rawDenotes_inv_natLit hr'; cases hct <;> simp [hc'] at *
  | strLit hc =>
    intro e' c p d hr' hct
    have hc' := rawDenotes_inv_strLit hr'; cases hct <;> simp [hc'] at *
  | const hc =>
    intro e' c p d hr' hct
    obtain ⟨_, hc', -⟩ := rawDenotes_inv_const hr'
    cases hct with | const hc'' => rw [hc'] at hc''; cases hc''; exact .const hc | _ => simp [hc'] at *
  | app hc _ _ ih1 ih2 =>
    intro e' c p d hr' hct
    obtain ⟨_, _, hc', hf, ha⟩ := rawDenotes_inv_app hr'
    cases hct with
    | appL hc'' h => rw [hc'] at hc''; cases hc''; exact .appL hc (ih1 p d hf h)
    | appR hc'' h => rw [hc'] at hc''; cases hc''; exact .appR hc (ih2 p d ha h)
    | _ => simp [hc'] at *
  | lam hc _ _ ih1 ih2 =>
    intro e' c p d hr' hct
    obtain ⟨_, _, hc', hd, hb⟩ := rawDenotes_inv_lam hr'
    cases hct with
    | lamDom hc'' h => rw [hc'] at hc''; cases hc''; exact .lamDom hc (ih1 p d hd h)
    | lamBody hc'' h => rw [hc'] at hc''; cases hc''; exact .lamBody hc (ih2 p (d + 1) hb h)
    | _ => simp [hc'] at *
  | pi hc _ _ ih1 ih2 =>
    intro e' c p d hr' hct
    obtain ⟨_, _, hc', hd, hb⟩ := rawDenotes_inv_pi hr'
    cases hct with
    | piDom hc'' h => rw [hc'] at hc''; cases hc''; exact .piDom hc (ih1 p d hd h)
    | piBody hc'' h => rw [hc'] at hc''; cases hc''; exact .piBody hc (ih2 p (d + 1) hb h)
    | _ => simp [hc'] at *
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro e' c p d hr' hct
    obtain ⟨_, _, _, hc', ht, hv, hb⟩ := rawDenotes_inv_letE hr'
    cases hct with
    | letTy hc'' h => rw [hc'] at hc''; cases hc''; exact .letTy hc (ih1 p d ht h)
    | letVal hc'' h => rw [hc'] at hc''; cases hc''; exact .letVal hc (ih2 p d hv h)
    | letBody hc'' h => rw [hc'] at hc''; cases hc''; exact .letBody hc (ih3 p (d + 1) hb h)
    | _ => simp [hc'] at *
  | proj hc _ ih =>
    intro e' c p d hr' hct
    obtain ⟨_, hc', hs⟩ := rawDenotes_inv_proj hr'
    cases hct with
    | projOwner hc'' => rw [hc'] at hc''; cases hc''; exact .projOwner hc
    | projRecv hc'' h => rw [hc'] at hc''; cases hc''; exact .projRecv hc (ih p d hs h)
    | _ => simp [hc'] at *

private theorem cTermHasStr_of_close {nodes : Nat → Option expr_ast.Node} {r : RawTerm} {e : U32}
    (hr : RawTermDenotes nodes e r) :
    ∀ {e' : U32} (p : U32) (d : Nat),
      RawTermDenotes nodes e' (r.close p d) →
      Layered.Check.CTermHasStr (fun x => nodes x.val) e' →
      Layered.Check.CTermHasStr (fun x => nodes x.val) e := by
  induction hr with
  | bound hc =>
    intro e' p d hr' hs
    obtain ⟨_, hc', -⟩ := rawDenotes_inv_bound hr'; cases hs <;> simp [hc'] at *
  | free hc =>
    intro e' p d hr' hs
    unfold RawTerm.close at hr'
    split at hr'
    · obtain ⟨_, hc', -⟩ := rawDenotes_inv_bound hr'; cases hs <;> simp [hc'] at *
    · have hc' := rawDenotes_inv_free hr'; cases hs <;> simp [hc'] at *
  | sort hc =>
    intro e' p d hr' hs
    have hc' := rawDenotes_inv_sort hr'; cases hs <;> simp [hc'] at *
  | const hc =>
    intro e' p d hr' hs
    obtain ⟨_, hc', -⟩ := rawDenotes_inv_const hr'; cases hs <;> simp [hc'] at *
  | natLit hc =>
    intro e' p d hr' hs
    obtain ⟨_, hc', -⟩ := rawDenotes_inv_natLit hr'; cases hs <;> simp [hc'] at *
  | strLit hc =>
    intro e' p d _ _
    exact .str hc
  | app hc _ _ ih1 ih2 =>
    intro e' p d hr' hs
    obtain ⟨_, _, hc', hf, ha⟩ := rawDenotes_inv_app hr'
    cases hs with
    | appL hc'' h => rw [hc'] at hc''; cases hc''; exact .appL hc (ih1 p d hf h)
    | appR hc'' h => rw [hc'] at hc''; cases hc''; exact .appR hc (ih2 p d ha h)
    | _ => simp [hc'] at *
  | lam hc _ _ ih1 ih2 =>
    intro e' p d hr' hs
    obtain ⟨_, _, hc', hd, hb⟩ := rawDenotes_inv_lam hr'
    cases hs with
    | lamDom hc'' h => rw [hc'] at hc''; cases hc''; exact .lamDom hc (ih1 p d hd h)
    | lamBody hc'' h => rw [hc'] at hc''; cases hc''; exact .lamBody hc (ih2 p (d + 1) hb h)
    | _ => simp [hc'] at *
  | pi hc _ _ ih1 ih2 =>
    intro e' p d hr' hs
    obtain ⟨_, _, hc', hd, hb⟩ := rawDenotes_inv_pi hr'
    cases hs with
    | piDom hc'' h => rw [hc'] at hc''; cases hc''; exact .piDom hc (ih1 p d hd h)
    | piBody hc'' h => rw [hc'] at hc''; cases hc''; exact .piBody hc (ih2 p (d + 1) hb h)
    | _ => simp [hc'] at *
  | letE hc _ _ _ ih1 ih2 ih3 =>
    intro e' p d hr' hs
    obtain ⟨_, _, _, hc', ht, hv, hb⟩ := rawDenotes_inv_letE hr'
    cases hs with
    | letTy hc'' h => rw [hc'] at hc''; cases hc''; exact .letTy hc (ih1 p d ht h)
    | letVal hc'' h => rw [hc'] at hc''; cases hc''; exact .letVal hc (ih2 p d hv h)
    | letBody hc'' h => rw [hc'] at hc''; cases hc''; exact .letBody hc (ih3 p (d + 1) hb h)
    | _ => simp [hc'] at *
  | proj hc _ ih =>
    intro e' p d hr' hs
    obtain ⟨_, hc', hs'⟩ := rawDenotes_inv_proj hr'
    cases hs with
    | projRecv hc'' h => rw [hc'] at hc''; cases hc''; exact .projRecv hc (ih p d hs' h)
    | _ => simp [hc'] at *

/-! ### 3. Primitive `Verifier` builder lemmas (source + Twin `_srcP` + Twin `v_*P`) -/

/-- Decompose a Twin `Body.bind` step while advancing the legal-reply suffix. -/
theorem body_bind_legal {α β : Type} {o : Option Leap.Statement.InputId}
    {b : Body pureSignature α} {f : α → Body pureSignature β}
    {q rest : Cursor pureSignature} {res : β}
    (legal : AllReplies (LegalReply pureClosures o) q)
    (h : (b.bind f).eval (b.bind f).entry q = .ok (res, rest)) :
    ∃ a q', b.eval b.entry q = .ok (a, q') ∧
      AllReplies (LegalReply pureClosures o) q' ∧
      (f a).eval (f a).entry q' = .ok (res, rest) := by
  obtain ⟨a, q', hb, hf⟩ := body_bind_ok h
  obtain ⟨_, cut⟩ := body_prefix _ _ hb
  exact ⟨a, q', hb, allReplies_suffix (cut ▸ legal), hf⟩

private theorem vext_of_built {v w : native.Verifier} {t : term.Terms}
    (hw : w = { v with en := { v.en with t }, next := w.next })
    (ext : Layered.Check.TermsPrivExt v.en.t t) (hu : t.u = v.en.t.u)
    (hnext : v.next.val ≤ w.next.val) : VExt v w := by
  have hen : w.en = { v.en with t } := congrArg native.Verifier.en hw
  have hcells : TermCellsExtend v.en.t.scope w.en.t.scope := by
    rw [hen]; exact ext.nodesExt.cells
  refine ⟨hcells, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnext⟩ <;>
    first | (rw [hen]; exact hu) | (rw [hen]) | (rw [hw])

private theorem terms_node_cell_app {t t' : term.Terms} {f a i : U32}
    (hwf : TermStoreWF t.scope) (h : term.Terms.node t (.App f a) = Result.ok (i, t')) :
    termCell t'.scope i.val = some (.App f a) := by
  obtain ⟨-, -, -, ⟨old, hcell, hs⟩, -⟩ := Layered.Terms.terms_node_spec hwf h
  cases old <;> first | exact False.elim hs | (rcases hs with ⟨rfl, rfl⟩; exact hcell)

private theorem terms_node_cell_pi {t t' : term.Terms} {d b i : U32}
    (hwf : TermStoreWF t.scope) (h : term.Terms.node t (.Pi d b) = Result.ok (i, t')) :
    termCell t'.scope i.val = some (.Pi d b) := by
  obtain ⟨-, -, -, ⟨old, hcell, hs⟩, -⟩ := Layered.Terms.terms_node_spec hwf h
  cases old <;> first | exact False.elim hs | (rcases hs with ⟨rfl, rfl⟩; exact hcell)

private theorem terms_node_cell_lam {t t' : term.Terms} {d b i : U32}
    (hwf : TermStoreWF t.scope) (h : term.Terms.node t (.Lam d b) = Result.ok (i, t')) :
    termCell t'.scope i.val = some (.Lam d b) := by
  obtain ⟨-, -, -, ⟨old, hcell, hs⟩, -⟩ := Layered.Terms.terms_node_spec hwf h
  cases old <;> first | exact False.elim hs | (rcases hs with ⟨rfl, rfl⟩; exact hcell)

theorem v_c {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {n i : U32} {h : Expr L.ζ 0 0}
    (hst : VState G Δ v)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ n)
    (hkept : S_drop n = false)
    (hhead : DenotesHead L n 0 h)
    (hcall : native.Verifier.c v n = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.w h) := by
  obtain ⟨hw, built⟩ := Layered.Check.verifier_c_term hst.privBase hcall
  have hnextEq : w.next = v.next := by rw [hw]
  have hext := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hnextEq])
  have hst' := hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u
  obtain ⟨us, hcell, hus⟩ := rawDenotes_inv_const built.reads
  obtain ⟨occ, rc, hres, hco, hden⟩ := hhead
  refine ⟨hst', hext, hnextEq, hps.1, fun p hp => by rw [hnextEq]; exact hps.2 p hp,
    fun _ => .const hcell, ?_, ?_, ?_, .const hcell, .const hcell⟩
  · intro c hct
    cases hct with
    | const hc' =>
      rw [hcell] at hc'; cases hc'
      exact ⟨cfootprint_of_vext hfoot hext, hkept⟩
    | _ => simp [hcell] at *
  · intro hs; cases hs <;> simp [hcell] at *
  · exact .const hcell hres hco (by rw [hus]; exact .nil) hden

private theorem univDenotes_replicate_one {levels : Nat → Option level_ast.Univ} {one : U32}
    (h0 : levels 0 = some .Zero) (h1 : levels one.val = some (.Succ 0#u32)) :
    ∀ k : Nat, List.Forall₂ (UnivDenotes levels List.nil List.nodup_nil)
      (List.replicate k one) (List.replicate k (.succ .zero))
  | 0 => .nil
  | k + 1 => .cons ⟨.succ .zero, .succ h1 (.zero h0), rfl⟩ (univDenotes_replicate_one h0 h1 k)

theorem v_c1 {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {n i : U32} {k : Usize} {h : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ n)
    (hkept : S_drop n = false)
    (hhead : DenotesHead L n k.val h)
    (hcall : native.Verifier.c1 v n k = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.w h) := by
  obtain ⟨hw, built⟩ := Layered.Check.verifier_c1_term hst.privBase hcall
  have hnextEq : w.next = v.next := by rw [hw]
  have hext := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hnextEq])
  have hst' := hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u
  obtain ⟨us, hcell, hus⟩ := rawDenotes_inv_const built.reads
  obtain ⟨occ, rc, hres, hco, hden⟩ := hhead
  have h0 : L.srcLevels 0 = some .Zero := by rw [hW.srcLevels]; exact hst.levelZero
  have h1 : L.srcLevels v.one.val = some (.Succ 0#u32) := by rw [hW.srcLevels]; exact hst.levelOne
  refine ⟨hst', hext, hnextEq, hps.1, fun p hp => by rw [hnextEq]; exact hps.2 p hp,
    fun _ => .const hcell, ?_, ?_, ?_, .const hcell, .const hcell⟩
  · intro c hct
    cases hct with
    | const hc' =>
      rw [hcell] at hc'; cases hc'
      exact ⟨cfootprint_of_vext hfoot hext, hkept⟩
    | _ => simp [hcell] at *
  · intro hs; cases hs <;> simp [hcell] at *
  · exact .const hcell hres hco (by rw [hus]; exact univDenotes_replicate_one h0 h1 k.val) hden

theorem v_hole {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {D : Expr L.ζ 0 ps.length} {p i : U32}
    (hst : VState G Δ v)
    (hps : ps.Nodup ∧ ∀ q ∈ ps, q.val < v.next.val)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (hcall : native.Verifier.hole v = Result.ok ((p, i), w)) :
    VState G Δ w ∧ VExt v w ∧ p = v.next ∧ p ∉ ps ∧ w.next.val = v.next.val + 1 ∧ p.val < w.next.val ∧
    VRead L w S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc D) i
      (by simpa [List.length_append] using (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))) := by
  obtain ⟨rfl, hw, built⟩ := Layered.Check.verifier_hole_term hst.privBase hcall
  have hnextVal : w.next.val = v.next.val + 1 := by
    rw [hw]
    change (U32.wrapping_add v.next 1#u32).val = v.next.val + 1
    rw [U32.wrapping_add]
    change (v.next.val + 1) % 2 ^ 32 = v.next.val + 1
    exact Nat.mod_eq_of_lt hnext
  have hfresh : v.next ∉ ps := fun hmem => Nat.lt_irrefl _ (hps.2 _ hmem)
  have hlt : v.next.val < w.next.val := by omega
  have hext := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by omega)
  have hst' := hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u
  have hcell : termCell w.en.t.scope i.val = some (.Free v.next) := rawDenotes_inv_free built.reads
  have hnd' : (ps ++ [v.next]).Nodup := by
    simp only [List.nodup_append, hps.1, List.nodup_singleton, true_and, List.mem_singleton]
    exact fun a ha b hb => hb ▸ fun h => hfresh (h ▸ ha)
  have hbound' : ∀ q ∈ ps ++ [v.next], q.val < w.next.val := by
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact Nat.lt_of_lt_of_le (hps.2 q hq) hext.nextLe
    · exact hlt
  have hvar : ∀ {n : Nat} (hn : ps.length + 1 = n),
      HEq (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))
        (Expr.var (⟨ps.length, by omega⟩ : Var n) : Expr L.ζ 0 n) := by
    intro n hn; subst hn; rfl
  have hvarEq : (by simpa [List.length_append] using
      (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))) =
      (Expr.var (⟨ps.length, by simp⟩ : Var (ps ++ [v.next]).length) : Expr L.ζ 0 (ps ++ [v.next]).length) :=
    eq_of_heq ((cast_heq _ _).trans (hvar (by simp)))
  refine ⟨hst', hext, rfl, hfresh, hnextVal, hlt, hnd', hbound', fun _ => .free hcell, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hct; cases hct <;> simp [hcell] at *
  · intro hs; cases hs <;> simp [hcell] at *
  · rw [hvarEq]; exact .free hcell (placeholderMap_append_last hfresh)
  · rw [hvarEq]; exact .free hcell
  · rw [hvarEq]; exact .free hcell

theorem v_lit {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {k i : U32}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hcall : native.Verifier.lit v k = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (P.L k.val) := by
  obtain ⟨hw, built⟩ := Layered.Check.verifier_lit_term hst.privBase hcall
  have hnextEq : w.next = v.next := by rw [hw]
  have hext := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hnextEq])
  have hst' := hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u
  obtain ⟨b, hcell, hb⟩ := rawDenotes_inv_natLit built.reads
  refine ⟨hst', hext, hnextEq, hps.1, fun p hp => by rw [hnextEq]; exact hps.2 p hp,
    fun _ => .nat hcell, ?_, ?_, ?_, .natLit hcell, .natLit hcell⟩
  · intro c hct; cases hct <;> simp [hcell] at *
  · intro hs; cases hs <;> simp [hcell] at *
  · exact .natLit hcell (by rw [hb]; exact hW.peano.litEq k.val)

theorem v_prop {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hcall : native.Verifier.prop v = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i Model.Native.prop := by
  obtain ⟨hw, built⟩ := Layered.Check.verifier_prop_term hst.privBase hcall
  have hnextEq : w.next = v.next := by rw [hw]
  have hext := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hnextEq])
  have hst' := hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u
  have hcell : termCell w.en.t.scope i.val = some (.Sort 0#u32) := rawDenotes_inv_sort built.reads
  have h0 : L.srcLevels 0 = some .Zero := by rw [hW.srcLevels]; exact hst.levelZero
  refine ⟨hst', hext, hnextEq, hps.1, fun p hp => by rw [hnextEq]; exact hps.2 p hp,
    fun _ => .sort hcell, ?_, ?_, ?_, .sort hcell, .sort hcell⟩
  · intro c hct; cases hct <;> simp [hcell] at *
  · intro hs; cases hs <;> simp [hcell] at *
  · exact .sort hcell ⟨.zero, .zero h0, rfl⟩

private theorem vread_app_step {L : LogicalWorld} {w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a e : U32} {fE aE : Expr L.ζ 0 ps.length}
    (hf : VRead L w S_drop g K₀ ps Γ f fE) (ha : VRead L w S_drop g K₀ ps Γ a aE)
    (hcell : termCell w.en.t.scope e.val = some (.App f a)) :
    VRead L w S_drop g K₀ ps Γ e (.app fE aE) := by
  obtain ⟨hnd, hlt, havF, hctF, hstrF, hdenF, hptF, hcpF⟩ := hf
  obtain ⟨-, -, havA, hctA, hstrA, hdenA, hptA, hcpA⟩ := ha
  refine ⟨hnd, hlt, fun i => .app hcell (havF i) (havA i), ?_, ?_,
    .app hcell hdenF hdenA, .app hcell hptF hptA, .app hcell hcpF hcpA⟩
  · intro c hct
    cases hct with
    | appL hc' h => rw [hcell] at hc'; cases hc'; exact hctF c h
    | appR hc' h => rw [hcell] at hc'; cases hc'; exact hctA c h
    | _ => simp [hcell] at *
  · intro hs
    cases hs with
    | appL hc' h => rw [hcell] at hc'; cases hc'; exact hstrF h
    | appR hc' h => rw [hcell] at hc'; cases hc'; exact hstrA h
    | _ => simp [hcell] at *

theorem v_app {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f i : U32} {args : Slice U32} {fE : Expr L.ζ 0 ps.length} {argsE : List (Expr L.ζ 0 ps.length)}
    (hst : VState G Δ v)
    (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (hargs : List.Forall₂ (VRead L v S_drop g K₀ ps Γ) args.val argsE)
    (hcall : native.Verifier.app v f args = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.ap fE argsE) := by
  unfold native.Verifier.app at hcall
  obtain ⟨⟨i', t'⟩, happs, hok⟩ := bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at happs
  obtain ⟨iter, hiter, hloop⟩ := bind_eq_ok happs
  cases Result.ok_injective hiter
  have loopAux : ∀ (iter : core.slice.iter.Iter U32) (t0 : term.Terms) (f0 : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop iter t0 f0 = Result.ok res →
      ∀ (v0 : native.Verifier) (fE0 : Expr L.ζ 0 ps.length) (xsE : List (Expr L.ζ 0 ps.length)),
        v0.en.t = t0 →
        VState G Δ v0 →
        VRead L v0 S_drop g K₀ ps Γ f0 fE0 →
        List.Forall₂ (VRead L v0 S_drop g K₀ ps Γ) (iter.slice.val.drop iter.i) xsE →
        let w0 : native.Verifier := { v0 with en := { v0.en with t := res.2 } }
        VState G Δ w0 ∧ VExt v0 w0 ∧ VRead L w0 S_drop g K₀ ps Γ res.1 (xsE.foldl .app fE0) := by
    partial_induct term.Terms.apps_loop
    intro loop ih iter t0 f0 res hcall0 v0 fE0 xsE ht0 hst0 hf0 hxs
    subst ht0
    obtain ⟨⟨opt, iter1⟩, hnext, hcall0⟩ := bind_eq_ok hcall0
    unfold core.slice.iter.IteratorSliceIter.next at hnext
    split at hnext
    · rename_i hlt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
      have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
      have hdrop : iter.slice.val.drop iter.i =
          iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
        (List.cons_getElem_drop_succ (h := hlt')).symm
      rw [hdrop] at hxs
      cases hxs with
      | cons ha hrest =>
        obtain ⟨⟨f1, t1⟩, happ1, hcall0⟩ := bind_eq_ok hcall0
        obtain ⟨rf0, hrf0⟩ := exprDenotes_raw hf0.2.2.2.2.2.1
        obtain ⟨ra, hra⟩ := exprDenotes_raw ha.2.2.2.2.2.1
        have built := Layered.Check.built_node hst0.privBase happ1 ⟨rf0, ra, rfl, hrf0, hra⟩
        let v1 : native.Verifier := { v0 with en := { v0.en with t := t1 } }
        have hext1 : VExt v0 v1 := vext_of_built (w := v1) rfl built.growth built.u (Nat.le_refl _)
        have hst1 : VState G Δ v1 := hst0.of_privExt (w := v1) rfl built.growth built.u
        have hcell1 : termCell t1.scope f1.val = some (.App f0 iter.slice.val[iter.i]) :=
          terms_node_cell_app hst0.storeOK.terms.store happ1
        have hf1 : VRead L v1 S_drop g K₀ ps Γ f1 (.app fE0 _) :=
          vread_app_step (hf0.mono hext1) (ha.mono hext1) hcell1
        have has1 : List.Forall₂ (VRead L v1 S_drop g K₀ ps Γ) (iter.slice.val.drop (iter.i + 1)) _ :=
          List.Forall₂.imp (fun _ _ h => h.mono hext1) hrest
        obtain ⟨hst2, hext2, hres⟩ := ih _ t1 f1 res hcall0 v1 _ _ rfl hst1 hf1 has1
        exact ⟨hst2, hext1.trans hext2, hres⟩
    · rename_i hnlt
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
      cases Result.ok_injective hcall0
      have hnil : iter.slice.val.drop iter.i = [] :=
        List.drop_eq_nil_of_le (by simp [Slice.len] at hnlt; omega)
      rw [hnil] at hxs
      cases hxs
      exact ⟨hst0, VExt.refl _, hf0⟩
  obtain ⟨hst', hext, hres⟩ := loopAux _ v.en.t f (i', t') hloop v fE argsE rfl hst hf (by simpa using hargs)
  exact ⟨hst', hext, rfl, hres⟩

theorem v_bool_type {v : native.Verifier} {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)} {b : U32}
    (hW : VWorld v S_drop g K₀ L P Bl)
    (hcall : native.Verifier.bool_type v = Result.ok (some b)) :
    ∃ (B : Bools L.E) (ff tt : U32),
      Bl = some B ∧ v.boolean = some (b, ff, tt) ∧ BoolsMatch v S_drop g K₀ L b ff tt B := by
  unfold native.Verifier.bool_type at hcall
  cases hopt : v.boolean with
  | none => simp [hopt] at hcall
  | some triple =>
    obtain ⟨b0, ff, tt⟩ := triple
    have hbEq : b0 = b := Option.some.inj (Result.ok_injective (by simpa [hopt] using hcall))
    subst hbEq
    obtain ⟨B, hB, hM⟩ := hW.bools b0 ff tt hopt
    exact ⟨B, ff, tt, hB, rfl, hM⟩

theorem v_arrow {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {dom body i : U32} {dE bE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v)
    (hd : VRead L v S_drop g K₀ ps Γ dom dE) (hb : VRead L v S_drop g K₀ ps Γ body bE)
    (hcall : native.Verifier.arrow v dom body = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.arrow dE bE) := by
  obtain ⟨rd, hrd⟩ := exprDenotes_raw hd.2.2.2.2.2.1
  obtain ⟨rb, hrb⟩ := exprDenotes_raw hb.2.2.2.2.2.1
  obtain ⟨hw, built⟩ := Layered.Check.verifier_arrow_term hst.privBase hrd hrb hcall
  have hnextEq : w.next = v.next := by rw [hw]
  have hext := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hnextEq])
  have hst' := hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u
  have hcell : termCell w.en.t.scope i.val = some (.Pi dom body) := by
    unfold native.Verifier.arrow at hcall
    obtain ⟨⟨i', t'⟩, hnode, hok⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    exact terms_node_cell_pi hst.storeOK.terms.store hnode
  obtain ⟨hnd, hlt, havD, hctD, hstrD, hdenD, hptD, hcpD⟩ := hd.mono hext
  obtain ⟨-, -, havB, hctB, hstrB, hdenB, hptB, hcpB⟩ := hb.mono hext
  have hmbB : rb.maxBound ≤ 0 :=
    Layered.Check.maxBound_le_of_avoids (W := natFreeWorld w.en.t w.en.env w.en.known) (fun _ => rfl)
      (hrb.mono hext.cells) (fun j _ => havB j)
  obtain ⟨hdenBw, hptBw⟩ := exprDenotes_rename_vclosedProj hdenB rfl hptB hcpB
    (hrb.mono hext.cells) hmbB (Nat.zero_le _) (Nat.zero_le _)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun fv _ hv => by change (placeholderMap ps fv).map Fin.castSucc = some _; rw [hv]; rfl)
  have hwkEq : bE.rename (Fin.castSucc : Ren ps.length (ps.length + 1)) = bE.wk := by
    simp only [Expr.wk, Expr.wkFrom]
    congr 1; funext x; exact Fin.ext (by simp [Ren.wkFrom])
  rw [hwkEq] at hdenBw hptBw
  have hcpBw : VClosedProj L (termCell w.en.t.scope) body bE.wk := by
    rw [← hwkEq]; exact hcpB.rename Fin.castSucc
  refine ⟨hst', hext, hnextEq, hnd, hlt, fun j => .pi hcell (havD j) (havB (j + 1)), ?_, ?_,
    .pi hcell hdenD hdenBw, .pi hcell hptD hptBw, .pi hcell hcpD hcpBw⟩
  · intro c hct
    cases hct with
    | piDom hc' h => rw [hcell] at hc'; cases hc'; exact hctD c h
    | piBody hc' h => rw [hcell] at hc'; cases hc'; exact hctB c h
    | _ => simp [hcell] at *
  · intro hs
    cases hs with
    | piDom hc' h => rw [hcell] at hc'; cases hc'; exact hstrD h
    | piBody hc' h => rw [hcell] at hc'; cases hc'; exact hstrB h
    | _ => simp [hcell] at *

theorem v_konst {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {dom body i : U32} {dE bE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v)
    (hd : VRead L v S_drop g K₀ ps Γ dom dE) (hb : VRead L v S_drop g K₀ ps Γ body bE)
    (hcall : native.Verifier.konst v dom body = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.konst dE bE) := by
  obtain ⟨rd, hrd⟩ := exprDenotes_raw hd.2.2.2.2.2.1
  obtain ⟨rb, hrb⟩ := exprDenotes_raw hb.2.2.2.2.2.1
  obtain ⟨hw, built⟩ := Layered.Check.verifier_konst_term hst.privBase hrd hrb hcall
  have hnextEq : w.next = v.next := by rw [hw]
  have hext := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hnextEq])
  have hst' := hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u
  have hcell : termCell w.en.t.scope i.val = some (.Lam dom body) := by
    unfold native.Verifier.konst at hcall
    obtain ⟨⟨i', t'⟩, hnode, hok⟩ := bind_eq_ok hcall
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    exact terms_node_cell_lam hst.storeOK.terms.store hnode
  obtain ⟨hnd, hlt, havD, hctD, hstrD, hdenD, hptD, hcpD⟩ := hd.mono hext
  obtain ⟨-, -, havB, hctB, hstrB, hdenB, hptB, hcpB⟩ := hb.mono hext
  have hmbB : rb.maxBound ≤ 0 :=
    Layered.Check.maxBound_le_of_avoids (W := natFreeWorld w.en.t w.en.env w.en.known) (fun _ => rfl)
      (hrb.mono hext.cells) (fun j _ => havB j)
  obtain ⟨hdenBw, hptBw⟩ := exprDenotes_rename_vclosedProj hdenB rfl hptB hcpB
    (hrb.mono hext.cells) hmbB (Nat.zero_le _) (Nat.zero_le _)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun fv _ hv => by change (placeholderMap ps fv).map Fin.castSucc = some _; rw [hv]; rfl)
  have hwkEq : bE.rename (Fin.castSucc : Ren ps.length (ps.length + 1)) = bE.wk := by
    simp only [Expr.wk, Expr.wkFrom]
    congr 1; funext x; exact Fin.ext (by simp [Ren.wkFrom])
  rw [hwkEq] at hdenBw hptBw
  have hcpBw : VClosedProj L (termCell w.en.t.scope) body bE.wk := by
    rw [← hwkEq]; exact hcpB.rename Fin.castSucc
  refine ⟨hst', hext, hnextEq, hnd, hlt, fun j => .lam hcell (havD j) (havB (j + 1)), ?_, ?_,
    .lam hcell hdenD hdenBw, .lam hcell hptD hptBw, .lam hcell hcpD hcpBw⟩
  · intro c hct
    cases hct with
    | lamDom hc' h => rw [hcell] at hc'; cases hc'; exact hctD c h
    | lamBody hc' h => rw [hcell] at hc'; cases hc'; exact hctB c h
    | _ => simp [hcell] at *
  · intro hs
    cases hs with
    | lamDom hc' h => rw [hcell] at hc'; cases hc'; exact hstrD h
    | lamBody hc' h => rw [hcell] at hc'; cases hc'; exact hstrB h
    | _ => simp [hcell] at *

private theorem v_binder_body {L : LogicalWorld} {v w : native.Verifier} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p body body1 : U32} {dE : Expr L.ζ 0 ps.length} {bE : Expr L.ζ 0 (ps.length + 1)}
    {rb : RawTerm}
    (hext : VExt v w) (hfresh : p ∉ ps)
    (hb : VRead L v S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc dE) body
      (by simpa [List.length_append] using bE))
    (hrb : RawTermDenotes (termCell v.en.t.scope) body rb)
    (hcl : RawTermDenotes (termCell w.en.t.scope) body1 (rb.close p 0)) :
    (∀ j, Avoids (natFreeWorld w.en.t w.en.env w.en.known) body1 (j + 1)) ∧
    (∀ c, CTermNames (fun x => termCell w.en.t.scope x.val) body1 c →
      CFootprint (maskedNatFree w S_drop) g K₀ c ∧ S_drop c = false) ∧
    (Layered.Check.CTermHasStr (fun x => termCell w.en.t.scope x.val) body1 →
      Layered.Check.StringKnownClean (maskedNatFree w S_drop) S_drop) ∧
    ExprDenotes L.E .all L.B (termCell w.en.t.scope) L.srcLevels List.nil List.nodup_nil
      ((localTeleOfCtx Γ).snocVar dE) (liftFree (placeholderMap ps)) body1 bE ∧
    ExprProjTeleOK L.E L.B (termCell w.en.t.scope) body1 bE ∧
    VClosedProj L (termCell w.en.t.scope) body1 bE := by
  obtain ⟨-, -, havB, hctB, hstrB, hdenB, hptB, hcpB⟩ := hb.mono hext
  have hrbW := hrb.mono hext.cells
  have hmbB : rb.maxBound ≤ 0 :=
    Layered.Check.maxBound_le_of_avoids (W := natFreeWorld w.en.t w.en.env w.en.known) (fun _ => rfl) hrbW (fun j _ => havB j)
  have hmbCl : (rb.close p 0).maxBound ≤ 1 := by
    have := Layered.Check.maxBound_close_le p rb 0
    omega
  have hav1 : ∀ j, Avoids (natFreeWorld w.en.t w.en.env w.en.known) body1 (j + 1) := fun j =>
    Layered.Check.avoids_of_maxBound (W := natFreeWorld w.en.t w.en.env w.en.known)
      (fun _ => rfl) (d := 1) hcl hmbCl (by omega)
  have hct1 : ∀ c, CTermNames (fun x => termCell w.en.t.scope x.val) body1 c →
      CFootprint (maskedNatFree w S_drop) g K₀ c ∧ S_drop c = false := fun c h =>
    hctB c (cTermNames_of_close hrbW p 0 hcl h)
  have hstr1 : Layered.Check.CTermHasStr (fun x => termCell w.en.t.scope x.val) body1 →
      Layered.Check.StringKnownClean (maskedNatFree w S_drop) S_drop := fun hs =>
    hstrB (cTermHasStr_of_close hrbW p 0 hcl hs)
  have castTriple : ∀ {n : Nat} (hn : ps.length + 1 = n)
      {Γ1 : Metalean.Ctx L.ζ 0 0 n} {bE1 : Expr L.ζ 0 n}
      {φ1 : U32 → Option (Var n)},
      HEq Γ1 (Γ.snoc dE) → HEq bE1 bE →
      (∀ fv, (φ1 fv).map (fun v => (⟨v.val, by have := v.isLt; omega⟩ : Var (ps.length + 1))) =
        Layered.Check.extendFreeStack (placeholderMap ps) ([p] : List U32) fv) →
      ExprDenotes L.E .all L.B (termCell w.en.t.scope) L.srcLevels List.nil List.nodup_nil
        (localTeleOfCtx Γ1) φ1 body bE1 →
      ExprProjTeleOK L.E L.B (termCell w.en.t.scope) body bE1 →
      VClosedProj L (termCell w.en.t.scope) body bE1 →
      ExprDenotes L.E .all L.B (termCell w.en.t.scope) L.srcLevels List.nil List.nodup_nil
        ((localTeleOfCtx Γ).snocVar dE) (Layered.Check.extendFreeStack (placeholderMap ps) ([p] : List U32)) body bE ∧
      ExprProjTeleOK L.E L.B (termCell w.en.t.scope) body bE ∧
      VClosedProj L (termCell w.en.t.scope) body bE := by
    intro n hn Γ1 bE1 φ1 hΓ1 hbE1 hφ1 hd1 hp1 hc1
    subst hn
    obtain rfl := eq_of_heq hΓ1
    obtain rfl := eq_of_heq hbE1
    have hφEq : φ1 = Layered.Check.extendFreeStack (placeholderMap ps) ([p] : List U32) := by
      funext fv
      have h1 := hφ1 fv
      cases h2 : φ1 fv with
      | none => simpa [h2] using h1
      | some v => simpa [h2] using h1
    rw [hφEq] at hd1
    exact ⟨hd1, hp1, hc1⟩
  obtain ⟨hdenCast, hptCast, hcpCast⟩ := castTriple (by simp) (cast_heq _ _) (cast_heq _ _)
    (placeholderMap_append_eq_extend hfresh) hdenB hptB hcpB
  have hclose := Layered.Check.exprDenotes_closeStack (φ := placeholderMap ps) (clos := [p])
    (fun x hx => by simp at hx; subst hx; exact placeholderMap_none_of_not_mem hfresh)
    (List.nodup_singleton p) hdenCast hptCast hrbW hcl
  have hl : Layered.Check.liftFreeN 1 (placeholderMap ps) = liftFree (placeholderMap ps) := by
    funext fv
    rw [Layered.Check.liftFreeN_apply]
    cases h : placeholderMap ps fv with
    | none => simp [liftFree, h]
    | some v => simp only [liftFree, h, Option.map_some]; rfl
  simp only [List.length_singleton] at hclose
  rw [hl] at hclose
  exact ⟨hav1, hct1, hstr1, hclose.1, hclose.2, vClosedProj_close hcpCast p 0 hrbW hcl⟩

theorem v_pi {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p dom body i : U32} {dE : Expr L.ζ 0 ps.length} {bE : Expr L.ζ 0 (ps.length + 1)}
    (hst : VState G Δ v)
    (hfresh : p ∉ ps)
    (hd : VRead L v S_drop g K₀ ps Γ dom dE)
    (hb : VRead L v S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc dE) body
      (by simpa [List.length_append] using bE))
    (hcall : native.Verifier.pi v p dom body = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (.forallE dE bE) := by
  obtain ⟨rd, hrd⟩ := exprDenotes_raw hd.2.2.2.2.2.1
  obtain ⟨rb, hrb⟩ := exprDenotes_raw hb.2.2.2.2.2.1
  unfold native.Verifier.pi at hcall
  obtain ⟨⟨body1, t1⟩, hab, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨i', t2⟩, hnode, hok⟩ := bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
  obtain ⟨e1, hb1⟩ := Layered.Check.terms_abstract_free_priv_ext hst.privBase (hb.inNodes hst.storeOK) hab
  obtain ⟨-, -, hu1, hrawAb⟩ := Layered.Terms.abstract_free_ok hst.storeOK hab
  have hcl1 : RawTermDenotes (termCell t1.scope) body1 (rb.close p 0) := hrawAb rb hrb
  have built2 := Layered.Check.built_node (Layered.Check.TermsPrivExt.of_base e1.1 e1.2.1 e1.2.2.1)
    (raw := .pi rd (rb.close p 0)) hnode ⟨rd, rb.close p 0, rfl, hrd.mono e1.nodesExt.cells, hcl1⟩
  have ext := e1.trans built2.growth
  have hu : t2.u = v.en.t.u := built2.u.trans hu1
  have hext : VExt v { v with en := { v.en with t := t2 } } := vext_of_built rfl ext hu (Nat.le_refl _)
  have hst' := hst.of_privExt (w := { v with en := { v.en with t := t2 } }) rfl ext hu
  have hcell : termCell t2.scope i'.val = some (.Pi dom body1) :=
    terms_node_cell_pi e1.1.terms.store hnode
  obtain ⟨hnd, hlt, havD, hctD, hstrD, hdenD, hptD, hcpD⟩ := hd.mono hext
  obtain ⟨hav1, hct1, hstr1, hden1, hpt1, hcp1⟩ :=
    v_binder_body hext hfresh hb hrb (hcl1.mono built2.growth.nodesExt.cells)
  refine ⟨hst', hext, rfl, hnd, hlt, fun j => .pi hcell (havD j) (hav1 j), ?_, ?_,
    .pi hcell hdenD hden1, .pi hcell hptD hpt1, .pi hcell hcpD hcp1⟩
  · intro c hct
    cases hct with
    | piDom hc' h => rw [hcell] at hc'; cases hc'; exact hctD c h
    | piBody hc' h => rw [hcell] at hc'; cases hc'; exact hct1 c h
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  · intro hs
    cases hs with
    | piDom hc' h => rw [hcell] at hc'; cases hc'; exact hstrD h
    | piBody hc' h => rw [hcell] at hc'; cases hc'; exact hstr1 h
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *

theorem v_lam {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p dom body i : U32} {dE : Expr L.ζ 0 ps.length} {bE : Expr L.ζ 0 (ps.length + 1)}
    (hst : VState G Δ v)
    (hfresh : p ∉ ps)
    (hd : VRead L v S_drop g K₀ ps Γ dom dE)
    (hb : VRead L v S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc dE) body
      (by simpa [List.length_append] using bE))
    (hcall : native.Verifier.lam v p dom body = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (.lam dE bE) := by
  obtain ⟨rd, hrd⟩ := exprDenotes_raw hd.2.2.2.2.2.1
  obtain ⟨rb, hrb⟩ := exprDenotes_raw hb.2.2.2.2.2.1
  unfold native.Verifier.lam at hcall
  obtain ⟨⟨body1, t1⟩, hab, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨i', t2⟩, hnode, hok⟩ := bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
  obtain ⟨e1, hb1⟩ := Layered.Check.terms_abstract_free_priv_ext hst.privBase (hb.inNodes hst.storeOK) hab
  obtain ⟨-, -, hu1, hrawAb⟩ := Layered.Terms.abstract_free_ok hst.storeOK hab
  have hcl1 : RawTermDenotes (termCell t1.scope) body1 (rb.close p 0) := hrawAb rb hrb
  have built2 := Layered.Check.built_node (Layered.Check.TermsPrivExt.of_base e1.1 e1.2.1 e1.2.2.1)
    (raw := .lam rd (rb.close p 0)) hnode ⟨rd, rb.close p 0, rfl, hrd.mono e1.nodesExt.cells, hcl1⟩
  have ext := e1.trans built2.growth
  have hu : t2.u = v.en.t.u := built2.u.trans hu1
  have hext : VExt v { v with en := { v.en with t := t2 } } := vext_of_built rfl ext hu (Nat.le_refl _)
  have hst' := hst.of_privExt (w := { v with en := { v.en with t := t2 } }) rfl ext hu
  have hcell : termCell t2.scope i'.val = some (.Lam dom body1) :=
    terms_node_cell_lam e1.1.terms.store hnode
  obtain ⟨hnd, hlt, havD, hctD, hstrD, hdenD, hptD, hcpD⟩ := hd.mono hext
  obtain ⟨hav1, hct1, hstr1, hden1, hpt1, hcp1⟩ :=
    v_binder_body hext hfresh hb hrb (hcl1.mono built2.growth.nodesExt.cells)
  refine ⟨hst', hext, rfl, hnd, hlt, fun j => .lam hcell (havD j) (hav1 j), ?_, ?_,
    .lam hcell hdenD hden1, .lam hcell hptD hpt1, .lam hcell hcpD hcp1⟩
  · intro c hct
    cases hct with
    | lamDom hc' h => rw [hcell] at hc'; cases hc'; exact hctD c h
    | lamBody hc' h => rw [hcell] at hc'; cases hc'; exact hct1 c h
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  · intro hs
    cases hs with
    | lamDom hc' h => rw [hcell] at hc'; cases hc'; exact hstrD h
    | lamBody hc' h => rw [hcell] at hc'; cases hc'; exact hstr1 h
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *

/-! ### Twin-to-source transfers and Twin builder wrappers (`v_*P`) -/

theorem verifier_c_srcP {v w : native.Verifier} {n i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.c v n).eval
      (Twin.Body.Kernel.native.Verifier.c v n).entry q = .ok ((i, w), rest)) :
    native.Verifier.c v n = Result.ok (i, w) := by
  rw [Twin.Body.Kernel.native.Verifier.c.eq_body] at call
  unfold native.Verifier.c
  obtain ⟨s, hs, call⟩ := body_bind_lift_ok call
  obtain ⟨⟨j, t⟩, _, hc, call⟩ := body_bind_ok call
  have hcEq := Leap.Host.Transfer.term.Terms.constant_src store.terms.store levels.mem
    legal hc
  rw [hs, bind_ok, hcEq, bind_ok]
  exact (body_lift_ok call).1

theorem verifier_c1_srcP {v w : native.Verifier} {n i : U32} {k : Usize}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.c1 v n k).eval
      (Twin.Body.Kernel.native.Verifier.c1 v n k).entry q = .ok ((i, w), rest)) :
    native.Verifier.c1 v n k = Result.ok (i, w) := by
  rw [Twin.Body.Kernel.native.Verifier.c1.eq_body] at call
  unfold native.Verifier.c1
  obtain ⟨lv, hlv, call⟩ := body_bind_lift_ok call
  obtain ⟨⟨j, t⟩, _, hc, call⟩ := body_bind_ok call
  have hcEq := Leap.Host.Transfer.term.Terms.constant_src store.terms.store levels.mem
    legal hc
  rw [hlv, bind_ok]
  simp only [hcEq, bind_ok]
  exact (body_lift_ok call).1

theorem verifier_hole_srcP {v w : native.Verifier} {p i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.hole v).eval
      (Twin.Body.Kernel.native.Verifier.hole v).entry q = .ok (((p, i), w), rest)) :
    native.Verifier.hole v = Result.ok ((p, i), w) := by
  rw [Twin.Body.Kernel.native.Verifier.hole.eq_body] at call
  unfold native.Verifier.hole
  obtain ⟨j, hj, call⟩ := body_bind_lift_ok call
  obtain ⟨⟨i1, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := Leap.Host.Transfer.term.Terms.node_src store.terms.store levels.mem
    legal hn
  rw [hj, bind_ok, hnEq, bind_ok]
  exact (body_lift_ok call).1

theorem verifier_lit_srcP {v w : native.Verifier} {k i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.lit v k).eval
      (Twin.Body.Kernel.native.Verifier.lit v k).entry q = .ok ((i, w), rest)) :
    native.Verifier.lit v k = Result.ok (i, w) := by
  rw [Twin.Body.Kernel.native.Verifier.lit.eq_body] at call
  unfold native.Verifier.lit
  obtain ⟨bu, hbu, call⟩ := body_bind_lift_ok call
  obtain ⟨a, ha, call⟩ := body_bind_lift_ok call
  obtain ⟨⟨j, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := Leap.Host.Transfer.term.Terms.node_src store.terms.store levels.mem
    legal hn
  rw [hbu, bind_ok, ha, bind_ok, hnEq, bind_ok]
  exact (body_lift_ok call).1

theorem verifier_prop_srcP {v w : native.Verifier} {i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.prop v).eval
      (Twin.Body.Kernel.native.Verifier.prop v).entry q = .ok ((i, w), rest)) :
    native.Verifier.prop v = Result.ok (i, w) := by
  rw [Twin.Body.Kernel.native.Verifier.prop.eq_body] at call
  unfold native.Verifier.prop
  obtain ⟨⟨j, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := Leap.Host.Transfer.term.Terms.node_src store.terms.store levels.mem
    legal hn
  rw [hnEq, bind_ok]
  exact (body_lift_ok call).1

theorem verifier_app_srcP {v w : native.Verifier} {f i : U32} {args : Slice U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.app v f args).eval
      (Twin.Body.Kernel.native.Verifier.app v f args).entry q = .ok ((i, w), rest)) :
    native.Verifier.app v f args = Result.ok (i, w) := by
  rw [Twin.Body.Kernel.native.Verifier.app.eq_body] at call
  unfold native.Verifier.app
  obtain ⟨⟨j, t⟩, _, ha, call⟩ := body_bind_ok call
  have haEq := Leap.Host.Transfer.term.Terms.apps_src store.terms.store levels.mem legal ha
  rw [haEq, bind_ok]
  exact (body_lift_ok call).1

theorem verifier_arrow_srcP {v w : native.Verifier} {dom body i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.arrow v dom body).eval
      (Twin.Body.Kernel.native.Verifier.arrow v dom body).entry q = .ok ((i, w), rest)) :
    native.Verifier.arrow v dom body = Result.ok (i, w) := by
  rw [Twin.Body.Kernel.native.Verifier.arrow.eq_body] at call
  unfold native.Verifier.arrow
  obtain ⟨⟨j, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := Leap.Host.Transfer.term.Terms.node_src store.terms.store levels.mem
    legal hn
  rw [hnEq, bind_ok]
  exact (body_lift_ok call).1

theorem verifier_konst_srcP {v w : native.Verifier} {dom body i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.konst v dom body).eval
      (Twin.Body.Kernel.native.Verifier.konst v dom body).entry q = .ok ((i, w), rest)) :
    native.Verifier.konst v dom body = Result.ok (i, w) := by
  rw [Twin.Body.Kernel.native.Verifier.konst.eq_body] at call
  unfold native.Verifier.konst
  obtain ⟨⟨j, t⟩, _, hn, call⟩ := body_bind_ok call
  have hnEq := Leap.Host.Transfer.term.Terms.node_src store.terms.store levels.mem
    legal hn
  rw [hnEq, bind_ok]
  exact (body_lift_ok call).1

theorem v_cP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {n i : U32} {h : Expr L.ζ 0 0}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ n) (hkept : S_drop n = false)
    (hhead : DenotesHead L n 0 h)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.c v n).eval
      (Twin.Body.Kernel.native.Verifier.c v n).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.w h) :=
  v_c hst hps hfoot hkept hhead (verifier_c_srcP hst.storeOK hst.levelsWF legal hcall)

theorem v_c1P {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {n i : U32} {k : Usize} {h : Expr L.ζ 0 0}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ n) (hkept : S_drop n = false)
    (hhead : DenotesHead L n k.val h)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.c1 v n k).eval
      (Twin.Body.Kernel.native.Verifier.c1 v n k).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.w h) :=
  v_c1 hst hW hps hfoot hkept hhead (verifier_c1_srcP hst.storeOK hst.levelsWF legal hcall)

theorem v_holeP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {D : Expr L.ζ 0 ps.length} {p i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hps : ps.Nodup ∧ ∀ q ∈ ps, q.val < v.next.val)
    (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.hole v).eval
      (Twin.Body.Kernel.native.Verifier.hole v).entry q = .ok (((p, i), w), rest)) :
    VState G Δ w ∧ VExt v w ∧ p = v.next ∧ p ∉ ps ∧ w.next.val = v.next.val + 1 ∧ p.val < w.next.val ∧
    VRead L w S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc D) i
      (by simpa [List.length_append] using (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))) :=
  v_hole hst hps hnext (verifier_hole_srcP hst.storeOK hst.levelsWF legal hcall)

theorem v_litP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {k i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.lit v k).eval
      (Twin.Body.Kernel.native.Verifier.lit v k).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (P.L k.val) :=
  v_lit hst hW hps (verifier_lit_srcP hst.storeOK hst.levelsWF legal hcall)

theorem v_propP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.prop v).eval
      (Twin.Body.Kernel.native.Verifier.prop v).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i Model.Native.prop :=
  v_prop hst hW hps (verifier_prop_srcP hst.storeOK hst.levelsWF legal hcall)

theorem v_appP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f i : U32} {args : Slice U32} {fE : Expr L.ζ 0 ps.length} {argsE : List (Expr L.ζ 0 ps.length)}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hf : VRead L v S_drop g K₀ ps Γ f fE)
    (hargs : List.Forall₂ (VRead L v S_drop g K₀ ps Γ) args.val argsE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f args).eval
      (Twin.Body.Kernel.native.Verifier.app v f args).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.ap fE argsE) :=
  v_app hst hf hargs (verifier_app_srcP hst.storeOK hst.levelsWF legal hcall)

theorem v_app2P {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a b i : U32} {fE : Expr L.ζ 0 0} {aE bE : Expr L.ζ 0 ps.length}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ f) (hkept : S_drop f = false)
    (hhead : DenotesHead L f 0 fE)
    (ha : VRead L v S_drop g K₀ ps Γ a aE) (hb : VRead L v S_drop g K₀ ps Γ b bE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app2 v f a b).eval
      (Twin.Body.Kernel.native.Verifier.app2 v f a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ ps Γ i (Model.Native.ap₂ (Model.Native.w fE) aE bE) := by
  rw [Twin.Body.Kernel.native.Verifier.app2.eq_body] at hcall
  obtain ⟨⟨f1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs
  cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrf⟩ := v_cP hst ⟨ha.1, ha.2.1⟩ hfoot hkept hhead legal hc
  obtain ⟨hst2, hx2, hn2, hres⟩ :=
    v_appP (argsE := [aE, bE]) hst1 hrf (.cons (ha.mono hx1) (.cons (hb.mono hx1) .nil)) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hres⟩

theorem v_natP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.impl.nat v).eval
      (Twin.Body.Kernel.native.Verifier.impl.nat v).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i P.N := by
  rw [Twin.Body.Kernel.native.Verifier.impl.nat.eq_body] at hcall
  exact v_cP hst hps hW.peano.footNat hW.peano.keptNat hW.peano.nat legal hcall

theorem v_zeroP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.impl.zero v).eval
      (Twin.Body.Kernel.native.Verifier.impl.zero v).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i P.Z := by
  rw [Twin.Body.Kernel.native.Verifier.impl.zero.eq_body] at hcall
  exact v_cP hst hps hW.peano.footZero hW.peano.keptZero hW.peano.zero legal hcall

theorem v_succP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {a i : U32} {aE : Expr L.ζ 0 ps.length}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (ha : VRead L v S_drop g K₀ ps Γ a aE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.impl.succ v a).eval
      (Twin.Body.Kernel.native.Verifier.impl.succ v a).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (P.S aE) := by
  rw [Twin.Body.Kernel.native.Verifier.impl.succ.eq_body] at hcall
  obtain ⟨⟨sc, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs
  cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrs⟩ := v_cP hst ⟨ha.1, ha.2.1⟩ hW.peano.footSucc hW.peano.keptSucc hW.peano.succ legal hc
  obtain ⟨hst2, hx2, hn2, hres⟩ := v_appP (argsE := [aE]) hst1 hrs (.cons (ha.mono hx1) .nil) legal1 hcall
  exact ⟨hst2, hx1.trans hx2, hn2.trans hn1, hres⟩

theorem v_bool_litP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {bit : Bool} {i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bool_lit v bit).eval
      (Twin.Body.Kernel.native.Verifier.bool_lit v bit).entry q = .ok ((some i, w), rest)) :
    ∃ B : Bools L.E, Bl = some B ∧
      VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (B.BL bit) := by
  rw [Twin.Body.Kernel.native.Verifier.bool_lit.eq_body] at hcall
  cases hopt : v.boolean with
  | none =>
    rw [hopt] at hcall
    obtain ⟨fin, _⟩ := body_lift_ok hcall
    exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
  | some triple =>
    rw [hopt] at hcall
    obtain ⟨b, ff, tt⟩ := triple
    obtain ⟨B, hB, hM⟩ := hW.bools b ff tt hopt
    cases bit with
    | true =>
      replace hcall := (body_dite_pos rfl).symm.trans hcall
      obtain ⟨⟨i', w'⟩, _, hc, _, hcall⟩ := body_bind_legal legal hcall
      obtain ⟨fin, _⟩ := body_lift_ok hcall
      obtain ⟨hii, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      cases hii
      obtain ⟨hst', hx, hn, hr⟩ := v_cP hst hps hM.footTt hM.keptTt hM.tt legal hc
      exact ⟨B, hB, hst', hx, hn, hr⟩
    | false =>
      replace hcall := (body_dite_neg (by decide)).symm.trans hcall
      obtain ⟨⟨i', w'⟩, _, hc, _, hcall⟩ := body_bind_legal legal hcall
      obtain ⟨fin, _⟩ := body_lift_ok hcall
      obtain ⟨hii, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
      cases hii
      obtain ⟨hst', hx, hn, hr⟩ := v_cP hst hps hM.footFf hM.keptFf hM.ff legal hc
      exact ⟨B, hB, hst', hx, hn, hr⟩

theorem v_arrowP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {dom body i : U32} {dE bE : Expr L.ζ 0 ps.length}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hd : VRead L v S_drop g K₀ ps Γ dom dE) (hb : VRead L v S_drop g K₀ ps Γ body bE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.arrow v dom body).eval
      (Twin.Body.Kernel.native.Verifier.arrow v dom body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.arrow dE bE) :=
  v_arrow hst hd hb (verifier_arrow_srcP hst.storeOK hst.levelsWF legal hcall)

theorem v_konstP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {dom body i : U32} {dE bE : Expr L.ζ 0 ps.length}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hd : VRead L v S_drop g K₀ ps Γ dom dE) (hb : VRead L v S_drop g K₀ ps Γ body bE)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.konst v dom body).eval
      (Twin.Body.Kernel.native.Verifier.konst v dom body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (Model.Native.konst dE bE) :=
  v_konst hst hd hb (verifier_konst_srcP hst.storeOK hst.levelsWF legal hcall)

theorem v_bool_arrow2P {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.bool_arrow2 v).eval
      (Twin.Body.Kernel.native.Verifier.bool_arrow2 v).entry q = .ok ((some i, w), rest)) :
    ∃ B : Bools L.E, Bl = some B ∧
      VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (BitsHeads.boolArrow2 B) := by
  rw [Twin.Body.Kernel.native.Verifier.bool_arrow2.eq_body] at hcall
  obtain ⟨opt, hbt, hcall⟩ := body_bind_lift_ok hcall
  cases opt with
  | none =>
    obtain ⟨fin, _⟩ := body_lift_ok hcall
    exact nomatch (Prod.mk.inj (Result.ok_injective fin)).1
  | some b =>
    obtain ⟨B, ff, tt, hB, -, hM⟩ := v_bool_type hW hbt
    obtain ⟨⟨bh, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
    obtain ⟨⟨bb, v2⟩, _, ha1, legal2, hcall⟩ := body_bind_legal legal1 hcall
    obtain ⟨⟨i', v3⟩, _, ha2, _, hcall⟩ := body_bind_legal legal2 hcall
    obtain ⟨fin, _⟩ := body_lift_ok hcall
    obtain ⟨hii, rfl⟩ := Prod.mk.inj (Result.ok_injective fin)
    cases hii
    obtain ⟨hst1, hx1, hn1, hrb⟩ := v_cP hst hps hM.footBool hM.keptBool hM.bool legal hc
    obtain ⟨hst2, hx2, hn2, hrbb⟩ := v_arrowP hst1 hrb hrb legal1 ha1
    obtain ⟨hst3, hx3, hn3, hres⟩ := v_arrowP hst2 (hrb.mono hx2) hrbb legal2 ha2
    exact ⟨B, hB, hst3, (hx1.trans hx2).trans hx3, hn3.trans (hn2.trans hn1), hres⟩

theorem v_piP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p dom body i : U32} {dE : Expr L.ζ 0 ps.length} {bE : Expr L.ζ 0 (ps.length + 1)}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hfresh : p ∉ ps)
    (hd : VRead L v S_drop g K₀ ps Γ dom dE)
    (hb : VRead L v S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc dE) body
      (by simpa [List.length_append] using bE))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.pi v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.pi v p dom body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (.forallE dE bE) :=
  v_pi hst hfresh hd hb (Layered.Check.verifier_pi_srcP hst.storeOK hst.levelsWF legal hcall).1

theorem v_lamP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p dom body i : U32} {dE : Expr L.ζ 0 ps.length} {bE : Expr L.ζ 0 (ps.length + 1)}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (hfresh : p ∉ ps)
    (hd : VRead L v S_drop g K₀ ps Γ dom dE)
    (hb : VRead L v S_drop g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc dE) body
      (by simpa [List.length_append] using bE))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.lam v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.lam v p dom body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ VRead L w S_drop g K₀ ps Γ i (.lam dE bE) :=
  v_lam hst hfresh hd hb (Layered.Check.verifier_lam_srcP hst.storeOK hst.levelsWF legal hcall).1

/-! ### 4. Master `Verifier.holds` → `Model.Native.ClosedCheck` bridge (Twin + masked) -/

private theorem holds_loop_denotes_aux {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {ctx : Slice (U32 × U32)} :
    ∀ (k : Nat) {pre : List (U32 × U32)}, pre.length = k → ∀ {Γ : Metalean.Ctx L.ζ 0 0 pre.length}
      {v w : native.Verifier} {ty lhs rhs pi l r : U32} {i : Usize}
      {T lhsE rhsE : Expr L.ζ 0 pre.length},
      pre = ctx.val.take i.val →
      i.val ≤ ctx.val.length →
      VState G Δ v →
      VTeles L v S_drop g K₀ pre Γ →
      VRead L v S_drop g K₀ (pre.map Prod.fst) (by simpa using Γ) ty (by simpa using T) →
      VRead L v S_drop g K₀ (pre.map Prod.fst) (by simpa using Γ) lhs (by simpa using lhsE) →
      VRead L v S_drop g K₀ (pre.map Prod.fst) (by simpa using Γ) rhs (by simpa using rhsE) →
      native.Verifier.holds_loop ctx v ty lhs rhs i = Result.ok (w, pi, l, r) →
      VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
      VRead L w S_drop g K₀ List.nil .nil pi (Γ.pi T) ∧
      VRead L w S_drop g K₀ List.nil .nil l (Γ.lam lhsE) ∧
      VRead L w S_drop g K₀ List.nil .nil r (Γ.lam rhsE) := by
  intro k
  induction k with
  | zero =>
    intro pre hk Γ v w ty lhs rhs pi l r i T lhsE rhsE hpre hle hst htele hty hlhs hrhs hcall
    cases htele with
    | nil =>
      have hi0 : i.val = 0 := by
        have := congrArg List.length hpre
        simp only [List.length_nil, List.length_take, Nat.min_eq_left hle] at this
        exact this.symm
      rw [native.Verifier.holds_loop.eq_def] at hcall
      have hnot : ¬ (i > 0#usize) := by change ¬ (0 < i.val); omega
      rw [ite_eq_right hnot] at hcall
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
      exact ⟨hst, VExt.refl _, rfl, hty, hlhs, hrhs⟩
    | snoc _ _ _ _ => simp at hk
  | succ k ih =>
    intro pre hk Γ v w ty lhs rhs pi l r i T lhsE rhsE hpre hle hst htele hty hlhs hrhs hcall
    cases htele with
    | nil => simp at hk
    | @snoc pre' Γ' p dom D htele' hfresh hp hdom =>
      have hk' : pre'.length = k := by simp at hk; omega
      have hlen : pre'.length + 1 = i.val := by
        have := congrArg List.length hpre
        simp only [List.length_append, List.length_singleton, List.length_take, Nat.min_eq_left hle] at this
        exact this
      have hpos : i > 0#usize := by change 0 < i.val; omega
      rw [native.Verifier.holds_loop.eq_def] at hcall
      rw [ite_eq_left hpos] at hcall
      obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
      have hi1val : i1.val = pre'.length := by
        rw [← Result.ok_injective hi1]
        have hsub := Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos
        change (UScalar.wrapping_sub i 1#usize).val = pre'.length
        rw [hsub]
        change i.val - 1 = pre'.length
        omega
      obtain ⟨⟨p', x'⟩, hidx1, hcall⟩ := bind_eq_ok hcall
      simp only [hidx1, bind_ok, uncurry_apply_pair] at hcall
      have hget : ctx.val[pre'.length]? = some (p, dom) := by
        have h1 : (ctx.val.take i.val)[pre'.length]? = some (p, dom) := by
          rw [← hpre]; simp
        rwa [List.getElem?_take_of_lt (by omega)] at h1
      have hidxEq : ctx.val[i1.val]? = some (p', x') := Layered.Terms.slice_index_usize_val hidx1
      rw [hi1val, hget] at hidxEq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hidxEq)
      obtain ⟨⟨pi1, v1⟩, hpi1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨l1, v2⟩, hl1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨r1, v3⟩, hr1, hcall⟩ := bind_eq_ok hcall
      have hread_heq : ∀ {ps₁ ps₂ : List U32} {Γ₁ : Metalean.Ctx L.ζ 0 0 ps₁.length}
          {Γ₂ : Metalean.Ctx L.ζ 0 0 ps₂.length} {e : U32}
          {E₁ : Expr L.ζ 0 ps₁.length} {E₂ : Expr L.ζ 0 ps₂.length},
          ps₁ = ps₂ → HEq Γ₁ Γ₂ → HEq E₁ E₂ →
          VRead L v S_drop g K₀ ps₁ Γ₁ e E₁ → VRead L v S_drop g K₀ ps₂ Γ₂ e E₂ := by
        intro ps₁ ps₂ Γ₁ Γ₂ e E₁ E₂ hps hΓ hE hr
        subst hps
        obtain rfl := eq_of_heq hΓ
        obtain rfl := eq_of_heq hE
        exact hr
      have hmap : (pre' ++ [(p, dom)]).map Prod.fst = pre'.map Prod.fst ++ [p] := by simp
      let T0 : Expr L.ζ 0 ((pre'.map Prod.fst).length + 1) := by simpa [List.length_append] using T
      let lhs0 : Expr L.ζ 0 ((pre'.map Prod.fst).length + 1) := by simpa [List.length_append] using lhsE
      let rhs0 : Expr L.ζ 0 ((pre'.map Prod.fst).length + 1) := by simpa [List.length_append] using rhsE
      have mkRead : ∀ {ps0 : List U32} {Γ0 : Metalean.Ctx L.ζ 0 0 ps0.length} {D0 : Expr L.ζ 0 ps0.length}
          {e : U32} {Γ_in : Metalean.Ctx L.ζ 0 0 ((pre' ++ [(p, dom)]).map Prod.fst).length}
          {E_in : Expr L.ζ 0 ((pre' ++ [(p, dom)]).map Prod.fst).length}
          (E0 : Expr L.ζ 0 (ps0.length + 1)),
          ps0 = pre'.map Prod.fst → HEq Γ0 Γ' → HEq D0 D →
          VRead L v S_drop g K₀ ((pre' ++ [(p, dom)]).map Prod.fst) Γ_in e E_in →
          HEq Γ_in (Γ'.snoc D) → HEq E_in E0 →
          VRead L v S_drop g K₀ (ps0 ++ [p])
            (by simpa [List.length_append] using Γ0.snoc D0)
            e (by simpa [List.length_append] using E0) := by
        intro ps0 Γ0 D0 e Γ_in E_in E0 hps0 hΓ0 hD0 hr hΓin hEin
        have hΓ2 : HEq (Γ'.snoc D)
            (by simpa [List.length_append] using Γ0.snoc D0 :
              Metalean.Ctx L.ζ 0 0 (ps0 ++ [p]).length) :=
          (by
            have h1 : ∀ {n : Nat} (h : pre'.length = n) (Γ1 : Metalean.Ctx L.ζ 0 0 n) (D1 : Expr L.ζ 0 n),
                HEq Γ1 Γ' → HEq D1 D → HEq (Γ1.snoc D1) (Γ'.snoc D) := by
              intro n h Γ1 D1 hΓ hD; subst h; obtain rfl := eq_of_heq hΓ; obtain rfl := eq_of_heq hD; rfl
            exact (h1 (by rw [hps0, List.length_map]) Γ0 D0 hΓ0 hD0).symm.trans
              (by simp [eq_mpr_eq_cast]))
        subst hps0
        exact hread_heq hmap (hΓin.trans hΓ2) (hEin.trans (by simp [eq_mpr_eq_cast])) hr
      have hty' := mkRead (Γ0 := by simpa using Γ') (D0 := by simpa using D) T0 rfl
        (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) hty
        (by simp [eq_mpr_eq_cast, cast_cast])
        ((by simp [eq_mpr_eq_cast] : HEq _ T).trans (by simp [T0, eq_mpr_eq_cast, eq_mp_eq_cast]))
      have hlhs' := mkRead (Γ0 := by simpa using Γ') (D0 := by simpa using D) lhs0 rfl
        (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) hlhs
        (by simp [eq_mpr_eq_cast, cast_cast])
        ((by simp [eq_mpr_eq_cast] : HEq _ lhsE).trans (by simp [lhs0, eq_mpr_eq_cast, eq_mp_eq_cast]))
      have hrhs' := mkRead (Γ0 := by simpa using Γ') (D0 := by simpa using D) rhs0 rfl
        (by simp [eq_mpr_eq_cast]) (by simp [eq_mpr_eq_cast]) hrhs
        (by simp [eq_mpr_eq_cast, cast_cast])
        ((by simp [eq_mpr_eq_cast] : HEq _ rhsE).trans (by simp [rhs0, eq_mpr_eq_cast, eq_mp_eq_cast]))
      obtain ⟨hst1, hx1, hn1, hpiRead⟩ := v_pi hst hfresh hdom hty' hpi1
      obtain ⟨hst2, hx2, hn2, hlRead⟩ := v_lam hst1 hfresh (hdom.mono hx1) (hlhs'.mono hx1) hl1
      obtain ⟨hst3, hx3, hn3, hrRead⟩ := v_lam hst2 hfresh (hdom.mono (hx1.trans hx2)) (hrhs'.mono (hx1.trans hx2)) hr1
      have hltCtx : pre'.length < ctx.val.length := by omega
      have hpre' : pre' = ctx.val.take i1.val := by
        have htake : ctx.val.take (pre'.length + 1) = ctx.val.take pre'.length ++ [ctx.val[pre'.length]'hltCtx] :=
          List.take_succ_eq_append_getElem hltCtx
        have h3 : pre' ++ [(p, dom)] = ctx.val.take pre'.length ++ [(p, dom)] := by
          rw [hpre, ← hlen, htake]
          congr 2
          exact Option.some.inj (by rw [← hget]; exact (List.getElem?_eq_getElem hltCtx).symm)
        rw [hi1val]
        exact List.append_inj_left' h3 rfl
      have hx123 := (hx1.trans hx2).trans hx3
      have hread_v3 : ∀ {E₁ E₂ : Expr L.ζ 0 (pre'.map Prod.fst).length} {e : U32},
          HEq E₁ E₂ →
          VRead L v3 S_drop g K₀ (pre'.map Prod.fst) (by simpa using Γ') e E₁ →
          VRead L v3 S_drop g K₀ (pre'.map Prod.fst) (by simpa using Γ') e E₂ := by
        intro E₁ E₂ e hE h; obtain rfl := eq_of_heq hE; exact h
      have hforall_heq : ∀ {n : Nat} (hn : pre'.length = n) {D1 : Expr L.ζ 0 n}
          {B1 : Expr L.ζ 0 (n + 1)} {B2 : Expr L.ζ 0 (pre'.length + 1)},
          HEq D1 D → HEq B1 B2 → HEq (Expr.forallE D1 B1) (Expr.forallE D B2) := by
        intro n hn D1 B1 B2 hD hB; subst hn; obtain rfl := eq_of_heq hD; obtain rfl := eq_of_heq hB; rfl
      have hlam_heq : ∀ {n : Nat} (hn : pre'.length = n) {D1 : Expr L.ζ 0 n}
          {B1 : Expr L.ζ 0 (n + 1)} {B2 : Expr L.ζ 0 (pre'.length + 1)},
          HEq D1 D → HEq B1 B2 → HEq (Expr.lam D1 B1) (Expr.lam D B2) := by
        intro n hn D1 B1 B2 hD hB; subst hn; obtain rfl := eq_of_heq hD; obtain rfl := eq_of_heq hB; rfl
      obtain ⟨hstw, hxw, hnw, hrPi, hrL, hrR⟩ :=
        ih hk' hpre' (by omega) hst3 (htele'.mono hx123)
          (hread_v3 ((hforall_heq (by simp) (cast_heq _ _) (cast_heq _ _)).trans (cast_heq _ _).symm) (hpiRead.mono (hx2.trans hx3)))
          (hread_v3 ((hlam_heq (by simp) (cast_heq _ _) (cast_heq _ _)).trans (cast_heq _ _).symm) (hlRead.mono hx3))
          (hread_v3 ((hlam_heq (by simp) (cast_heq _ _) (cast_heq _ _)).trans (cast_heq _ _).symm) hrRead)
          hcall
      have hPiEq : ∀ {n : Nat} (hn : pre'.length + 1 = n) (Γ1 : Metalean.Ctx L.ζ 0 0 n) (T1 : Expr L.ζ 0 n)
          (T2 : Expr L.ζ 0 (pre'.length + 1)),
          HEq Γ1 (Γ'.snoc D) → HEq T1 T2 → Γ'.pi (.forallE D T2) = Γ1.pi T1 := by
        intro n hn Γ1 T1 T2 hΓ hT; subst hn; obtain rfl := eq_of_heq hΓ; obtain rfl := eq_of_heq hT; rfl
      have hLamEq : ∀ {n : Nat} (hn : pre'.length + 1 = n) (Γ1 : Metalean.Ctx L.ζ 0 0 n) (B1 : Expr L.ζ 0 n)
          (B2 : Expr L.ζ 0 (pre'.length + 1)),
          HEq Γ1 (Γ'.snoc D) → HEq B1 B2 → Γ'.lam (.lam D B2) = Γ1.lam B1 := by
        intro n hn Γ1 B1 B2 hΓ hB; subst hn; obtain rfl := eq_of_heq hΓ; obtain rfl := eq_of_heq hB; rfl
      exact ⟨hstw, hx123.trans hxw, hnw.trans (hn3.trans (hn2.trans hn1)),
        (hPiEq (by simp) _ T _ (cast_heq _ _) (cast_heq _ _).symm) ▸ hrPi,
        (hLamEq (by simp) _ lhsE _ (cast_heq _ _) (cast_heq _ _).symm) ▸ hrL,
        (hLamEq (by simp) _ rhsE _ (cast_heq _ _) (cast_heq _ _).symm) ▸ hrR⟩

/-- `holds_loop` abstracts every placeholder in `ctx` from right to left, producing closed
handles `(pi, l, r)` that denote `(Γ.pi T, Γ.lam lhsE, Γ.lam rhsE)` in `L` under `List.nil`. -/
theorem holds_loop_denotes {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {ctx : Slice (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.val.length}
    {ty lhs rhs pi l r : U32} {T lhsE rhsE : Expr L.ζ 0 ctx.val.length}
    (hst : VState G Δ v)
    (htele : VTeles L v S_drop g K₀ ctx.val Γ)
    (hty : VRead L v S_drop g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) ty (by simpa using T))
    (hlhs : VRead L v S_drop g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) lhs (by simpa using lhsE))
    (hrhs : VRead L v S_drop g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) rhs (by simpa using rhsE))
    (hcall : native.Verifier.holds_loop ctx v ty lhs rhs (Slice.len ctx) = Result.ok (w, pi, l, r)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧
    VRead L w S_drop g K₀ List.nil .nil pi (Γ.pi T) ∧
    VRead L w S_drop g K₀ List.nil .nil l (Γ.lam lhsE) ∧
    VRead L w S_drop g K₀ List.nil .nil r (Γ.lam rhsE) :=
  holds_loop_denotes_aux ctx.val.length rfl (by simp [Slice.len]) (Nat.le_refl _) hst htele hty hlhs hrhs hcall

private theorem schema_typeP {W : Layered.Nbe.World} {o : Option Leap.Statement.InputId}
    {G : Ghost} {Δ : Layered.Nbe.Ctx} {en en' : nbe.Engine} {pi level : U32}
    {q rest : Cursor pureSignature}
    (inv : Inv W G Δ en)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_decl_type en pi).eval
      (Twin.Body.Kernel.nbe.Engine.check_decl_type en pi).entry q = .ok ((.Ok level, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ ∃ τ u, ∀ Δ', ScopeFrame G'.locals Δ Δ' →
      Derives W Δ' (.infer .full CEnv.empty pi τ) ∧ Derives W Δ' (.whnf τ (.sort u)) := by
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_type.eq_body] at run
  obtain ⟨⟨inner, mid⟩, _, teleRun, _, run⟩ := body_bind_legal legal run
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP run
  obtain ⟨G', post, evidence, -⟩ := workerTelescope_soundP inv legal teleRun
  obtain ⟨τ, u, -, infers, normalizes⟩ := evidence level rfl
  have allowed : (evalOrigin W Δ G.handles nbe.ROOT pi).Allows Δ :=
    evalOrigin_allows_of_env (by rw [inv.cache.substRootsOrigin.1]; trivial)
  exact ⟨G', post, τ, u, fun frame scope => ⟨ScopedEvidence.replay post.inv.frame.scopeEntry
    infers allowed frame scope, Evidence.replay normalizes allowed frame scope⟩⟩

private theorem schema_valueP {W : Layered.Nbe.World} {o : Option Leap.Statement.InputId}
    {G : Ghost} {Δ : Layered.Nbe.Ctx} {en en' : nbe.Engine} {l pi : U32}
    {q rest : Cursor pureSignature}
    (inv : Inv W G Δ en)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.check_decl_value en l pi).eval
      (Twin.Body.Kernel.nbe.Engine.check_decl_value en l pi).entry q = .ok ((.Ok true, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧
      ∀ Δ', ScopeFrame G'.locals Δ Δ' → Derives W Δ' (.checkValue true CEnv.empty l pi) := by
  rw [Twin.Body.Kernel.nbe.Engine.check_decl_value.eq_body] at run
  obtain ⟨⟨inner, mid⟩, _, valRun, _, run⟩ := body_bind_legal legal run
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP run
  obtain ⟨G', post, checked, -⟩ := workerCheckValue_soundP inv legal valRun
  exact ⟨G', post, ScopedEvidence.replay post.inv.frame.scopeEntry (checked rfl) rfl⟩

private theorem schema_evalP {W : Layered.Nbe.World} {o : Option Leap.Statement.InputId}
    {G : Ghost} {Δ : Layered.Nbe.Ctx} {en en' : nbe.Engine} {e : U32} {val : nbe.V}
    {q rest : Cursor pureSignature}
    (inv : Inv W G Δ en)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.eval_term en e).eval
      (Twin.Body.Kernel.nbe.Engine.eval_term en e).entry q = .ok ((.Ok val, en'), rest)) :
    ∃ G' a, EnginePost W G Δ en en' G' ∧
      ReadsVal (EngineRd en') val a ∧ a.Below en'.d.val ∧
      (G'.handles.val val).Allows Δ ∧
      Layered.Check.Replays W G'.locals Δ (.eval CEnv.empty e a) := by
  rw [Twin.Body.Kernel.nbe.Engine.eval_term.eq_body] at run
  obtain ⟨⟨inner, mid⟩, _, evalRun, _, run⟩ := body_bind_legal legal run
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP run
  have root : EnvRep (EngineRd en) nbe.ROOT CEnv.empty := envRep_root_id inv.cache.substRoots
  have rootAllows : (G.handles.env nbe.ROOT).Allows Δ := by rw [inv.cache.substRootsOrigin.1]; trivial
  obtain ⟨G', post, a, rd, bound, usable, ev⟩ :=
    Knot.engine_eval_soundP W o q legal inv root CEnv.Below.root rootAllows (bodyAt_of evalRun)
  have allowed' : (evalOrigin W Δ G'.handles nbe.ROOT e).Allows Δ :=
    evalOrigin_allows_of_env (by rw [post.ghost.envOrigin root]; exact rootAllows)
  refine ⟨G', a, post, rd, by rw [post.sameD]; exact bound _ CEnv.Below.root,
    usable Δ allowed', fun Δ' hf => ?_⟩
  exact ev Δ' hf.1 (Layered.Check.LocalOrigin.refines_dep allowed' Δ' hf.2.2.2.2.2)

private theorem schema_types_agreeP {W : Layered.Nbe.World} {o : Option Leap.Statement.InputId}
    {G : Ghost} {Δ : Layered.Nbe.Ctx} {en en' : nbe.Engine} {x y : nbe.V} {ax ay : CVal}
    {q rest : Cursor pureSignature}
    (inv : Inv W G Δ en)
    (rx : ReadsVal (EngineRd en) x ax) (ry : ReadsVal (EngineRd en) y ay)
    (bx : ax.Below en.d.val) (by' : ay.Below en.d.val)
    (axA : (G.handles.val x).Allows Δ) (ayA : (G.handles.val y).Allows Δ)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.nbe.Engine.types_agree en x y).eval
      (Twin.Body.Kernel.nbe.Engine.types_agree en x y).entry q = .ok ((.Ok true, en'), rest)) :
    ∃ G', EnginePost W G Δ en en' G' ∧ Layered.Check.ConvReplays W G'.locals Δ ax ay := by
  rw [Twin.Body.Kernel.nbe.Engine.types_agree.eq_body] at run
  obtain ⟨⟨inner, mid⟩, _, convRun, _, run⟩ := body_bind_legal legal run
  obtain ⟨rfl, rfl⟩ := workerVerdict_ok_eqP run
  obtain ⟨G', post, conv⟩ :=
    Knot.engine_conv_entry_soundP W o q legal inv rx ry bx by' axA ayA (bodyAt_of convRun)
  have hjoin : ((G.handles.val x).join (G.handles.val y)).Allows Δ :=
    Layered.Check.LocalOrigin.join_allows axA ayA
  refine ⟨G', post, fun Δ' hf => ?_⟩
  exact conv rfl Δ' hf.1 (Layered.Check.LocalOrigin.refines_dep hjoin Δ' hf.2.2.2.2.2)

/-- Twin counterpart of `SchemaCert.holds_certificate`: decomposes a positive Twin run of
`Twin.Body.Kernel.native.Verifier.holds` into its source `holds_loop` equation, an `EnginePost`,
and a `SchemaCert` at `built.en`'s world. -/
theorem holds_certificateP {v out : native.Verifier} {ctx : Slice (U32 × U32)}
    {ty lhs rhs : U32} {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (store : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope)
    (levels : LevelArenaWF v.en.t.u.levels)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (call : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = .ok ((some (), out), rest)) :
    ∃ built pi l r,
      native.Verifier.holds_loop ctx v ty lhs rhs (Slice.len ctx) = Result.ok (built, pi, l, r) ∧
      out = { built with en := out.en } ∧
      ∀ W G Δ, Inv W G Δ built.en →
        ∃ G', EnginePost W G Δ built.en out.en G' ∧
          Layered.Check.SchemaCert W G'.locals Δ pi l r := by
  obtain ⟨built, pi, l, r, level, checkedType, checkedLhs, afterWrap, afterType, afterLhs,
    wrapRun, typeRun, lhsRun, houtEq, tail⟩ := Layered.Check.nativeHolds_positive_callsP call
  have wrapSrc := Layered.Check.verifier_holds_loop_srcP store levels legal wrapRun
  obtain ⟨_, cut0⟩ := body_prefix _ _ wrapRun
  have legal1 := allReplies_suffix (cut0 ▸ legal)
  obtain ⟨_, cut1⟩ := body_prefix _ _ typeRun
  have legal2 := allReplies_suffix (cut1 ▸ legal1)
  obtain ⟨_, cut2⟩ := body_prefix _ _ lhsRun
  have legal3 := allReplies_suffix (cut2 ▸ legal2)
  refine ⟨built, pi, l, r, wrapSrc, houtEq, ?_⟩
  intro W G Δ inv
  obtain ⟨Gt, pt, τ, sort, typed⟩ := schema_typeP inv legal1 typeRun
  obtain ⟨Gl, pl, left⟩ := schema_valueP pt.inv legal2 lhsRun
  rcases tail with ⟨same, henEq, -⟩ |
    ⟨checkedRhs, valL, evalL, valR, evalR, afterRhs, afterEvalL, afterEvalR,
     -, rhsRun, evalLRun, evalRRun, agreeRun⟩
  · rw [henEq]
    exact ⟨Gl, pt.trans pl, ⟨τ, sort, Layered.Check.replay_mono_and pl.ghost.locals typed⟩, left, .inl same⟩
  · obtain ⟨_, cut3⟩ := body_prefix _ _ rhsRun
    have legal4 := allReplies_suffix (cut3 ▸ legal3)
    obtain ⟨_, cut4⟩ := body_prefix _ _ evalLRun
    have legal5 := allReplies_suffix (cut4 ▸ legal4)
    obtain ⟨_, cut5⟩ := body_prefix _ _ evalRRun
    have legal6 := allReplies_suffix (cut5 ▸ legal5)
    obtain ⟨Gr, pr, right⟩ := schema_valueP pl.inv legal3 rhsRun
    obtain ⟨GeL, a, peL, rdA, bA, allowA, repA⟩ := schema_evalP pr.inv legal4 evalLRun
    obtain ⟨GeR, b, peR, rdB, bB, allowB, repB⟩ := schema_evalP peL.inv legal5 evalRRun
    have rdA' : ReadsVal (EngineRd evalR) valL a := rdA.mono peR.ext
    have bA' : a.Below evalR.d.val := by rw [peR.sameD]; exact bA
    have allowA' : (GeR.handles.val valL).Allows Δ := by
      rw [peR.ghost.valOrigin rdA]; exact allowA
    obtain ⟨Gf, pf, conv⟩ := schema_types_agreeP peR.inv rdA' rdB bA' bB allowA' allowB legal6 agreeRun
    have pLR := peR.trans pf
    have pEval := peL.trans pLR
    have pAfterR := pr.trans pEval
    have pAfterL := pl.trans pAfterR
    exact ⟨Gf, pt.trans pAfterL,
      ⟨τ, sort, Layered.Check.replay_mono_and pAfterL.ghost.locals typed⟩,
      Layered.Nbe.Physical.replay_mono pAfterR.ghost.locals left,
      .inr ⟨Layered.Nbe.Physical.replay_mono pEval.ghost.locals right, a, b,
        Layered.Check.Replays.mono repA (WorldExtends.refl W) pLR.ghost.locals,
        Layered.Check.Replays.mono repB (WorldExtends.refl W) pf.ghost.locals, conv⟩⟩

/-- Strengthen a `SchemaCert` from the physical world `W` to the masked sub-world `W₀`
using `StrengthenCore.derives_strengthen_stage1` on closed clean inputs (`pi`, `l`, `r`). -/
theorem schemaCert_strengthen {W₀ W : Layered.Nbe.World} {S_drop : U32 → Bool}
    {T : LocalTable} {Δ : Layered.Nbe.Ctx} {pi l r : U32}
    (hSub : Layered.Check.WorldSubClosed W₀ W S_drop)
    (hKnown : Layered.Check.KnownClean W₀ S_drop)
    (hEmpty : ∀ lid, T Δ.context lid = none)
    (hCert : Layered.Check.SchemaCert W T Δ pi l r)
    (hPi : Layered.Check.CleanTerm W₀ S_drop (fun _ => False) pi)
    (hL : Layered.Check.CleanTerm W₀ S_drop (fun _ => False) l)
    (hR : Layered.Check.CleanTerm W₀ S_drop (fun _ => False) r) :
    Layered.Check.SchemaCert W₀ T Δ pi l r := by
  have mkLocSub : ∀ {Δ' : Layered.Nbe.Ctx}, FrameCurrent Δ' T → Δ'.context = Δ.context →
      Layered.Check.LocalsSubClosed W₀ S_drop (fun _ => False) Δ' Δ' := by
    intro Δ' hfc hctx
    have hnl : ∀ lid, Δ'.locals lid = none := fun lid => by rw [hfc lid, hctx, hEmpty lid]
    exact
      { depth_eq := rfl, params_eq := rfl, scope_eq := rfl, unsafe_eq := rfl,
        partial_eq := rfl, context_eq := rfl,
        index_closed := (fun lid _ h _ => by rw [hnl lid] at h; cases h),
        clean_ty := (fun lid _ h _ => by rw [hnl lid] at h; cases h),
        clean_val := (fun lid _ _ h _ _ => by rw [hnl lid] at h; cases h) }
  have hEmptyClean : ∀ e, Layered.Check.CleanEnvFor W₀ S_drop (fun _ => False) e CEnv.empty :=
    fun _ => trivial
  obtain ⟨⟨τ, u, hTy⟩, hLeft, hTail⟩ := hCert
  refine ⟨⟨Layered.Check.maskVal W₀ S_drop (fun _ => False) τ, u, fun Δ' hf => ?_⟩,
    fun Δ' hf => ?_, ?_⟩
  · have hLS := mkLocSub hf.1 hf.2.1
    obtain ⟨hInf, hWhnf⟩ := hTy Δ' hf
    obtain ⟨cτ, hInf₀⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown hInf hLS ⟨hEmptyClean pi, hPi⟩
    obtain ⟨_, hWhnf₀⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown hWhnf hLS cτ
    exact ⟨by simpa [Layered.Check.maskForm, Layered.Check.maskEnv, Layered.Check.maskCells, CEnv.empty] using hInf₀,
      by simpa [Layered.Check.maskForm, Layered.Check.maskVal] using hWhnf₀⟩
  · have hLS := mkLocSub hf.1 hf.2.1
    obtain ⟨_, hChk₀⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown (hLeft Δ' hf) hLS
      ⟨hEmptyClean l, hEmptyClean pi, hL, hPi⟩
    simpa [Layered.Check.maskForm, Layered.Check.maskEnv, Layered.Check.maskCells, CEnv.empty] using hChk₀
  · rcases hTail with rfl | ⟨hRight, a, b, hEvalL, hEvalR, hConv⟩
    · exact .inl rfl
    · refine .inr ⟨fun Δ' hf => ?_,
        Layered.Check.maskVal W₀ S_drop (fun _ => False) a,
        Layered.Check.maskVal W₀ S_drop (fun _ => False) b,
        fun Δ' hf => ?_, fun Δ' hf => ?_, fun Δ' hf => ?_⟩
      · have hLS := mkLocSub hf.1 hf.2.1
        obtain ⟨_, hChk₀⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown (hRight Δ' hf) hLS
          ⟨hEmptyClean r, hEmptyClean pi, hR, hPi⟩
        simpa [Layered.Check.maskForm, Layered.Check.maskEnv, Layered.Check.maskCells, CEnv.empty] using hChk₀
      · have hLS := mkLocSub hf.1 hf.2.2.2.2.2
        obtain ⟨_, hEv₀⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown (hEvalL Δ' hf) hLS
          ⟨hEmptyClean l, hL⟩
        simpa [Layered.Check.maskForm, Layered.Check.maskEnv, Layered.Check.maskCells, CEnv.empty] using hEv₀
      · have hLS := mkLocSub hf.1 hf.2.2.2.2.2
        obtain ⟨_, hEv₀⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown (hEvalR Δ' hf) hLS
          ⟨hEmptyClean r, hR⟩
        simpa [Layered.Check.maskForm, Layered.Check.maskEnv, Layered.Check.maskCells, CEnv.empty] using hEv₀
      · have hLS := mkLocSub hf.1 hf.2.2.2.2.2
        obtain ⟨ca, _⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown (hEvalL Δ' hf) hLS
          ⟨hEmptyClean l, hL⟩
        obtain ⟨cb, _⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown (hEvalR Δ' hf) hLS
          ⟨hEmptyClean r, hR⟩
        rcases hConv Δ' hf with h1 | h2
        · obtain ⟨_, h1₀⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown h1 hLS ⟨ca, cb⟩
          exact .inl (by simpa [Layered.Check.maskForm] using h1₀)
        · obtain ⟨_, h2₀⟩ := Layered.Check.derives_strengthen_stage1 hSub hKnown h2 hLS ⟨cb, ca⟩
          exact .inr (by simpa [Layered.Check.maskForm] using h2₀)

/-- Lift a `WorldAgreesC` witness from footprint root `K₀` to any predicate `K₁` whose members
all lie in `CFootprint W g K₀`. -/
theorem worldAgreesC_weaken_keys {W : Layered.Nbe.World} {g : GenContextC} {K₀ K₁ : U32 → Prop}
    {L : LogicalWorld} (hL : WorldAgreesC W g K₀ L)
    (hsub : ∀ c, K₁ c → CFootprint W g K₀ c) :
    WorldAgreesC W g K₁ L := by
  have footSub : ∀ {n}, CFootprint W g K₁ n → CFootprint W g K₀ n := by
    intro n h
    induction h with
    | ofKey hk => exact hsub _ hk
    | ofSpelling hs => exact .ofSpelling hs
    | step _ he ih => exact .step ih he
  exact
    { declSound := hL.declSound
      resolveSafe := hL.resolveSafe
      resolvesSafeFoot := fun n d hf => hL.resolvesSafeFoot n d (footSub hf)
      spellingsAgree := hL.spellingsAgree
      knownMatch := hL.knownMatch
      nodesAgree := hL.nodesAgree
      nodesAgreeInv := hL.nodesAgreeInv
      ctorCoordKind := hL.ctorCoordKind
      srcLevelsAgree := hL.srcLevelsAgree
      levelsAgree := hL.levelsAgree
      reservedBuiltins := hL.reservedBuiltins
      nativeSound := hL.nativeSound
      propProjMotiveOK := hL.propProjMotiveOK }

/-- Master Twin schema bridge (`Twin.Body.Kernel.native.Verifier.holds` → `Model.Native.ClosedCheck`):
combines `holds_certificateP`, `holds_loop_denotes`, `schemaCert_strengthen`, and
`SchemaClosed.schemaCert_at_readings` on `maskedNatFree`. -/
theorem holds_closedCheckP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.val.length}
    {ty lhs rhs : U32} {T lhsE rhsE : Expr L.ζ 0 ctx.val.length}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (htele : VTeles L v S_drop g K₀ ctx.val Γ)
    (hty : VRead L v S_drop g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) ty (by simpa using T))
    (hlhs : VRead L v S_drop g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) lhs (by simpa using lhsE))
    (hrhs : VRead L v S_drop g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) rhs (by simpa using rhsE))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next ∧ ClosedCheck L.E Γ T lhsE rhsE := by
  obtain ⟨built, pi, l, r, wrapSrc, hwEq, certOfInv⟩ :=
    holds_certificateP hst.storeOK hst.levelsWF legal hcall
  obtain ⟨hstB, hxB, hnB, hPiR, hLR, hRR⟩ := holds_loop_denotes hst htele hty hlhs hrhs wrapSrc
  have hWB := hst.vworld_mono hW hxB
  obtain ⟨G', post, certPhys⟩ := certOfInv _ G Δ hstB.inv
  obtain ⟨rows, stB⟩ := hstB.vs
  have hWeq : natFreeWorld built.en.t built.en.env built.en.known =
      Layered.Check.natFree (Layered.Check.engineWorld built.en) :=
    natFreeWorld_eq_natFree_engineWorld stB.envOK.table
  have hWout : Layered.Check.engineWorld w.en = Layered.Check.engineWorld built.en := by
    rw [Layered.Check.engineWorld_eq_staticWorld post.sameT post.sameEnv post.sameSynContext post.sameKnown,
      Layered.Check.engineWorld_eq_staticWorld rfl rfl rfl rfl]
  have stW : Layered.Check.VerifierState rows G' Δ w.en := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hWout, ← hWeq]; exact post.inv
    · rw [post.sameT]; exact stB.store
    · rw [post.sameT]; exact stB.levels
    · rw [post.sameT]; exact stB.inst
    · rw [post.sameT, post.sameEnv, post.sameSynContext]; exact stB.envOK
    · rw [post.sameEnv, post.sameSynContext, post.sameKnown]; exact stB.known
    · rw [post.sameDeclMeta, post.sameEnv]; exact stB.declMeta
    · rw [post.samePacked]; exact stB.noNodes.1
    · rw [post.sameExtra]; exact stB.noNodes.2
    · rw [post.sameLocalsVec]; exact stB.noLocals
  have hstW : VState G' Δ w := by
    refine ⟨⟨rows, stW⟩, ?_, hstB.closed, ?_, ?_⟩
    · rw [post.sameT, post.sameEnv, post.sameKnown]; exact hstB.declsIn
    · rw [post.sameT]; exact hstB.levelZero
    · rw [post.sameT, show w.one = built.one by rw [hwEq]]; exact hstB.levelOne
  have hxBW : VExt built w :=
    ⟨fun i nd hi => by rw [post.sameT]; exact hi,
     by rw [post.sameT], post.sameEnv, post.sameSynContext, post.sameKnown,
     by rw [hwEq], by rw [hwEq], by rw [hwEq], by rw [hwEq], by rw [hwEq],
     by rw [hwEq]⟩
  obtain ⟨knW, hExtB, hSubB, hCleanB, hAgB⟩ := hWB.world
  have hcertMasked := schemaCert_mono_known hExtB
    (schemaCert_strengthen (worldSubClosed_of_knownExtends hExtB hSubB)
      (knownClean_of_knownExtends hExtB hCleanB) stW.empty_table certPhys
      hPiR.cleanTerm_nil hLR.cleanTerm_nil hRR.cleanTerm_nil)
  have hAgreesK := worldAgreesC_weaken_keys hAgB (K₁ := fun c =>
      CTermNames (maskedNatFreeAt built S_drop knW).node pi c ∨
      CTermNames (maskedNatFreeAt built S_drop knW).node l c ∨
      CTermNames (maskedNatFreeAt built S_drop knW).node r c) fun c hc => by
    rcases hc with h1 | h2 | h3
    · exact cfootprint_of_known_eq.mpr (hPiR.2.2.2.1 c h1).1
    · exact cfootprint_of_known_eq.mpr (hLR.2.2.2.1 c h2).1
    · exact cfootprint_of_known_eq.mpr (hRR.2.2.2.1 c h3).1
  have hpsL : (withTerms L built.en.t).ps = Δ.params := by
    change L.ps = Δ.params; rw [hW.psEmpty, hst.closed.1]
  have hps0 : L.ps.length = 0 := by rw [hW.psEmpty]; rfl
  have hCC : ClosedCheck L.E Γ T lhsE rhsE := by
    have hpsEq : L.ps = [] := hW.psEmpty
    rcases L with ⟨ζ, E, hE, K, pre, B, nodes, srcLevels, ps, hnodup, unsafe_⟩
    dsimp only at hpsEq hAgreesK hPiR hLR hRR hpsL hps0 ⊢
    subst hpsEq
    obtain ⟨hType, hConv⟩ := Layered.Check.schemaCert_at_readings hcertMasked stW.empty_table
      hst.closed.2.1 hpsL hW.safe hAgreesK hPiR.2.2.2.2.2.1 hLR.2.2.2.2.2.1 hRR.2.2.2.2.2.1
    exact ⟨hType, hConv⟩
  exact ⟨G', hstW, hxB.trans hxBW, (show w.next = built.next by rw [hwEq]).trans hnB, hCC⟩

/-! ### Extracting safety & arity of a constant checked in a positive `Verifier.holds` -/

/-- A constant handle `c` appearing with `k` universe arguments in an application/lambda/pi spine
of a checked term `e` (excluding lambda domains so `checkValueLamSame` stays sound). -/
inductive SchemaConstArity (nodes : U32 → Option expr_ast.Node) (c : U32) (k : Nat) :
    U32 → Prop where
  | const {e us} : nodes e = some (.Const c us) → (UniverseArgs.toList us).length = k →
      SchemaConstArity nodes c k e
  | fn {e f a} : nodes e = some (.App f a) → SchemaConstArity nodes c k f → SchemaConstArity nodes c k e
  | arg {e f a} : nodes e = some (.App f a) → SchemaConstArity nodes c k a → SchemaConstArity nodes c k e
  | body {e a b} : nodes e = some (.Lam a b) → SchemaConstArity nodes c k b → SchemaConstArity nodes c k e
  | piDom {e a b} : nodes e = some (.Pi a b) → SchemaConstArity nodes c k a → SchemaConstArity nodes c k e
  | piBody {e a b} : nodes e = some (.Pi a b) → SchemaConstArity nodes c k b → SchemaConstArity nodes c k e

private theorem schemaConstArity_lam_body {node c k f a b}
    (lam : node f = some (.Lam a b)) (used : SchemaConstArity node c k f) :
    SchemaConstArity node c k b := by
  cases used <;> simp_all

private theorem world_args_length {W : Layered.Nbe.World} {us : expr_ast.universe_args.UniverseArgs}
    {ls : List Lvl} (h : W.args us = some ls) : ls.length = (UniverseArgs.toList us).length := by
  unfold World.args at h
  have aux : ∀ (xs : List U32) (ls : List Lvl), xs.mapM W.level = some ls → ls.length = xs.length := by
    intro xs
    induction xs with
    | nil => intro ls h; simp at h; subst h; rfl
    | cons x xs ih =>
      intro ls h
      cases h1 : W.level x with
      | none => simp [List.mapM_cons, h1] at h
      | some l =>
        cases h2 : xs.mapM W.level with
        | none => simp [List.mapM_cons, h1, h2] at h
        | some ls' =>
          simp only [List.mapM_cons, h1, h2, Option.pure_def, Option.bind_eq_bind,
            Option.bind_some, Option.some.injEq] at h
          subst h
          simp [ih ls' h2]
  exact aux _ _ h

private def SchemaConstSafeProp (W : Layered.Nbe.World) (Δ : Layered.Nbe.Ctx) (c : U32) (k : Nat) :
    Form → Prop
  | .infer .full _ e _ =>
      Δ.unsafe_ = false → SchemaConstArity W.node c k e →
      ∃ d, W.decl c = some d ∧ d.Safe ∧ d.params.length = k
  | .checkValue _ _ e _ =>
      Δ.unsafe_ = false → SchemaConstArity W.node c k e →
      ∃ d, W.decl c = some d ∧ d.Safe ∧ d.params.length = k
  | _ => True

private theorem schemaConstArity_app {node c k e f a}
    (app : node e = some (.App f a)) (used : SchemaConstArity node c k e) :
    SchemaConstArity node c k f ∨ SchemaConstArity node c k a := by
  cases used with
  | fn hc hf => rw [app] at hc; cases hc; exact .inl hf
  | arg hc ha => rw [app] at hc; cases hc; exact .inr ha
  | _ => simp only [app, Option.some.injEq, reduceCtorEq] at *

private theorem schemaConstArity_node {node c k e n}
    (cell : node e = some n) (used : SchemaConstArity node c k e) :
    match n with
    | .Const .. | .Lam .. | .Pi .. | .App .. => True
    | _ => False := by
  cases used <;> simp_all <;> subst n <;> exact True.intro

private theorem schema_const_safe {W Δ form c k} (derivation : Derives W Δ form) :
    SchemaConstSafeProp W Δ c k form := by
  induction derivation <;> try exact True.intro
  case inferConst hnode hargs hdecl hlen hfull _ _ =>
    cases ‹Grade› with
    | full =>
      intro huns used
      cases used with
      | const hc hkl =>
        rw [hnode] at hc
        obtain ⟨rfl, rfl⟩ := expr_ast.Node.Const.inj (Option.some.inj hc)
        exact ⟨_, hdecl, (hfull rfl).1 huns, hlen.trans ((world_args_length hargs).trans hkl)⟩
      | _ => simp [hnode] at *
    | io => trivial
  case inferAgree ih => cases ‹Grade› <;> exact ih
  case checkValueBase ih _ _ _ => exact ih
  case checkValueLamSame hnode _ _ _ _ _ _ ih => exact fun hu h => ih hu (schemaConstArity_lam_body hnode h)
  case checkValueLamDiff hnode _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact fun hu h => ih hu (schemaConstArity_lam_body hnode h)
  case appFullLamClosed h1 h2 _ _ _ _ _ _ _ _ _ _ _ _ _ ihB ihA _ _ =>
    intro huns used
    exact (schemaConstArity_app h1 used).elim
      (fun hf => ihB huns (schemaConstArity_lam_body h2 hf)) (ihA huns)
  case appFullUses h1 _ _ _ _ _ _ _ _ _ ihF _ _ ihA _ _ _ _ =>
    exact fun hu h => (schemaConstArity_app h1 h).elim (ihF hu) (ihA hu)
  case appFullAvoids h1 _ _ _ _ _ _ _ _ _ ihF _ _ ihA _ _ _ =>
    exact fun hu h => (schemaConstArity_app h1 h).elim (ihF hu) (ihA hu)
  case lamFull hnode _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact fun hu h => ih hu (schemaConstArity_lam_body hnode h)
  case inferPi hnode _ _ _ _ _ _ _ ihD _ _ ihB _ =>
    cases ‹Grade› with
    | io => exact True.intro
    | full =>
      intro hu used
      cases used with
      | piDom hc h => rw [hnode] at hc; cases hc; exact ihD hu h
      | piBody hc h => rw [hnode] at hc; cases hc; exact ihB hu h
      | _ => simp only [hnode, Option.some.injEq, reduceCtorEq] at *
  case letFull hnode _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact fun _ h => False.elim (schemaConstArity_node hnode h)
  case inferBound hnode _ _ _ =>
    cases ‹Grade› with
    | io => exact True.intro
    | full => exact fun _ h => False.elim (schemaConstArity_node hnode h)
  case inferFree hnode _ _ =>
    cases ‹Grade› with
    | io => exact True.intro
    | full => exact fun _ h => False.elim (schemaConstArity_node hnode h)
  case inferSort hnode _ _ =>
    cases ‹Grade› with
    | io => exact True.intro
    | full => exact fun _ h => False.elim (schemaConstArity_node hnode h)
  case inferStr hnode _ _ =>
    cases ‹Grade› with
    | io => exact True.intro
    | full => exact fun _ h => False.elim (schemaConstArity_node hnode h)
  case inferNat hnode _ _ =>
    cases ‹Grade› with
    | io => exact True.intro
    | full => exact fun _ h => False.elim (schemaConstArity_node hnode h)
  case inferProj hnode _ _ _ _ _ _ =>
    cases ‹Grade› with
    | io => exact True.intro
    | full => exact fun _ h => False.elim (schemaConstArity_node hnode h)

theorem schemaConstArity_mono {nodes nodes' : U32 → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {c k e}
    (h : SchemaConstArity nodes c k e) : SchemaConstArity nodes' c k e := by
  induction h with
  | const hc hlen => exact .const (hn _ _ hc) hlen
  | fn hc _ ih => exact .fn (hn _ _ hc) ih
  | arg hc _ ih => exact .arg (hn _ _ hc) ih
  | body hc _ ih => exact .body (hn _ _ hc) ih
  | piDom hc _ ih => exact .piDom (hn _ _ hc) ih
  | piBody hc _ ih => exact .piBody (hn _ _ hc) ih

private theorem schemaConstArity_apps_loop {c k} :
    ∀ (iter : core.slice.iter.Iter U32) (t0 : term.Terms) (f0 : U32) (res : U32 × term.Terms),
      term.Terms.apps_loop iter t0 f0 = Result.ok res →
      Layered.Terms.StoreOK t0.u.levels t0.scope →
      f0.val < termLen t0.scope →
      (∀ x ∈ iter.slice.val.drop iter.i, x.val < termLen t0.scope) →
      (SchemaConstArity (fun x => termCell t0.scope x.val) c k f0 ∨
        ∃ a ∈ iter.slice.val.drop iter.i, SchemaConstArity (fun x => termCell t0.scope x.val) c k a) →
      SchemaConstArity (fun x => termCell res.2.scope x.val) c k res.1 := by
  partial_induct term.Terms.apps_loop
  intro loop ih iter t0 f0 res hcall hst hf0 hxs hsc
  obtain ⟨⟨opt, iter1⟩, hnext, hcall⟩ := bind_eq_ok hcall
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  · rename_i hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨⟨f1, t1⟩, happ, hcall⟩ := bind_eq_ok hcall
    obtain ⟨rf0, hrf0⟩ := hst.terms.decodes f0 hf0
    have haLt : iter.slice.val[iter.i].val < termLen t0.scope :=
      hxs _ (by rw [hdrop]; exact List.mem_cons_self)
    obtain ⟨ra, hra⟩ := hst.terms.decodes iter.slice.val[iter.i] haLt
    obtain ⟨hst1, hcell1, -, hraw1⟩ := Layered.Terms.node_raw (n := .App f0 iter.slice.val[iter.i])
      hst.terms.store ⟨rf0, ra, rfl, hrf0, hra⟩ happ
    obtain ⟨hst1Full, -, -, -⟩ := Layered.Terms.terms_node_store_ok hst happ
    have hcellF1 : termCell t1.scope f1.val = some (.App f0 iter.slice.val[iter.i]) :=
      terms_node_cell_app hst.terms.store happ
    have hsc1 : SchemaConstArity (fun x => termCell t1.scope x.val) c k f1 ∨
        ∃ a ∈ iter.slice.val.drop (iter.i + 1), SchemaConstArity (fun x => termCell t1.scope x.val) c k a := by
      rcases hsc with hf | ⟨a, ha, hsca⟩
      · exact .inl (.fn hcellF1 (schemaConstArity_mono (fun i x h => hcell1.cells i.val x h) hf))
      · rw [hdrop, List.mem_cons] at ha
        rcases ha with rfl | hrest
        · exact .inl (.arg hcellF1 (schemaConstArity_mono (fun i x h => hcell1.cells i.val x h) hsca))
        · exact .inr ⟨a, hrest, schemaConstArity_mono (fun i x h => hcell1.cells i.val x h) hsca⟩
    have hf1lt : f1.val < termLen t1.scope := Layered.Check.rawTermDenotes_lt hst1 hraw1
    have haslt : ∀ x ∈ iter.slice.val.drop (iter.i + 1), x.val < termLen t1.scope := fun x hx => by
      obtain ⟨rx, hrx⟩ := hst.terms.decodes x (hxs x (by rw [hdrop]; exact List.mem_cons_of_mem _ hx))
      exact Layered.Check.rawTermDenotes_lt hst1 (hrx.mono hcell1.cells)
    exact ih _ t1 f1 res hcall hst1Full hf1lt haslt hsc1
  · rename_i hnlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective hcall
    have hnil : iter.slice.val.drop iter.i = [] :=
      List.drop_eq_nil_of_le (by simp [Slice.len] at hnlt; omega)
    rcases hsc with hf | ⟨a, ha, _⟩
    · exact hf
    · rw [hnil] at ha; cases ha

private theorem schemaConstArity_of_close {nodes : Nat → Option expr_ast.Node} {c k}
    {r : RawTerm} {e : U32} (hr : RawTermDenotes nodes e r) :
    ∀ {e' : U32} (p : U32) (d : Nat),
      RawTermDenotes nodes e' (r.close p d) →
      SchemaConstArity (fun x => nodes x.val) c k e →
      SchemaConstArity (fun x => nodes x.val) c k e' := by
  induction hr with
  | bound hc | free hc | sort hc | natLit hc | strLit hc =>
    intro e' p d _ hsc; cases hsc <;> simp [hc] at *
  | const hc =>
    intro e' p d hr' hsc
    cases hsc with
    | const hc1 hlen =>
      rw [hc] at hc1; obtain ⟨rfl, rfl⟩ := expr_ast.Node.Const.inj (Option.some.inj hc1)
      obtain ⟨us2, hc2, hus2⟩ := rawDenotes_inv_const hr'
      exact .const hc2 (by rw [hus2]; exact hlen)
    | _ => simp [hc] at *
  | app hc _ _ ih1 ih2 =>
    intro e' p d hr' hsc
    obtain ⟨_, _, hc', hf, ha⟩ := rawDenotes_inv_app hr'
    cases hsc with
    | fn hc1 h => rw [hc] at hc1; cases hc1; exact .fn hc' (ih1 p d hf h)
    | arg hc1 h => rw [hc] at hc1; cases hc1; exact .arg hc' (ih2 p d ha h)
    | _ => simp [hc] at *
  | lam hc _ _ ih1 ih2 =>
    intro e' p d hr' hsc
    obtain ⟨_, _, hc', _, hb⟩ := rawDenotes_inv_lam hr'
    cases hsc with
    | body hc1 h => rw [hc] at hc1; cases hc1; exact .body hc' (ih2 p (d + 1) hb h)
    | _ => simp [hc] at *
  | pi hc _ _ ih1 ih2 =>
    intro e' p d hr' hsc
    obtain ⟨_, _, hc', hd, hb⟩ := rawDenotes_inv_pi hr'
    cases hsc with
    | piDom hc1 h => rw [hc] at hc1; cases hc1; exact .piDom hc' (ih1 p d hd h)
    | piBody hc1 h => rw [hc] at hc1; cases hc1; exact .piBody hc' (ih2 p (d + 1) hb h)
    | _ => simp [hc] at *
  | letE hc _ _ _ _ _ _ | proj hc _ _ =>
    intro e' p d _ hsc; cases hsc <;> simp [hc] at *

private theorem schemaConstArity_of_raw_eq {nodes : Nat → Option expr_ast.Node} {c k}
    {r : RawTerm} {e : U32} (hr : RawTermDenotes nodes e r) :
    ∀ {e' : U32}, RawTermDenotes nodes e' r →
      SchemaConstArity (fun x => nodes x.val) c k e →
      SchemaConstArity (fun x => nodes x.val) c k e' := by
  induction hr with
  | bound hc | free hc | sort hc | natLit hc | strLit hc =>
    intro e' _ hsc; cases hsc <;> simp [hc] at *
  | const hc =>
    intro e' hr' hsc
    cases hsc with
    | const hc1 hlen =>
      rw [hc] at hc1; obtain ⟨rfl, rfl⟩ := expr_ast.Node.Const.inj (Option.some.inj hc1)
      obtain ⟨us2, hc2, hus2⟩ := rawDenotes_inv_const hr'
      exact .const hc2 (by rw [hus2]; exact hlen)
    | _ => simp [hc] at *
  | app hc _ _ ih1 ih2 =>
    intro e' hr' hsc
    obtain ⟨_, _, hc', hf, ha⟩ := rawDenotes_inv_app hr'
    cases hsc with
    | fn hc1 h => rw [hc] at hc1; cases hc1; exact .fn hc' (ih1 hf h)
    | arg hc1 h => rw [hc] at hc1; cases hc1; exact .arg hc' (ih2 ha h)
    | _ => simp [hc] at *
  | lam hc _ _ ih1 ih2 =>
    intro e' hr' hsc
    obtain ⟨_, _, hc', _, hb⟩ := rawDenotes_inv_lam hr'
    cases hsc with
    | body hc1 h => rw [hc] at hc1; cases hc1; exact .body hc' (ih2 hb h)
    | _ => simp [hc] at *
  | pi hc _ _ ih1 ih2 =>
    intro e' hr' hsc
    obtain ⟨_, _, hc', hd, hb⟩ := rawDenotes_inv_pi hr'
    cases hsc with
    | piDom hc1 h => rw [hc] at hc1; cases hc1; exact .piDom hc' (ih1 hd h)
    | piBody hc1 h => rw [hc] at hc1; cases hc1; exact .piBody hc' (ih2 hb h)
    | _ => simp [hc] at *
  | letE hc _ _ _ _ _ _ | proj hc _ _ =>
    intro e' _ hsc; cases hsc <;> simp [hc] at *

private theorem schemaConstArity_holds_loop_all (ctx : Slice (U32 × U32)) {c k} :
    ∀ v pi l r i (out : native.Verifier × U32 × U32 × U32),
      native.Verifier.holds_loop ctx v pi l r i = Result.ok out →
      Layered.Check.TermsPrivExt v.en.t v.en.t →
      i.val ≤ ctx.val.length →
      pi.val < termLen v.en.t.scope → l.val < termLen v.en.t.scope → r.val < termLen v.en.t.scope →
      (∀ pr ∈ ctx.val, pr.2.val < termLen v.en.t.scope) →
      (SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k pi ∨
        SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k l ∨
        SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k r ∨
        ∃ pr ∈ ctx.val.take i.val, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k pr.2) →
      SchemaConstArity (fun x => termCell out.1.en.t.scope x.val) c k out.2.1 ∨
      SchemaConstArity (fun x => termCell out.1.en.t.scope x.val) c k out.2.2.1 ∨
      SchemaConstArity (fun x => termCell out.1.en.t.scope x.val) c k out.2.2.2 := by
  partial_induct native.Verifier.holds_loop
  intro loop ih v pi l r i out hcall base hle hpi hl hr hctx hsc
  dsimp only at hcall
  split at hcall
  · rename_i hpos
    obtain ⟨i1, hi1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨p, dom⟩, hpIdx, hcall⟩ := bind_eq_ok hcall
    simp only [hpIdx, bind_ok] at hcall
    obtain ⟨⟨pi1, v1⟩, c1, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨l1, v2⟩, c2, hcall⟩ := bind_eq_ok hcall
    obtain ⟨⟨r1, v3⟩, c3, hcall⟩ := bind_eq_ok hcall
    have hi1val : i1.val + 1 = i.val := by
      rw [← Result.ok_injective hi1]
      have hsub := Leap.Refinement.Models.uscalar_wrapping_sub_val i 1#usize hpos
      have hv : (UScalar.wrapping_sub i 1#usize).val = i.val - 1 := hsub
      change (UScalar.wrapping_sub i 1#usize).val + 1 = i.val
      have hgt : 0 < i.val := hpos
      omega
    have hidx : ctx.val[i1.val]? = some (p, dom) := Layered.Terms.slice_index_usize_val hpIdx
    have hdm : dom.val < termLen v.en.t.scope := hctx (p, dom) (List.mem_of_getElem? hidx)
    obtain ⟨rd, hrd⟩ := base.1.terms.decodes dom hdm
    obtain ⟨rpi, hrpi⟩ := base.1.terms.decodes pi hpi
    obtain ⟨rl, hrl⟩ := base.1.terms.decodes l hl
    obtain ⟨rr, hrr⟩ := base.1.terms.decodes r hr
    obtain ⟨-, b1⟩ := Layered.Check.verifier_pi_term base hrd hrpi c1
    have base1 := Layered.Check.TermsPrivExt.of_base b1.growth.1 b1.growth.2.1 b1.growth.2.2.1
    obtain ⟨-, b2⟩ := Layered.Check.verifier_lam_term base1
      (hrd.mono b1.growth.nodesExt.cells) (hrl.mono b1.growth.nodesExt.cells) c2
    have x12 := b1.growth.trans b2.growth
    have base2 := Layered.Check.TermsPrivExt.of_base x12.1 x12.2.1 x12.2.2.1
    obtain ⟨-, b3⟩ := Layered.Check.verifier_lam_term base2
      (hrd.mono x12.nodesExt.cells) (hrr.mono x12.nodesExt.cells) c3
    have x123 := x12.trans b3.growth
    have base3 := Layered.Check.TermsPrivExt.of_base x123.1 x123.2.1 x123.2.2.1
    have hnextSc : SchemaConstArity (fun x => termCell v3.en.t.scope x.val) c k pi1 ∨
        SchemaConstArity (fun x => termCell v3.en.t.scope x.val) c k l1 ∨
        SchemaConstArity (fun x => termCell v3.en.t.scope x.val) c k r1 ∨
        ∃ pr ∈ ctx.val.take i1.val, SchemaConstArity (fun x => termCell v3.en.t.scope x.val) c k pr.2 := by
      rcases hsc with hPi | hL | hR | ⟨pr, hpr, hPrSc⟩
      · obtain ⟨_, _, hcell, _, hcl⟩ := rawDenotes_inv_pi b1.reads
        have hPi1 : SchemaConstArity (fun x => termCell v1.en.t.scope x.val) c k pi1 :=
          .piBody hcell (schemaConstArity_of_close (hrpi.mono b1.growth.nodesExt.cells) p 0 hcl
            (schemaConstArity_mono (fun j x h => b1.growth.nodesExt.cells j.val x h) hPi))
        exact .inl (schemaConstArity_mono (fun j x h => (b2.growth.trans b3.growth).nodesExt.cells j.val x h) hPi1)
      · obtain ⟨_, _, hcell, _, hcl⟩ := rawDenotes_inv_lam b2.reads
        have hL1 : SchemaConstArity (fun x => termCell v2.en.t.scope x.val) c k l1 :=
          .body hcell (schemaConstArity_of_close (hrl.mono x12.nodesExt.cells) p 0 hcl
            (schemaConstArity_mono (fun j x h => x12.nodesExt.cells j.val x h) hL))
        exact .inr (.inl (schemaConstArity_mono (fun j x h => b3.growth.nodesExt.cells j.val x h) hL1))
      · obtain ⟨_, _, hcell, _, hcl⟩ := rawDenotes_inv_lam b3.reads
        have hR1 : SchemaConstArity (fun x => termCell v3.en.t.scope x.val) c k r1 :=
          .body hcell (schemaConstArity_of_close (hrr.mono x123.nodesExt.cells) p 0 hcl
            (schemaConstArity_mono (fun j x h => x123.nodesExt.cells j.val x h) hR))
        exact .inr (.inr (.inl hR1))
      · have hltCtx : i1.val < ctx.val.length := by omega
        have htake : ctx.val.take i.val = ctx.val.take i1.val ++ [(p, dom)] := by
          rw [← hi1val, List.take_succ_eq_append_getElem hltCtx]
          congr 2
          exact Option.some.inj (by rw [← hidx]; exact (List.getElem?_eq_getElem hltCtx).symm)
        rw [htake, List.mem_append, List.mem_singleton] at hpr
        rcases hpr with hpre | rfl
        · exact .inr (.inr (.inr ⟨pr, hpre, schemaConstArity_mono (fun j x h => x123.nodesExt.cells j.val x h) hPrSc⟩))
        · obtain ⟨_, _, hcell, hd1, _⟩ := rawDenotes_inv_pi b1.reads
          have hPi1 : SchemaConstArity (fun x => termCell v1.en.t.scope x.val) c k pi1 :=
            .piDom hcell (schemaConstArity_of_raw_eq (hrd.mono b1.growth.nodesExt.cells) hd1
              (schemaConstArity_mono (fun j x h => b1.growth.nodesExt.cells j.val x h) hPrSc))
          exact .inl (schemaConstArity_mono (fun j x h => (b2.growth.trans b3.growth).nodesExt.cells j.val x h) hPi1)
    exact ih v3 pi1 l1 r1 i1 out hcall base3 (by omega)
      (Layered.Check.nodes_mono base1.1 (b2.growth.trans b3.growth) b1.bound)
      (Layered.Check.nodes_mono base2.1 b3.growth b2.bound)
      b3.bound
      (fun pr hp => Layered.Check.nodes_mono base.1 x123 (hctx pr hp))
      hnextSc
  · rename_i hnot
    cases Result.ok_injective hcall
    have hi0 : i.val = 0 := by change ¬ (0 < i.val) at hnot; omega
    rcases hsc with h1 | h2 | h3 | ⟨pr, hpr, _⟩
    · exact .inl h1
    · exact .inr (.inl h2)
    · exact .inr (.inr h3)
    · rw [hi0, List.take_zero] at hpr; cases hpr

/-- Any constant `c` occurring with `k` universe arguments inside `ty`, `lhs`, `rhs`, or a context
domain of a successful Twin `Verifier.holds` is checked in `.full` grade, yielding `DenotesHead L c k`. -/
theorem holds_const_arityP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {ty lhs rhs c : U32} {k : Nat}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ c) (hkept : S_drop c = false)
    (ht : ty.val < termLen v.en.t.scope)
    (hl : lhs.val < termLen v.en.t.scope)
    (hr : rhs.val < termLen v.en.t.scope)
    (hctx : ∀ p ∈ ctx.val, p.2.val < termLen v.en.t.scope)
    (huse : SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k ty ∨
            SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k lhs ∨
            SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k rhs ∨
            ∃ p ∈ ctx.val, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k p.2)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hhold : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = .ok ((some (), w), rest)) :
    ∃ hC : Expr L.ζ 0 0, DenotesHead L c k hC := by
  obtain ⟨built, pi, l, r, wrapSrc, -, certOfInv⟩ :=
    holds_certificateP hst.storeOK hst.levelsWF legal hhold
  obtain ⟨hbEq, extB, huB⟩ := Layered.Check.holds_loop_frame ctx v ty lhs rhs _ _ wrapSrc
    hst.privBase ht hl hr hctx
  dsimp only at hbEq extB huB
  have huseTake : SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k ty ∨
      SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k lhs ∨
      SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k rhs ∨
      ∃ pr ∈ ctx.val.take (Slice.len ctx).val, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k pr.2 := by
    simpa [Slice.len] using huse
  have hscAll := schemaConstArity_holds_loop_all ctx v ty lhs rhs (Slice.len ctx) _ wrapSrc
    hst.privBase (by simp [Slice.len]) ht hl hr hctx huseTake
  dsimp only at hscAll
  have hnextB : built.next = v.next := by rw [hbEq]
  have hbEq' : built = { v with en := { v.en with t := built.en.t }, next := built.next } := by
    rw [hnextB]; exact hbEq
  have hxB := vext_of_built (w := built) hbEq' extB huB (by rw [hnextB])
  have hstB := hst.of_privExt (w := built) hbEq' extB huB
  have hWB := hst.vworld_mono hW hxB
  obtain ⟨G', _, certPhys⟩ := certOfInv _ G Δ hstB.inv
  let Δ' : Layered.Nbe.Ctx := { Δ with locals := G'.locals Δ.context }
  have hsf : ScopeFrame G'.locals Δ Δ' := ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdeclSafe : ∃ d, (natFreeWorld built.en.t built.en.env built.en.known).decl c = some d ∧
      d.Safe ∧ d.params.length = k := by
    rcases hscAll with hPi | hL | hR
    · obtain ⟨_, _, hTy⟩ := certPhys.1
      exact schema_const_safe (hTy Δ' hsf).1 hstB.closed.2.1 hPi
    · exact schema_const_safe (certPhys.2.1 Δ' hsf) hstB.closed.2.1 hL
    · rcases certPhys.2.2 with rfl | ⟨hRight, -⟩
      · exact schema_const_safe (certPhys.2.1 Δ' hsf) hstB.closed.2.1 hR
      · exact schema_const_safe (hRight Δ' hsf) hstB.closed.2.1 hR
  obtain ⟨d, hdecl, hsafe, harity⟩ := hdeclSafe
  obtain ⟨_, _, _, _, hAgB⟩ := hWB.world
  have hdeclMasked : (maskedNatFree built S_drop).decl c = some d := by
    rw [hWB.subClosed₀.decl_clean c hkept]; exact hdecl
  exact denotesHead_of_safe_footprint hAgB (cfootprint_of_vext hfoot hxB) hdeclMasked hsafe harity

/-- Specialization of `holds_const_arityP` to Twin `Verifier.typed`. -/
theorem typed_const_arityP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {ty e c : U32} {k : Nat}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ c) (hkept : S_drop c = false)
    (ht : ty.val < termLen v.en.t.scope) (he : e.val < termLen v.en.t.scope)
    (hctx : ∀ p ∈ ctx.val, p.2.val < termLen v.en.t.scope)
    (huse : SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k ty ∨
            SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k e ∨
            ∃ p ∈ ctx.val, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k p.2)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (htyped : (Twin.Body.Kernel.native.Verifier.typed v ctx ty e).eval
      (Twin.Body.Kernel.native.Verifier.typed v ctx ty e).entry q = .ok ((some (), w), rest)) :
    ∃ hC : Expr L.ζ 0 0, DenotesHead L c k hC := by
  rw [Twin.Body.Kernel.native.Verifier.typed.eq_body] at htyped
  exact holds_const_arityP hst hW hfoot hkept ht he he hctx
    (huse.imp id (fun h => h.imp id (fun h => .inr h))) legal htyped

/-- Lightweight raw state/bound/arity helpers for Twin builders (used for `DenotesHead` extraction
before `LogicMatch` / `FuelMatch` / `FixMatch` are constructed). -/
theorem v_c_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {c i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.c v c).eval
      (Twin.Body.Kernel.native.Verifier.c v c).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    SchemaConstArity (fun x => termCell w.en.t.scope x.val) c 0 i := by
  have hsrc := verifier_c_srcP hst.storeOK hst.levelsWF legal hcall
  obtain ⟨hw, built⟩ := Layered.Check.verifier_c_term hst.privBase hsrc
  obtain ⟨us, hcell, hus⟩ := rawDenotes_inv_const built.reads
  exact ⟨hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u,
    vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hw]),
    by rw [hw], built.bound, .const hcell (by rw [hus]; rfl)⟩

theorem v_c1_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {c i : U32} {k : Usize}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.c1 v c k).eval
      (Twin.Body.Kernel.native.Verifier.c1 v c k).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k.val i := by
  have hsrc := verifier_c1_srcP hst.storeOK hst.levelsWF legal hcall
  obtain ⟨hw, built⟩ := Layered.Check.verifier_c1_term hst.privBase hsrc
  obtain ⟨us, hcell, hus⟩ := rawDenotes_inv_const built.reads
  exact ⟨hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u,
    vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hw]),
    by rw [hw], built.bound, .const hcell (by rw [hus, List.length_replicate])⟩

theorem v_app_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {f i : U32}
    {args : Slice U32} {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hf : f.val < termLen v.en.t.scope)
    (hargs : ∀ a ∈ args.val, a.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app v f args).eval
      (Twin.Body.Kernel.native.Verifier.app v f args).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    ∀ c k, (SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k f ∨
      ∃ a ∈ args.val, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k a) →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  have hsrc := verifier_app_srcP hst.storeOK hst.levelsWF legal hcall
  obtain ⟨rf, hrf⟩ := hst.storeOK.terms.decodes f hf
  have hargsRaw : ∃ rargs, List.Forall₂ (RawTermDenotes (termCell v.en.t.scope)) args.val rargs := by
    clear hcall hsrc
    generalize hxs : args.val = xs at hargs ⊢; clear hxs
    induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons a xs ih =>
      obtain ⟨ra, hra⟩ := hst.storeOK.terms.decodes a (hargs a List.mem_cons_self)
      obtain ⟨ras, hras⟩ := ih (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
      exact ⟨ra :: ras, .cons hra hras⟩
  obtain ⟨rargs, hrargs⟩ := hargsRaw
  obtain ⟨hw, built⟩ := Layered.Check.verifier_app_term hst.privBase hrf hrargs hsrc
  refine ⟨hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u,
    vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hw]),
    by rw [hw], built.bound, fun c k hsc => ?_⟩
  unfold native.Verifier.app at hsrc
  obtain ⟨⟨i', t'⟩, happs, hok⟩ := bind_eq_ok hsrc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
  unfold term.Terms.apps SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at happs
  obtain ⟨iter, hiter, hloop⟩ := bind_eq_ok happs
  cases Result.ok_injective hiter
  exact schemaConstArity_apps_loop _ v.en.t f (i', t') hloop hst.storeOK hf (by simpa using hargs) (by simpa using hsc)

theorem v_app2_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {f a b i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (ha : a.val < termLen v.en.t.scope) (hb : b.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.app2 v f a b).eval
      (Twin.Body.Kernel.native.Verifier.app2 v f a b).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    SchemaConstArity (fun x => termCell w.en.t.scope x.val) f 0 i ∧
    ∀ c k, (SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k a ∨
      SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k b) →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  rw [Twin.Body.Kernel.native.Verifier.app2.eq_body] at hcall
  obtain ⟨⟨f1, v1⟩, _, hc, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs; cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hf1, hscF⟩ := v_c_rawP hst legal hc
  have ha1 : a.val < termLen v1.en.t.scope := by
    obtain ⟨ra, hra⟩ := hst.storeOK.terms.decodes a ha
    exact Layered.Check.rawTermDenotes_lt hst1.storeOK.terms.store (hra.mono hx1.cells)
  have hb1 : b.val < termLen v1.en.t.scope := by
    obtain ⟨rb, hrb⟩ := hst.storeOK.terms.decodes b hb
    exact Layered.Check.rawTermDenotes_lt hst1.storeOK.terms.store (hrb.mono hx1.cells)
  obtain ⟨hst2, hx2, hn2, hi2, hsc2⟩ := v_app_rawP hst1 hf1 (fun x hx => by
    have hx' : x = a ∨ x = b := by simpa [Array.to_slice, Array.make] using hx
    rcases hx' with rfl | rfl <;> assumption) legal1 hcall
  refine ⟨hst2, hx1.trans hx2, hn2.trans hn1, hi2, hsc2 f 0 (.inl hscF), fun c k h => ?_⟩
  rcases h with hA | hB
  · exact hsc2 c k (.inr ⟨a, by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j x hx => hx1.cells j.val x hx) hA⟩)
  · exact hsc2 c k (.inr ⟨b, by simp [Array.to_slice, Array.make],
      schemaConstArity_mono (fun j x hx => hx1.cells j.val x hx) hB⟩)

theorem v_arrow_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {dom body i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hd : dom.val < termLen v.en.t.scope) (hb : body.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.arrow v dom body).eval
      (Twin.Body.Kernel.native.Verifier.arrow v dom body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    ∀ c k, (SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k dom ∨
      SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k body) →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  have hsrc := verifier_arrow_srcP hst.storeOK hst.levelsWF legal hcall
  obtain ⟨rd, hrd⟩ := hst.storeOK.terms.decodes dom hd
  obtain ⟨rb, hrb⟩ := hst.storeOK.terms.decodes body hb
  obtain ⟨hw, built⟩ := Layered.Check.verifier_arrow_term hst.privBase hrd hrb hsrc
  have hx := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hw])
  have hcell : termCell w.en.t.scope i.val = some (.Pi dom body) := by
    unfold native.Verifier.arrow at hsrc
    obtain ⟨⟨i', t'⟩, hnd, hok⟩ := bind_eq_ok hsrc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    exact terms_node_cell_pi hst.storeOK.terms.store hnd
  refine ⟨hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u, hx, by rw [hw], built.bound,
    fun c k h => ?_⟩
  rcases h with hD | hB
  · exact .piDom hcell (schemaConstArity_mono (fun j x hx' => hx.cells j.val x hx') hD)
  · exact .piBody hcell (schemaConstArity_mono (fun j x hx' => hx.cells j.val x hx') hB)

theorem v_konst_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {dom body i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hd : dom.val < termLen v.en.t.scope) (hb : body.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.konst v dom body).eval
      (Twin.Body.Kernel.native.Verifier.konst v dom body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    ∀ c k, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k body →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  have hsrc := verifier_konst_srcP hst.storeOK hst.levelsWF legal hcall
  obtain ⟨rd, hrd⟩ := hst.storeOK.terms.decodes dom hd
  obtain ⟨rb, hrb⟩ := hst.storeOK.terms.decodes body hb
  obtain ⟨hw, built⟩ := Layered.Check.verifier_konst_term hst.privBase hrd hrb hsrc
  have hx := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hw])
  have hcell : termCell w.en.t.scope i.val = some (.Lam dom body) := by
    unfold native.Verifier.konst at hsrc
    obtain ⟨⟨i', t'⟩, hnd, hok⟩ := bind_eq_ok hsrc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    exact terms_node_cell_lam hst.storeOK.terms.store hnd
  exact ⟨hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u, hx, by rw [hw], built.bound,
    fun c k hB => .body hcell (schemaConstArity_mono (fun j x hx' => hx.cells j.val x hx') hB)⟩

theorem v_lam_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {p dom body i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hd : dom.val < termLen v.en.t.scope) (hb : body.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.lam v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.lam v p dom body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    ∀ c k, SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k body →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  have hsrc := (Layered.Check.verifier_lam_srcP hst.storeOK hst.levelsWF legal hcall).1
  obtain ⟨rd, hrd⟩ := hst.storeOK.terms.decodes dom hd
  obtain ⟨rb, hrb⟩ := hst.storeOK.terms.decodes body hb
  obtain ⟨hw, built⟩ := Layered.Check.verifier_lam_term hst.privBase hrd hrb hsrc
  have hx := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hw])
  obtain ⟨_, _, hcell, _, hcl⟩ := rawDenotes_inv_lam built.reads
  exact ⟨hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u, hx, by rw [hw], built.bound,
    fun c k hB => .body hcell (schemaConstArity_of_close (hrb.mono hx.cells) p 0 hcl
      (schemaConstArity_mono (fun j x hx' => hx.cells j.val x hx') hB))⟩

theorem v_pi_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {p dom body i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hd : dom.val < termLen v.en.t.scope) (hb : body.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.pi v p dom body).eval
      (Twin.Body.Kernel.native.Verifier.pi v p dom body).entry q = .ok ((i, w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next = v.next ∧ i.val < termLen w.en.t.scope ∧
    ∀ c k, (SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k dom ∨
      SchemaConstArity (fun x => termCell v.en.t.scope x.val) c k body) →
      SchemaConstArity (fun x => termCell w.en.t.scope x.val) c k i := by
  have hsrc := (Layered.Check.verifier_pi_srcP hst.storeOK hst.levelsWF legal hcall).1
  obtain ⟨rd, hrd⟩ := hst.storeOK.terms.decodes dom hd
  obtain ⟨rb, hrb⟩ := hst.storeOK.terms.decodes body hb
  obtain ⟨hw, built⟩ := Layered.Check.verifier_pi_term hst.privBase hrd hrb hsrc
  have hx := vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by rw [hw])
  obtain ⟨_, _, hcell, hd1, hcl⟩ := rawDenotes_inv_pi built.reads
  refine ⟨hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u, hx, by rw [hw], built.bound,
    fun c k h => ?_⟩
  rcases h with hD | hB
  · exact .piDom hcell (schemaConstArity_of_raw_eq (hrd.mono hx.cells) hd1
      (schemaConstArity_mono (fun j x hx' => hx.cells j.val x hx') hD))
  · exact .piBody hcell (schemaConstArity_of_close (hrb.mono hx.cells) p 0 hcl
      (schemaConstArity_mono (fun j x hx' => hx.cells j.val x hx') hB))

theorem v_hole_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {p i : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hnext : v.next.val + 1 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.hole v).eval
      (Twin.Body.Kernel.native.Verifier.hole v).entry q = .ok (((p, i), w), rest)) :
    VState G Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 1 ∧ i.val < termLen w.en.t.scope := by
  have hsrc := verifier_hole_srcP hst.storeOK hst.levelsWF legal hcall
  obtain ⟨rfl, hw, built⟩ := Layered.Check.verifier_hole_term hst.privBase hsrc
  have hnextVal : w.next.val = v.next.val + 1 := by
    rw [hw]; change (U32.wrapping_add v.next 1#u32).val = v.next.val + 1
    rw [U32.wrapping_add]; change (v.next.val + 1) % 2 ^ 32 = v.next.val + 1
    exact Nat.mod_eq_of_lt hnext
  exact ⟨hst.of_privExt (w := w) (hw := by rw [hw]) built.growth built.u,
    vext_of_built (w := w) (hw := by rw [hw]) built.growth built.u (by omega),
    hnextVal, built.bound⟩

theorem v_holds_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ht : ty.val < termLen v.en.t.scope)
    (hl : lhs.val < termLen v.en.t.scope)
    (hr : rhs.val < termLen v.en.t.scope)
    (hctx : ∀ p ∈ ctx.val, p.2.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hhold : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next := by
  obtain ⟨built, pi, l, r, wrapSrc, hwEq, certOfInv⟩ :=
    holds_certificateP hst.storeOK hst.levelsWF legal hhold
  obtain ⟨hbEq, extB, huB⟩ := Layered.Check.holds_loop_frame ctx v ty lhs rhs _ _ wrapSrc
    hst.privBase ht hl hr hctx
  dsimp only at hbEq extB huB
  have hnextB : built.next = v.next := by rw [hbEq]
  have hbEq' : built = { v with en := { v.en with t := built.en.t }, next := built.next } := by
    rw [hnextB]; exact hbEq
  have hxB := vext_of_built (w := built) hbEq' extB huB (by rw [hnextB])
  have hstB := hst.of_privExt (w := built) hbEq' extB huB
  obtain ⟨G', post, -⟩ := certOfInv _ G Δ hstB.inv
  obtain ⟨rows, stB⟩ := hstB.vs
  have hWeq : natFreeWorld built.en.t built.en.env built.en.known =
      Layered.Check.natFree (Layered.Check.engineWorld built.en) :=
    natFreeWorld_eq_natFree_engineWorld stB.envOK.table
  have hWout : Layered.Check.engineWorld w.en = Layered.Check.engineWorld built.en := by
    rw [Layered.Check.engineWorld_eq_staticWorld post.sameT post.sameEnv post.sameSynContext post.sameKnown,
      Layered.Check.engineWorld_eq_staticWorld rfl rfl rfl rfl]
  have stW : Layered.Check.VerifierState rows G' Δ w.en := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · rw [hWout, ← hWeq]; exact post.inv
    · rw [post.sameT]; exact stB.store
    · rw [post.sameT]; exact stB.levels
    · rw [post.sameT]; exact stB.inst
    · rw [post.sameT, post.sameEnv, post.sameSynContext]; exact stB.envOK
    · rw [post.sameEnv, post.sameSynContext, post.sameKnown]; exact stB.known
    · rw [post.sameDeclMeta, post.sameEnv]; exact stB.declMeta
    · rw [post.samePacked]; exact stB.noNodes.1
    · rw [post.sameExtra]; exact stB.noNodes.2
    · rw [post.sameLocalsVec]; exact stB.noLocals
  have hstW : VState G' Δ w :=
    ⟨⟨rows, stW⟩, by rw [post.sameT, post.sameEnv, post.sameKnown]; exact hstB.declsIn,
     hstB.closed, by rw [post.sameT]; exact hstB.levelZero,
     by rw [post.sameT, show w.one = built.one by rw [hwEq]]; exact hstB.levelOne⟩
  have hxBW : VExt built w :=
    ⟨fun i nd hi => by rw [post.sameT]; exact hi,
     by rw [post.sameT], post.sameEnv, post.sameSynContext, post.sameKnown,
     by rw [hwEq], by rw [hwEq], by rw [hwEq], by rw [hwEq], by rw [hwEq], by rw [hwEq]⟩
  exact ⟨G', hstW, hxB.trans hxBW, (show w.next = built.next by rw [hwEq]).trans hnextB⟩

theorem v_typed_rawP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {ctx : Slice (U32 × U32)} {ty e : U32}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v)
    (ht : ty.val < termLen v.en.t.scope) (he : e.val < termLen v.en.t.scope)
    (hctx : ∀ p ∈ ctx.val, p.2.val < termLen v.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (htyped : (Twin.Body.Kernel.native.Verifier.typed v ctx ty e).eval
      (Twin.Body.Kernel.native.Verifier.typed v ctx ty e).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next := by
  rw [Twin.Body.Kernel.native.Verifier.typed.eq_body] at htyped
  exact v_holds_rawP hst ht he he hctx legal htyped

theorem termLen_mono_of_vext {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx} {e : U32}
    (hst : VState G Δ v) (hst' : VState G Δ w) (hx : VExt v w) (he : e.val < termLen v.en.t.scope) :
    e.val < termLen w.en.t.scope := by
  obtain ⟨r, hr⟩ := hst.storeOK.terms.decodes e he
  exact Layered.Check.rawTermDenotes_lt hst'.storeOK.terms.store (hr.mono hx.cells)

/-- A successful Twin `Verifier.holds` on an expression built by `Verifier.c v c` and `Verifier.app`
checks `Const c []` at 0 universe arguments in `natFreeWorld`, establishing `∃ hC, DenotesHead L c 0 hC`
without needing an external zero-arity assumption on `c`. -/
theorem holds_const_app_zero_arityP {v v1 v2 w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {c pp lhs ty rhs : U32} {args : Slice U32} {ctx : Slice (U32 × U32)}
    {o : Option Leap.Statement.InputId} {q q1 q2 rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ c) (hkept : S_drop c = false)
    (hargs : ∀ a ∈ args.val, a.val < termLen v1.en.t.scope)
    (ht : ty.val < termLen v2.en.t.scope) (hr : rhs.val < termLen v2.en.t.scope)
    (hctx : ∀ p ∈ ctx.val, p.2.val < termLen v2.en.t.scope)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hc : (Twin.Body.Kernel.native.Verifier.c v c).eval
      (Twin.Body.Kernel.native.Verifier.c v c).entry q = .ok ((pp, v1), q1))
    (legal1 : AllReplies (LegalReply pureClosures o) q1)
    (happ : (Twin.Body.Kernel.native.Verifier.app v1 pp args).eval
      (Twin.Body.Kernel.native.Verifier.app v1 pp args).entry q1 = .ok ((lhs, v2), q2))
    (legal2 : AllReplies (LegalReply pureClosures o) q2)
    (hhold : (Twin.Body.Kernel.native.Verifier.holds v2 ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v2 ctx ty lhs rhs).entry q2 = .ok ((some (), w), rest)) :
    ∃ hC : Expr L.ζ 0 0, DenotesHead L c 0 hC := by
  obtain ⟨hst1, hx1, -, hpp, hscPP⟩ := v_c_rawP hst legal hc
  obtain ⟨hst2, hx2, -, hlhs, hscApp⟩ := v_app_rawP hst1 hpp hargs legal1 happ
  exact holds_const_arityP hst2 (hst.vworld_mono hW (hx1.trans hx2))
    (cfootprint_of_vext hfoot (hx1.trans hx2)) hkept ht hlhs hr hctx
    (.inr (.inl (hscApp c 0 (.inl hscPP)))) legal2 hhold

/-- Twin `Verifier.typed` is `holds ctx ty e e`, yielding reflexive `ClosedCheck L.E Γ T eE eE`. -/
theorem typed_closedCheckP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.val.length}
    {ty e : U32} {T eE : Expr L.ζ 0 ctx.val.length}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (htele : VTeles L v S_drop g K₀ ctx.val Γ)
    (hty : VRead L v S_drop g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) ty (by simpa using T))
    (he : VRead L v S_drop g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) e (by simpa using eE))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.typed v ctx ty e).eval
      (Twin.Body.Kernel.native.Verifier.typed v ctx ty e).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next ∧ ClosedCheck L.E Γ T eE eE := by
  rw [Twin.Body.Kernel.native.Verifier.typed.eq_body] at hcall
  exact holds_closedCheckP hst hW htele hty he he legal hcall

/-- Check equality over a concrete telescope. Supplying both lengths by reflexivity
makes the casts for the telescope and its projected names reduce independently. -/
theorem holds_listCheck {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {xs : List (U32 × U32)} {n : Nat} {Γ : Metalean.Ctx L.ζ 0 0 n}
    {ty lhs rhs : U32} {T lhsE rhsE : Expr L.ζ 0 n}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hn : xs.length = n) (hp : (xs.map Prod.fst).length = n)
    (htele : VTeles L v S_drop g K₀ xs (hn.symm ▸ Γ))
    (hty : VRead L v S_drop g K₀ (xs.map Prod.fst) (Eq.mpr (congrArg (Metalean.Ctx L.ζ 0 0) hp) Γ) ty (Eq.mpr (congrArg (Expr L.ζ 0) hp) T))
    (hlhs : VRead L v S_drop g K₀ (xs.map Prod.fst) (Eq.mpr (congrArg (Metalean.Ctx L.ζ 0 0) hp) Γ) lhs (Eq.mpr (congrArg (Expr L.ζ 0) hp) lhsE))
    (hrhs : VRead L v S_drop g K₀ (xs.map Prod.fst) (Eq.mpr (congrArg (Metalean.Ctx L.ζ 0 0) hp) Γ) rhs (Eq.mpr (congrArg (Expr L.ζ 0) hp) rhsE))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).eval
      (Twin.Body.Kernel.native.Verifier.holds v ctx ty lhs rhs).entry q = .ok ((some (), w), rest)) (hctx : ctx.val = xs) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next ∧ ClosedCheck L.E Γ T lhsE rhsE := by
  subst n
  subst xs
  exact holds_closedCheckP (Γ := Γ) (T := T) (lhsE := lhsE) (rhsE := rhsE) hst hW htele hty hlhs hrhs legal hcall

/-- Check typing over a concrete telescope with the same two length witnesses as
`holds_listCheck`. -/
theorem typed_listCheck {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {xs : List (U32 × U32)} {n : Nat} {Γ : Metalean.Ctx L.ζ 0 0 n}
    {ty e : U32} {T eE : Expr L.ζ 0 n}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hn : xs.length = n) (hp : (xs.map Prod.fst).length = n)
    (htele : VTeles L v S_drop g K₀ xs (hn.symm ▸ Γ))
    (hty : VRead L v S_drop g K₀ (xs.map Prod.fst) (Eq.mpr (congrArg (Metalean.Ctx L.ζ 0 0) hp) Γ) ty (Eq.mpr (congrArg (Expr L.ζ 0) hp) T))
    (he : VRead L v S_drop g K₀ (xs.map Prod.fst) (Eq.mpr (congrArg (Metalean.Ctx L.ζ 0 0) hp) Γ) e (Eq.mpr (congrArg (Expr L.ζ 0) hp) eE))
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.typed v ctx ty e).eval
      (Twin.Body.Kernel.native.Verifier.typed v ctx ty e).entry q = .ok ((some (), w), rest)) (hctx : ctx.val = xs) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next = v.next ∧ ClosedCheck L.E Γ T eE eE := by
  subst n
  subst xs
  exact typed_closedCheckP (Γ := Γ) (T := T) (eE := eE) hst hW htele hty he legal hcall

start_proof congruence_closedCheckP_parts {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f ty : U32} {fE tyE : Expr L.ζ 0 0}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootF : CFootprint (maskedNatFree v S_drop) g K₀ f) (hkeptF : S_drop f = false)
    (hheadF : DenotesHead L f 0 fE)
    (hty : VRead L v S_drop g K₀ List.nil .nil ty tyE)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.congruence v f ty).eval
      (Twin.Body.Kernel.native.Verifier.congruence v f ty).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      ClosedCheck L.E (tele2 P.N P.N) (Model.Native.w tyE)
        (ap₂ (Model.Native.w fE) (Model.Native.v 0) (Model.Native.v 1))
        (ap₂ (Model.Native.w fE) (Model.Native.v 0) (Model.Native.v 1)) := by
  rw [Twin.Body.Kernel.native.Verifier.congruence.eq_body] at hcall
  obtain ⟨⟨nat, v1⟩, _, hnat, legal1, hcall⟩ := body_bind_legal legal hcall
  obtain ⟨⟨⟨px, x⟩, v2⟩, _, hh1, legal2, hcall⟩ := body_bind_legal legal1 hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, _, hh2, legal3, hcall⟩ := body_bind_legal legal2 hcall
  obtain ⟨⟨e, v4⟩, _, happ, legal4, hcall⟩ := body_bind_legal legal3 hcall
  obtain ⟨s, hs, hcall⟩ := body_bind_lift_ok hcall
  simp only [lift] at hs
  cases Result.ok_injective hs
  obtain ⟨hst1, hx1, hn1, hrN⟩ := v_natP (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ legal hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, -, -, hn2, hplt1, hrX⟩ :=
    v_holeP (ps := List.nil) (Γ := .nil) (D := P.N) hst1 ⟨List.nodup_nil, by simp⟩
      (by rw [hn1]; omega) legal1 hh1
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨hst3, hx3, -, hpy, hn3, hplt2, hrY⟩ :=
    v_holeP (ps := [px]) (Γ := tele1 P.N) (D := P.N) hst2 ⟨by simp, by simpa using hplt1⟩
      (by rw [hn2, hn1]; omega) legal2 hh2
  have hW3 := hst2.vworld_mono hW2 hx3
  have hx13 := (hx1.trans hx2).trans hx3
  have hrX3 : VRead L v3 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx3) hpy hplt2
  obtain ⟨hst4, hx4, hn4, hrE⟩ :=
    v_app2P hst3 (cfootprint_of_vext hfootF hx13) hkeptF hheadF hrX3 hrY legal3 happ
  revert hst4 hx4 hn4 hrE hx13 hW3 hplt1 hplt2 hpy hrN hty legal4 hn3

finish_proof congruence_closedCheckP_parts := by
  have hW4 := hst3.vworld_mono hW3 hx4
  have hx24 := hx3.trans hx4
  have hpx4 : px.val < v4.next.val := Nat.lt_of_lt_of_le hplt1 hx24.nextLe
  have hpy4 : py.val < v4.next.val := Nat.lt_of_lt_of_le hplt2 hx4.nextLe
  have htele : VTeles L v4 S_drop g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpx4 (hrN.mono (hx2.trans hx24)))
      (by simpa using hpy) hpy4 (VRead.wk (hrN.mono (hx2.trans hx24)) (by simp) hpx4)
  have hty4 : VRead L v4 S_drop g K₀ ([px, py] : List U32) (tele2 P.N P.N) ty (Model.Native.w tyE) :=
    VRead.wk (VRead.wk (hty.mono (hx13.trans hx4)) (by simp) hpx4) (by simpa using hpy) hpy4
  obtain ⟨G', hst', hx', hn', hcc⟩ :=
    typed_closedCheckP (Γ := tele2 P.N P.N) (T := Model.Native.w tyE)
      (eE := ap₂ (Model.Native.w fE) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1))
      hst4 hW4 (by exact htele) (by exact hty4) (by exact hrE) legal4 hcall
  exact ⟨G', hst', (hx13.trans hx4).trans hx', by rw [hn', hn4, hn3, hn2, hn1], hcc⟩

/-- Twin `Verifier.congruence f ty` checks `∀ a b : Nat, f a b : ty` (reflexive `ClosedCheck`
over `tele2 P.N P.N`). -/
theorem congruence_closedCheckP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f ty : U32} {fE tyE : Expr L.ζ 0 0}
    {o : Option Leap.Statement.InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfootF : CFootprint (maskedNatFree v S_drop) g K₀ f) (hkeptF : S_drop f = false)
    (hheadF : DenotesHead L f 0 fE)
    (hty : VRead L v S_drop g K₀ List.nil .nil ty tyE)
    (hnext : v.next.val + 2 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.congruence v f ty).eval
      (Twin.Body.Kernel.native.Verifier.congruence v f ty).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ w.next.val = v.next.val + 2 ∧
      ClosedCheck L.E (tele2 P.N P.N) (Model.Native.w tyE)
        (ap₂ (Model.Native.w fE) (Model.Native.v 0) (Model.Native.v 1))
        (ap₂ (Model.Native.w fE) (Model.Native.v 0) (Model.Native.v 1)) :=
  congruence_closedCheckP_parts hst hW hfootF hkeptF hheadF hty hnext legal hcall

end Layered.Stateful.Native
