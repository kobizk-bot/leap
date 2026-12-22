import Layered.Check.Strengthen
import Layered.Nbe.Motives
import Metalean.Builtin.Blocks
import Metalean.SetSemantics.Environment.Inductive.Constructor

/-!
# Stage-1 Operational Bridges for Inductive Admission (`B2-2`, `B3-Opt1`, and `Nat`/`Bool`)

Bridges physical Stage-1 `Derives` trees (where newly declared inductive formers `S_new` have
`Kind::Inductive` with undeclared constructors, and constructor checks run in `W` with mixed
earlier recursive fields) to `rekindWorld` (`Kind::Axiom` for `famAxEnv`) and to the predecessor
world `(W₀, Δ₀)` (for `E₀`-level `InductiveBlockWF`, `SetSmall`, and `NestedSupported₀` obligations),
with zero edits to `kernel/src/`, `Metalean/`, or `Layered/Nbe/{Judgments,Motives,Sound/*}.lean`:

1. **B2-2 (`derives_rekind_stage1`):** `rekindWorld S_new W` re-kinds every `n ∈ S_new` to `.Axiom`,
   and `retagVal S_new` erases ONLY `.const n us .Inductive ↦ .const n us .Opaque` on `n ∈ S_new`.
   Under `Stage1World W S_new` (no constructors of `S_new` are declared yet), every Stage-1
   `Derives W Δ f` replays in `rekindWorld S_new W` (with `.projProp .full (.neutral (.const n _ _) _) _`
   gated on `S_new n = false`).
2. **B3-Opt1 (`derives_strengthen_stage1`, in `Strengthen.lean`):** Under `WorldSubClosed W₀ W S_new`, `KnownClean W₀ S_new`,
   and `LocalsSubClosed W₀ S_new F_ok Δ₀ Δ`, any `Derives W Δ f` on clean inputs produces clean outputs
   and replays verbatim as `Derives W₀ Δ₀ f` — simultaneously dropping `S_new` from `W → W₀` and
   earlier recursive fields from `Δ.locals → Δ₀.locals`.
3. **Sub-derivation extractors** (`derives_inferFull_pi_inv`, `derives_inferFull_app_inv`,
   `derives_inferFull_let_inv`) for extracting `hrecTele`, `htgt`, and `SetRegular` indices from
   `minor_premise` and `check_ctor`.
4. **Direct `Nat` / `Bool` self-declaration witnesses** (`nat_inductiveBlockWF`, `nat_setSmall`,
   `bool_inductiveBlockWF`, `bool_setSmall`), bypassing Stage-1 `WorldAgreesC.reservedBuiltins`
   when `Nat` or `Bool` itself is being declared.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Metalean
open Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. Re-kinded World (`rekindWorld`) and Tag Erasure (`retagVal`) -/

/-- Re-kind every newly declared former `n ∈ S_new` to `.Axiom`, leaving all other rows intact. -/
def rekindDecl (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) : DeclInfo :=
  if S_new n then { d with kind := .Axiom } else d

/-- Stage-1 family-axiom physical world: identical to `W` except `n ∈ S_new` have `kind := .Axiom`. -/
def rekindWorld (S_new : Std.U32 → Bool) (W : World) : World :=
  { W with decl := fun n => (W.decl n).map (rekindDecl S_new n) }

/-- Erase `.Inductive ↦ .Opaque` on `n ∈ S_new`, leaving all other classes untouched. -/
def retagClass (S_new : Std.U32 → Bool) (n : Std.U32) : nbe.Class → nbe.Class
  | .Inductive => if S_new n then .Opaque else .Inductive
  | c => c

mutual
def retagHead (S_new : Std.U32 → Bool) : CHead → CHead
  | .rigid k ty => .rigid k (retagVal S_new ty)
  | .loc id i ty val => .loc id i (retagVal S_new ty) val
  | .const n us c => .const n us (retagClass S_new n c)
  | .proj o f r => .proj o f (retagVal S_new r)
  | .stuck fn => .stuck (retagVal S_new fn)
  | .letVal v ty => .letVal (retagVal S_new v) (retagVal S_new ty)

def retagVal (S_new : Std.U32 → Bool) : CVal → CVal
  | .neutral h args => .neutral (retagHead S_new h) (retagSpine S_new args)
  | .lam d σ b => .lam d (retagEnv S_new σ) b
  | .pi d σ b => .pi d (retagEnv S_new σ) b
  | .lamType d σ b => .lamType (retagVal S_new d) (retagEnv S_new σ) b
  | .sort u => .sort u
  | .nat k => .nat k
  | .str e => .str e
  | .unused => .unused

def retagSpine (S_new : Std.U32 → Bool) : List CVal → List CVal
  | [] => []
  | a :: rest => retagVal S_new a :: retagSpine S_new rest

def retagEnv (S_new : Std.U32 → Bool) : CEnv → CEnv
  | .mk s cs => .mk s (retagCells S_new cs)

def retagCells (S_new : Std.U32 → Bool) : List (Option CVal) → List (Option CVal)
  | [] => []
  | none :: cs => none :: retagCells S_new cs
  | some a :: cs => some (retagVal S_new a) :: retagCells S_new cs
end

def retagLocal (S_new : Std.U32 → Bool) (l : LocalCode) : LocalCode :=
  { l with ty := retagVal S_new l.ty }

def retagLocals (S_new : Std.U32 → Bool) (L : Nat → Option LocalCode) : Nat → Option LocalCode :=
  fun lid => (L lid).map (retagLocal S_new)

def retagLocalTable (S_new : Std.U32 → Bool) (T : LocalTable) : LocalTable :=
  fun c => retagLocals S_new (T c)

def retagCtx (S_new : Std.U32 → Bool) (Δ : Ctx) : Ctx :=
  { Δ with locals := retagLocals S_new Δ.locals }

def retagForm (S_new : Std.U32 → Bool) : Form → Form
  | .eval σ e v => .eval (retagEnv S_new σ) e (retagVal S_new v)
  | .apply f a r => .apply (retagVal S_new f) (retagVal S_new a) (retagVal S_new r)
  | .applySpine f args r => .applySpine (retagVal S_new f) (retagSpine S_new args) (retagVal S_new r)
  | .project s n i r => .project (retagVal S_new s) n i (retagVal S_new r)
  | .strList ch cs r => .strList ch cs (retagVal S_new r)
  | .strCtor s r => .strCtor (retagVal S_new s) (retagVal S_new r)
  | .stringType g s τ => .stringType g (retagVal S_new s) (retagVal S_new τ)
  | .asNat v k => .asNat (retagVal S_new v) k
  | .whnf v r => .whnf (retagVal S_new v) (retagVal S_new r)
  | .step v r => .step (retagVal S_new v) (retagVal S_new r)
  | .iotaK k ind np m m' => .iotaK k ind np (retagVal S_new m) (retagVal S_new m')
  | .iotaEta ind m m' => .iotaEta ind (retagVal S_new m) (retagVal S_new m')
  | .iotaLit m m' => .iotaLit (retagVal S_new m) (retagVal S_new m')
  | .iotaCheck k mk n us pre m => .iotaCheck k mk n us (retagSpine S_new pre) (retagVal S_new m)
  | .quotCheck n us pre m => .quotCheck n us (retagSpine S_new pre) (retagVal S_new m)
  | .kCtor ind np m c => .kCtor ind np (retagVal S_new m) (retagVal S_new c)
  | .structEta ind m r => .structEta ind (retagVal S_new m) (retagVal S_new r)
  | .etaProp ty ind us targs p => .etaProp (retagVal S_new ty) ind us (retagSpine S_new targs) p
  | .etaFields m ind f fs acc r => .etaFields (retagVal S_new m) ind f fs (retagVal S_new acc) (retagVal S_new r)
  | .proofOnly ind us targs => .proofOnly ind us (retagSpine S_new targs)
  | .fieldsProofs T => .fieldsProofs (retagVal S_new T)
  | .instMany T args R => .instMany (retagVal S_new T) (retagSpine S_new args) (retagVal S_new R)
  | .majorPremise n us pre D => .majorPremise n us (retagSpine S_new pre) (retagVal S_new D)
  | .sameFamily a e => .sameFamily (retagVal S_new a) (retagVal S_new e)
  | .convArgs xs ys => .convArgs (retagSpine S_new xs) (retagSpine S_new ys)
  | .conv x y => .conv (retagVal S_new x) (retagVal S_new y)
  | .cong x y => .cong (retagVal S_new x) (retagVal S_new y)
  | .congBody x y => .congBody (retagVal S_new x) (retagVal S_new y)
  | .congArgs xs ys => .congArgs (retagSpine S_new xs) (retagSpine S_new ys)
  | .spines h xs ys => .spines (retagHead S_new h) (retagSpine S_new xs) (retagSpine S_new ys)
  | .sigArg n k => .sigArg n k
  | .teleArg T j k => .teleArg (retagVal S_new T) j k
  | .etaConv x y => .etaConv (retagVal S_new x) (retagVal S_new y)
  | .etaConvFields x ind f args => .etaConvFields (retagVal S_new x) ind f (retagSpine S_new args)
  | .etaConvUnder x y t => .etaConvUnder (retagVal S_new x) (retagVal S_new y) (retagVal S_new t)
  | .dom v D => .dom (retagVal S_new v) (retagVal S_new D)
  | .constType n us T => .constType n us (retagVal S_new T)
  | .headTy g h τ => .headTy g (retagHead S_new h) (retagVal S_new τ)
  | .infer g σ e τ => .infer g (retagEnv S_new σ) e (retagVal S_new τ)
  | .vtype g v τ => .vtype g (retagVal S_new v) (retagVal S_new τ)
  | .inst p a τ => .inst (retagVal S_new p) (retagVal S_new a) (retagVal S_new τ)
  | .spine g c T args τ => .spine g (retagVal S_new c) (retagVal S_new T) (retagSpine S_new args) (retagVal S_new τ)
  | .level T u => .level (retagVal S_new T) u
  | .isProp T b => .isProp (retagVal S_new T) b
  | .propGuard p D => .propGuard p (retagVal S_new D)
  | .projProp g st p => .projProp g (retagVal S_new st) p
  | .projType g s st n i τ => .projType g (retagVal S_new s) (retagVal S_new st) n i (retagVal S_new τ)
  | .projFields s n p f i T R => .projFields (retagVal S_new s) n p f i (retagVal S_new T) (retagVal S_new R)
  | .checkValue a σ v t => .checkValue a (retagEnv S_new σ) v t

/-! #### Algebraic and structural lemmas for `rekindWorld` and `retag*` -/

@[simp] theorem rekindWorld_node (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).node = W.node := rfl
@[simp] theorem rekindWorld_srcLevel (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).srcLevel = W.srcLevel := rfl
@[simp] theorem rekindWorld_level (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).level = W.level := rfl
@[simp] theorem rekindWorld_known (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).known = W.known := rfl
@[simp] theorem rekindWorld_natOp (S_new : Std.U32 → Bool) (W : World) : (rekindWorld S_new W).natOp = W.natOp := rfl
@[simp] theorem rekindWorld_authorized (S_new : Std.U32 → Bool) (W : World) :
    (rekindWorld S_new W).authorized = W.authorized := rfl

@[simp] theorem rekindDecl_params (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).params = d.params := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_ty (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).ty = d.ty := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_unsafe (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).unsafe_ = d.unsafe_ := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_partial (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).partial_ = d.partial_ := by unfold rekindDecl; split <;> rfl
@[simp] theorem rekindDecl_safe (S_new : Std.U32 → Bool) (n : Std.U32) (d : DeclInfo) :
    (rekindDecl S_new n d).Safe ↔ d.Safe := by
  simp [DeclInfo.Safe, rekindDecl_unsafe, rekindDecl_partial]

theorem rekindWorld_decl_false {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = false) :
    (rekindWorld S_new W).decl n = W.decl n := by
  simp only [rekindWorld]
  cases hd : W.decl n <;> simp [rekindDecl, h]

theorem rekindWorld_cls_false {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = false) :
    (rekindWorld S_new W).cls n = W.cls n := by
  simp [World.cls, rekindWorld_decl_false h]

theorem rekindWorld_cls_true {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} (h : S_new n = true) :
    (rekindWorld S_new W).cls n = .Opaque := by
  simp only [World.cls, rekindWorld]
  cases hd : W.decl n <;> simp [classOf, rekindDecl, h]

@[simp] theorem rekindWorld_args (S_new : Std.U32 → Bool) (W : World) (us : expr_ast.universe_args.UniverseArgs) :
    (rekindWorld S_new W).args us = W.args us := rfl
@[simp] theorem rekindWorld_schemaDomain (S_new : Std.U32 → Bool) (W : World) (e u : Std.U32) :
    (rekindWorld S_new W).SchemaDomain e u = W.SchemaDomain e u := rfl
@[simp] theorem rekindWorld_schemaListType (S_new : Std.U32 → Bool) (W : World) (l e u : Std.U32) (i : Nat) :
    (rekindWorld S_new W).SchemaListType l e u i = W.SchemaListType l e u i := rfl

theorem rekindWorld_decl_isSome {S_new : Std.U32 → Bool} {W : World} {n : Std.U32} :
    ((rekindWorld S_new W).decl n).isSome = (W.decl n).isSome := by
  simp [rekindWorld]

theorem rekindWorld_known_iff {S_new : Std.U32 → Bool} {W : World} {k : Option Std.U32} {n : Std.U32} :
    (rekindWorld S_new W).Known k n ↔ W.Known k n := by
  simp [World.Known, rekindWorld_decl_isSome]

theorem rekindWorld_reservedSafe_iff {S_new : Std.U32 → Bool} {W : World} {k : Option Std.U32} {n : Std.U32} :
    (rekindWorld S_new W).ReservedSafe k n ↔ W.ReservedSafe k n := by
  constructor
  · rintro ⟨hk, d', hd', hs⟩
    simp only [rekindWorld, Option.map_eq_some_iff] at hd'
    obtain ⟨d, hd, rfl⟩ := hd'
    exact ⟨hk, d, hd, (rekindDecl_safe S_new n d).mp hs⟩
  · rintro ⟨hk, d, hd, hs⟩
    exact ⟨hk, rekindDecl S_new n d, by simp [rekindWorld, hd], (rekindDecl_safe S_new n d).mpr hs⟩

theorem rekindWorld_levelUsesOnly_iff {S_new : Std.U32 → Bool} {W : World} {l : Std.U32} {ps : List Std.U32} :
    (rekindWorld S_new W).LevelUsesOnly l ps ↔ W.LevelUsesOnly l ps := by
  constructor
  · intro h; induction h with
    | zero h1 => exact .zero h1
    | param h1 h2 => exact .param h1 h2
    | succ h1 _ ih => exact .succ h1 ih
    | max h1 _ _ ih1 ih2 => exact .max h1 ih1 ih2
    | imax h1 _ _ ih1 ih2 => exact .imax h1 ih1 ih2
  · intro h; induction h with
    | zero h1 => exact .zero h1
    | param h1 h2 => exact .param h1 h2
    | succ h1 _ ih => exact .succ h1 ih
    | max h1 _ _ ih1 ih2 => exact .max h1 ih1 ih2
    | imax h1 _ _ ih1 ih2 => exact .imax h1 ih1 ih2

theorem rekindWorld_stringTypeSchema_of {S_new : Std.U32 → Bool} {W : World} {e : Std.U32}
    (h : W.StringTypeSchema e) : (rekindWorld S_new W).StringTypeSchema e := by
  rcases h with ⟨hstr, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    h1, hd1, hs1, h2, hd2, hs2, h3, hd3, hs3, h4, hd4, hs4, h5, hd5, hs5,
    h6, hd6, hs6, h7, hd7, hs7, h8, hd8, hs8, h9, hd9, hs9, h10, hd10, hs10,
    s1, s2, s3, s4, s5, s6, s7⟩
  refine ⟨hstr, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    rekindDecl S_new nStr dStr, rekindDecl S_new nOfList dOfList,
    rekindDecl S_new nChar dChar, rekindDecl S_new nOfNat dOfNat,
    rekindDecl S_new nList dList, rekindDecl S_new nNil dNil,
    rekindDecl S_new nCons dCons, rekindDecl S_new nNat dNat,
    rekindDecl S_new nZero dZero, rekindDecl S_new nSucc dSucc, ?_⟩
  refine ⟨h1, by simp [rekindWorld, hd1], by simpa using hs1,
    h2, by simp [rekindWorld, hd2], by simpa using hs2,
    h3, by simp [rekindWorld, hd3], by simpa using hs3,
    h4, by simp [rekindWorld, hd4], by simpa using hs4,
    h5, by simp [rekindWorld, hd5], by simpa using hs5,
    h6, by simp [rekindWorld, hd6], by simpa using hs6,
    h7, by simp [rekindWorld, hd7], by simpa using hs7,
    h8, by simp [rekindWorld, hd8], by simpa using hs8,
    h9, by simp [rekindWorld, hd9], by simpa using hs9,
    h10, by simp [rekindWorld, hd10], by simpa using hs10, ?_⟩
  refine ⟨by simpa [World.SchemaTypeOne] using s1, by simpa using s2,
    by simpa [World.SchemaTypeOne] using s3, by simpa using s4,
    by simpa using s5, by simpa using s6, by simpa using s7⟩

theorem retagSpine_eq_map (S_new : Std.U32 → Bool) (xs : List CVal) :
    retagSpine S_new xs = xs.map (retagVal S_new) := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [retagSpine, ih]

theorem retagCells_eq_map (S_new : Std.U32 → Bool) (cs : List (Option CVal)) :
    retagCells S_new cs = cs.map (Option.map (retagVal S_new)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [retagCells, ih]

@[simp] theorem retagSpine_length (S_new : Std.U32 → Bool) (xs : List CVal) :
    (retagSpine S_new xs).length = xs.length := by
  rw [retagSpine_eq_map, List.length_map]

@[simp] theorem retagSpine_append (S_new : Std.U32 → Bool) (xs ys : List CVal) :
    retagSpine S_new (xs ++ ys) = retagSpine S_new xs ++ retagSpine S_new ys := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_take (S_new : Std.U32 → Bool) (n : Nat) (xs : List CVal) :
    retagSpine S_new (xs.take n) = (retagSpine S_new xs).take n := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_drop (S_new : Std.U32 → Bool) (n : Nat) (xs : List CVal) :
    retagSpine S_new (xs.drop n) = (retagSpine S_new xs).drop n := by
  simp [retagSpine_eq_map]

@[simp] theorem retagSpine_getElem? (S_new : Std.U32 → Bool) (xs : List CVal) (i : Nat) :
    (retagSpine S_new xs)[i]? = xs[i]?.map (retagVal S_new) := by
  simp [retagSpine_eq_map]

@[simp] theorem retagEnv_substOpt (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).substOpt = σ.substOpt := by cases σ; rfl
@[simp] theorem retagEnv_subst (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).subst = σ.subst := by cases σ; rfl
@[simp] theorem retagEnv_noSubst (S_new : Std.U32 → Bool) (σ : CEnv) :
    (retagEnv S_new σ).noSubst = σ.noSubst := by cases σ; rfl
@[simp] theorem retagEnv_empty (S_new : Std.U32 → Bool) :
    retagEnv S_new CEnv.empty = CEnv.empty := rfl
@[simp] theorem retagEnv_push (S_new : Std.U32 → Bool) (σ : CEnv) (a : CVal) :
    retagEnv S_new (σ.push a) = (retagEnv S_new σ).push (retagVal S_new a) := by
  cases σ; rfl
@[simp] theorem retagEnv_cell (S_new : Std.U32 → Bool) (σ : CEnv) (i : Nat) :
    (retagEnv S_new σ).cell i = (σ.cell i).map (retagVal S_new) := by
  cases σ with | mk s cs =>
  simp only [retagEnv, CEnv.cell, CEnv.cells, retagCells_eq_map, List.getElem?_map]
  cases cs[i]? with
  | none => rfl
  | some oc => cases oc <;> rfl
@[simp] theorem retagVal_rigidVar (S_new : Std.U32 → Bool) (k : Nat) (d : CVal) :
    retagVal S_new (.rigidVar k d) = .rigidVar k (retagVal S_new d) := rfl
@[simp] theorem retagHead_bare (S_new : Std.U32 → Bool) (h : CHead) :
    retagVal S_new h.bare = (retagHead S_new h).bare := rfl
@[simp] theorem retagVal_snocApp (S_new : Std.U32 → Bool) (v a : CVal) :
    retagVal S_new (v.snocApp a) = (retagVal S_new v).snocApp (retagVal S_new a) := by
  cases v <;> simp [CVal.snocApp, retagVal, retagSpine_eq_map]
@[simp] theorem retagLocal_code (S_new : Std.U32 → Bool) (l : LocalCode) (lid : Nat) :
    retagVal S_new (l.code lid) = (retagLocal S_new l).code lid := rfl
@[simp] theorem retagCtx_rescope (S_new : Std.U32 → Bool) (Δ : Ctx) (ps : List Std.U32) (sc : Nat) (u p : Bool) :
    retagCtx S_new (Δ.rescope ps sc u p) = (retagCtx S_new Δ).rescope ps sc u p := rfl
@[simp] theorem retagCtx_params (S_new : Std.U32 → Bool) (Δ : Ctx) : (retagCtx S_new Δ).params = Δ.params := rfl
@[simp] theorem retagCtx_unsafe (S_new : Std.U32 → Bool) (Δ : Ctx) : (retagCtx S_new Δ).unsafe_ = Δ.unsafe_ := rfl
@[simp] theorem retagCtx_allows (S_new : Std.U32 → Bool) (Δ : Ctx) (u : Lvl) :
    (retagCtx S_new Δ).Allows u ↔ Δ.Allows u := Iff.rfl

theorem retagEnv_isRoot {S_new : Std.U32 → Bool} {σ : CEnv} {ps : List Std.U32} {us : List Lvl}
    (h : σ.IsRoot ps us) : (retagEnv S_new σ).IsRoot ps us := by
  cases σ with | mk s cs =>
  rcases h with ⟨hcs, hsub⟩
  dsimp [CEnv.cells] at hcs
  subst hcs
  exact ⟨rfl, hsub⟩

theorem retagEnv_restricts {S_new : Std.U32 → Bool} {σ' σ : CEnv} (h : σ'.Restricts σ) :
    (retagEnv S_new σ').Restricts (retagEnv S_new σ) := by
  refine ⟨by simpa using h.1, fun i a ha => ?_⟩
  rw [retagEnv_cell, Option.map_eq_some_iff] at ha
  obtain ⟨a₀, ha₀, rfl⟩ := ha
  rw [retagEnv_cell, h.2 i a₀ ha₀]; rfl

@[simp] theorem lvl_under_retag (S_new : Std.U32 → Bool) (u : Lvl) (σ : CEnv) :
    u.under (retagEnv S_new σ) = u.under σ := by
  funext φ; simp [Lvl.under]

theorem avoids_rekind_iff {S_new : Std.U32 → Bool} {W : World} {e : Std.U32} {i : Nat} :
    Avoids (rekindWorld S_new W) e i ↔ Avoids W e i :=
  avoids_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl

theorem agree_retag {S_new : Std.U32 → Bool} {W : World} {e : Std.U32} {σ σ' : CEnv}
    (h : Agree W e σ σ') : Agree (rekindWorld S_new W) e (retagEnv S_new σ) (retagEnv S_new σ') :=
  ⟨by simpa using h.1, fun i hna => by
    rw [retagEnv_cell, retagEnv_cell, h.2 i (fun ha => hna (avoids_rekind_iff.mpr ha))]⟩

theorem piAvoids_retag {S_new : Std.U32 → Bool} {W : World} {v : CVal} (h : PiAvoids W v) :
    PiAvoids (rekindWorld S_new W) (retagVal S_new v) := by
  cases v <;> simp [PiAvoids, retagVal] at h ⊢
  all_goals exact avoids_rekind_iff.mpr h

theorem sameClosure_retag {S_new : Std.U32 → Bool} {W : World} {x y : CVal} (h : SameClosure W x y) :
    SameClosure (rekindWorld S_new W) (retagVal S_new x) (retagVal S_new y) := by
  cases x <;> cases y <;> simp [SameClosure, retagVal] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl, h1, h2, h3⟩
    exact ⟨rfl, rfl,
      fun i hna => by rw [h1 i (fun ha => hna (avoids_rekind_iff.mpr ha))],
      fun i hna => by rw [h2 i (fun ha => hna (avoids_rekind_iff.mpr ha))], h3⟩

theorem isPi_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsPi (retagVal S_new v) ↔ IsPi v := by
  cases v <;> simp [IsPi, retagVal]
theorem isTypeV_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsTypeV (retagVal S_new v) ↔ IsTypeV v := by
  cases v <;> simp [IsTypeV, retagVal]
theorem isTypeOrLit_retag_iff (S_new : Std.U32 → Bool) (v : CVal) :
    IsTypeOrLit (retagVal S_new v) ↔ IsTypeOrLit v := by
  cases v <;> simp [IsTypeOrLit, retagVal]
theorem isCtorV_retag_iff (S_new : Std.U32 → Bool) (v : CVal) : IsCtorV (retagVal S_new v) ↔ IsCtorV v := by
  cases v with
  | neutral h args =>
    cases h with
    | const n us c =>
      cases c with
      | Inductive => cases hs : S_new n <;> simp [IsCtorV, retagVal, retagHead, retagClass, hs]
      | _ => simp [IsCtorV, retagVal, retagHead, retagClass]
    | _ => simp [IsCtorV, retagVal, retagHead]
  | _ => simp [IsCtorV, retagVal]

theorem etaGrade_retag {S_new : Std.U32 → Bool} {m : CVal} {g : Grade} (h : m.EtaGrade g) :
    (retagVal S_new m).EtaGrade g := by
  rcases h with ⟨hd, args, rfl, rfl⟩
  refine ⟨retagHead S_new hd, retagSpine S_new args, rfl, ?_⟩
  cases hd <;> rfl

mutual
theorem retagVal_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ v : CVal, v.Below k → (retagVal S_new v).Below k
  | .neutral h args, .neutral hh ha =>
      .neutral (retagHead_below S_new k h hh) (retagSpine_below S_new k args ha)
  | .lam _ σ _, .lam hσ => .lam (retagEnv_below S_new k σ hσ)
  | .pi _ σ _, .pi hσ => .pi (retagEnv_below S_new k σ hσ)
  | .lamType d σ _, .lamType hd hσ =>
      .lamType (retagVal_below S_new k d hd) (retagEnv_below S_new k σ hσ)
  | .sort _, .sort => .sort
  | .nat _, .nat => .nat
  | .str _, .str => .str
  | .unused, .unused => .unused

theorem retagHead_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ h : CHead, h.Below k → (retagHead S_new h).Below k
  | .rigid _ ty, .rigid hlt hty => .rigid hlt (retagVal_below S_new k ty hty)
  | .loc _ _ ty _, .loc hty => .loc (retagVal_below S_new k ty hty)
  | .const _ _ _, .const => .const
  | .proj _ _ recv, .proj hr => .proj (retagVal_below S_new k recv hr)
  | .stuck fn, .stuck hf => .stuck (retagVal_below S_new k fn hf)
  | .letVal v ty, .letVal hv hty => .letVal (retagVal_below S_new k v hv) (retagVal_below S_new k ty hty)

theorem retagSpine_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ xs : List CVal, (∀ a ∈ xs, a.Below k) → ∀ a ∈ retagSpine S_new xs, a.Below k
  | [], _, _, h => by cases h
  | x :: xs, hx, a, ha => by
    simp only [retagSpine, List.mem_cons] at ha
    rcases ha with rfl | hmem
    · exact retagVal_below S_new k x (hx x (List.mem_cons_self ..))
    · exact retagSpine_below S_new k xs (fun b hb => hx b (List.mem_cons_of_mem _ hb)) a hmem

theorem retagEnv_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ σ : CEnv, σ.Below k → (retagEnv S_new σ).Below k
  | .mk _ cs, .mk hcs => .mk (retagCells_below S_new k cs hcs)

theorem retagCells_below (S_new : Std.U32 → Bool) (k : Nat) :
    ∀ cs : List (Option CVal), (∀ a, some a ∈ cs → a.Below k) →
      ∀ a, some a ∈ retagCells S_new cs → a.Below k
  | [], _, _, h => by cases h
  | none :: cs, hcs, a, ha => by
    simp only [retagCells, List.mem_cons, reduceCtorEq, false_or] at ha
    exact retagCells_below S_new k cs (fun b hb => hcs b (List.mem_cons_of_mem _ hb)) a ha
  | some x :: cs, hcs, a, ha => by
    simp only [retagCells, List.mem_cons, Option.some.injEq] at ha
    rcases ha with rfl | hmem
    · exact retagVal_below S_new k x (hcs x (List.mem_cons_self ..))
    · exact retagCells_below S_new k cs (fun b hb => hcs b (List.mem_cons_of_mem _ hb)) a hmem
end

private theorem retag_neutral_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (h : CHead) (args : List CVal) (c : Std.U32)
    (hh : CHeadNames node (retagHead S_new h) c ↔ CHeadNames node h c)
    (hs : CValListNames node (retagSpine S_new args) c ↔ CValListNames node args c) :
    CValNames node (retagVal S_new (.neutral h args)) c ↔ CValNames node (.neutral h args) c :=
  ⟨fun hv => by cases hv with
    | neuHead h1 => exact .neuHead (hh.mp h1)
    | neuSpine hm h1 =>
      obtain ⟨a, ha, haN⟩ := hs.mp ⟨_, hm, h1⟩
      exact .neuSpine ha haN,
   fun hv => by cases hv with
    | neuHead h1 => exact .neuHead (hh.mpr h1)
    | neuSpine hm h1 =>
      obtain ⟨a, ha, haN⟩ := hs.mpr ⟨_, hm, h1⟩
      exact .neuSpine ha haN⟩

private theorem retag_lam_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (dom : Std.U32) (σ : CEnv) (body : Std.U32) (c : Std.U32)
    (he : CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c) :
    CValNames node (retagVal S_new (.lam dom σ body)) c ↔ CValNames node (.lam dom σ body) c :=
  ⟨fun hv => by cases hv with
    | lamDom h1 => exact .lamDom h1
    | lamBody h1 => exact .lamBody h1
    | lamEnv h1 => exact .lamEnv (he.mp h1),
   fun hv => by cases hv with
    | lamDom h1 => exact .lamDom h1
    | lamBody h1 => exact .lamBody h1
    | lamEnv h1 => exact .lamEnv (he.mpr h1)⟩

private theorem retag_pi_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (dom : Std.U32) (σ : CEnv) (body : Std.U32) (c : Std.U32)
    (he : CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c) :
    CValNames node (retagVal S_new (.pi dom σ body)) c ↔ CValNames node (.pi dom σ body) c :=
  ⟨fun hv => by cases hv with
    | piDom h1 => exact .piDom h1
    | piBody h1 => exact .piBody h1
    | piEnv h1 => exact .piEnv (he.mp h1),
   fun hv => by cases hv with
    | piDom h1 => exact .piDom h1
    | piBody h1 => exact .piBody h1
    | piEnv h1 => exact .piEnv (he.mpr h1)⟩

private theorem retag_lamType_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (d : CVal) (σ : CEnv) (body : Std.U32) (c : Std.U32)
    (hd : CValNames node (retagVal S_new d) c ↔ CValNames node d c)
    (he : CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c) :
    CValNames node (retagVal S_new (.lamType d σ body)) c ↔ CValNames node (.lamType d σ body) c :=
  ⟨fun hv => by cases hv with
    | lamTypeDom h1 => exact .lamTypeDom (hd.mp h1)
    | lamTypeBody h1 => exact .lamTypeBody h1
    | lamTypeEnv h1 => exact .lamTypeEnv (he.mp h1),
   fun hv => by cases hv with
    | lamTypeDom h1 => exact .lamTypeDom (hd.mpr h1)
    | lamTypeBody h1 => exact .lamTypeBody h1
    | lamTypeEnv h1 => exact .lamTypeEnv (he.mpr h1)⟩

private theorem retag_spine_cons_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (x : CVal) (xs : List CVal) (c : Std.U32)
    (hx : CValNames node (retagVal S_new x) c ↔ CValNames node x c)
    (hTail : CValListNames node (retagSpine S_new xs) c ↔ CValListNames node xs c) :
    CValListNames node (retagSpine S_new (x :: xs)) c ↔ CValListNames node (x :: xs) c :=
  ⟨fun ⟨v, hv, hvN⟩ => by
    simp only [retagSpine, List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨x, List.mem_cons_self .., hx.mp hvN⟩
    · obtain ⟨a, ha, haN⟩ := hTail.mp ⟨v, hmem, hvN⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, haN⟩,
   fun ⟨v, hv, hvN⟩ => by
    simp only [List.mem_cons] at hv
    rcases hv with he | hmem
    · subst v
      exact ⟨retagVal S_new x, List.mem_cons_self .., hx.mpr hvN⟩
    · obtain ⟨a, ha, haN⟩ := hTail.mpr ⟨v, hmem, hvN⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, haN⟩⟩

private theorem retag_cells_cons_names (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool)
    (x : CVal) (cs : List (Option CVal)) (c : Std.U32)
    (hx : CValNames node (retagVal S_new x) c ↔ CValNames node x c)
    (hTail : (∃ a, some a ∈ retagCells S_new cs ∧ CValNames node a c) ↔
      (∃ a, some a ∈ cs ∧ CValNames node a c)) :
    (∃ a, some a ∈ retagCells S_new (some x :: cs) ∧ CValNames node a c) ↔
      (∃ a, some a ∈ (some x :: cs) ∧ CValNames node a c) :=
  ⟨fun ⟨a, ha, haN⟩ => by
    simp only [retagCells, List.mem_cons, Option.some.injEq] at ha
    rcases ha with rfl | hmem
    · exact ⟨x, List.mem_cons_self .., hx.mp haN⟩
    · obtain ⟨b, hb, hbN⟩ := hTail.mp ⟨a, hmem, haN⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩,
   fun ⟨a, ha, haN⟩ => by
    simp only [List.mem_cons, Option.some.injEq] at ha
    rcases ha with he | hmem
    · subst a
      exact ⟨retagVal S_new x, List.mem_cons_self .., hx.mpr haN⟩
    · obtain ⟨b, hb, hbN⟩ := hTail.mpr ⟨a, hmem, haN⟩
      exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩⟩

/- `retagVal` preserves all declaration names (`CValNames`, `CHeadNames`, `CEnvNames`). -/
mutual
theorem retagHead_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (h : CHead) (c : Std.U32), CHeadNames node (retagHead S_new h) c ↔ CHeadNames node h c
  | .rigid _ ty, c => ⟨fun h => by cases h with | rigid h1 => exact .rigid ((retagVal_names_iff node S_new ty c).mp h1),
      fun h => by cases h with | rigid h1 => exact .rigid ((retagVal_names_iff node S_new ty c).mpr h1)⟩
  | .loc _ _ ty _, c =>
      ⟨fun h => by cases h with
        | locTy h1 => exact .locTy ((retagVal_names_iff node S_new ty c).mp h1)
        | locVal h1 => exact .locVal h1,
       fun h => by cases h with
        | locTy h1 => exact .locTy ((retagVal_names_iff node S_new ty c).mpr h1)
        | locVal h1 => exact .locVal h1⟩
  | .const _ _ _, _ => ⟨fun h => by cases h; exact .const, fun h => by cases h; exact .const⟩
  | .proj _ _ recv, c =>
      ⟨fun h => by cases h with
        | projOwner => exact .projOwner
        | projRecv h1 => exact .projRecv ((retagVal_names_iff node S_new recv c).mp h1),
       fun h => by cases h with
        | projOwner => exact .projOwner
        | projRecv h1 => exact .projRecv ((retagVal_names_iff node S_new recv c).mpr h1)⟩
  | .stuck fn, c =>
      ⟨fun h => by cases h with | stuck h1 => exact .stuck ((retagVal_names_iff node S_new fn c).mp h1),
       fun h => by cases h with | stuck h1 => exact .stuck ((retagVal_names_iff node S_new fn c).mpr h1)⟩
  | .letVal v ty, c =>
      ⟨fun h => by
          cases h with
          | letVal h1 => exact .letVal ((retagVal_names_iff node S_new v c).mp h1)
          | letTy h1 => exact .letTy ((retagVal_names_iff node S_new ty c).mp h1),
       fun h => by
          cases h with
          | letVal h1 => exact .letVal ((retagVal_names_iff node S_new v c).mpr h1)
          | letTy h1 => exact .letTy ((retagVal_names_iff node S_new ty c).mpr h1)⟩
termination_by structural h => h

theorem retagVal_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (v : CVal) (c : Std.U32), CValNames node (retagVal S_new v) c ↔ CValNames node v c
  | .neutral h args, c =>
    retag_neutral_names node S_new h args c (retagHead_names_iff node S_new h c) (retagSpine_names_iff node S_new args c)
  | .lam dom σ body, c =>
    retag_lam_names node S_new dom σ body c (retagEnv_names_iff node S_new σ c)
  | .pi dom σ body, c =>
    retag_pi_names node S_new dom σ body c (retagEnv_names_iff node S_new σ c)
  | .lamType d σ body, c =>
    retag_lamType_names node S_new d σ body c (retagVal_names_iff node S_new d c) (retagEnv_names_iff node S_new σ c)
  | .sort _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .nat _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .str _, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | .unused, _ => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
termination_by structural v => v

theorem retagSpine_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (xs : List CVal) (c : Std.U32), CValListNames node (retagSpine S_new xs) c ↔ CValListNames node xs c
  | [], _ => Iff.intro (fun ⟨_, h, _⟩ => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | x :: xs, c =>
    retag_spine_cons_names node S_new x xs c
      (retagVal_names_iff node S_new x c) (retagSpine_names_iff node S_new xs c)
termination_by structural xs => xs

theorem retagEnv_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (σ : CEnv) (c : Std.U32), CEnvNames node (retagEnv S_new σ) c ↔ CEnvNames node σ c
  | .mk _ cs, c =>
      ⟨fun h => by cases h with
        | cell hm hN =>
          obtain ⟨a, ha, haN⟩ := (retagCells_names_iff node S_new cs c).mp ⟨_, hm, hN⟩
          exact .cell ha haN,
       fun h => by cases h with
        | cell hm hN =>
          obtain ⟨a, ha, haN⟩ := (retagCells_names_iff node S_new cs c).mpr ⟨_, hm, hN⟩
          exact .cell ha haN⟩
termination_by structural σ => σ

theorem retagCells_names_iff (node : Std.U32 → Option expr_ast.Node) (S_new : Std.U32 → Bool) :
    ∀ (cs : List (Option CVal)) (c : Std.U32),
      (∃ a, some a ∈ retagCells S_new cs ∧ CValNames node a c) ↔
      (∃ a, some a ∈ cs ∧ CValNames node a c)
  | [], _ => Iff.intro (fun ⟨_, h, _⟩ => nomatch h) (fun ⟨_, h, _⟩ => nomatch h)
  | none :: cs, c =>
      ⟨fun ⟨a, ha, haN⟩ => by
        simp only [retagCells, List.mem_cons, reduceCtorEq, false_or] at ha
        obtain ⟨b, hb, hbN⟩ := (retagCells_names_iff node S_new cs c).mp ⟨a, ha, haN⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩,
       fun ⟨a, ha, haN⟩ => by
        simp only [List.mem_cons, reduceCtorEq, false_or] at ha
        obtain ⟨b, hb, hbN⟩ := (retagCells_names_iff node S_new cs c).mpr ⟨a, ha, haN⟩
        exact ⟨b, List.mem_cons_of_mem _ hb, hbN⟩⟩
  | some x :: cs, c =>
    retag_cells_cons_names node S_new x cs c
      (retagVal_names_iff node S_new x c) (retagCells_names_iff node S_new cs c)
termination_by structural cs => cs

end


/-! ### 2. B2-2: Stage-1 `Derives` Transfer (`derives_rekind_stage1`) -/

/-- Stage-1 physical world invariant for newly declared inductive formers `S_new`:
every `n ∈ S_new` is declared as `.Inductive` whose constructors are NOT yet declared, and no
existing `.Constructor` points to any `n ∈ S_new`. -/
structure Stage1World (W : World) (S_new : Std.U32 → Bool) : Prop where
  isIndNoCtor : ∀ n, S_new n = true →
    ∃ d np ni ctors rec refl nst all res idx,
      W.decl n = some d ∧ d.kind = .Inductive np ni ctors rec refl nst all res idx ∧
      ∀ c ∈ ctors.val, W.decl c = none
  noCtorParent : ∀ c cd ind np nf,
    W.decl c = some cd → cd.kind = .Constructor ind np nf → S_new ind = false

namespace Stage1World

theorem not_new_of_nonInd {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {d : DeclInfo} (hd : W.decl n = some d)
    (hni : ∀ np ni ctors rec refl nst all res idx, d.kind ≠ .Inductive np ni ctors rec refl nst all res idx) :
    S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, hd', hk', _⟩ := hS1.isIndNoCtor n h
    rw [hd] at hd'; cases hd'
    exact (hni np ni ctors rec refl nst all res idx hk').elim

theorem not_new_of_cls_ne_ind {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {c : nbe.Class} (hc : W.ClassIs n c) (hne : c ≠ .Inductive) :
    S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, hd, hk, _⟩ := hS1.isIndNoCtor n h
    have hcls : W.cls n = .Inductive := by simp [World.cls, classOf, hd, hk]
    exact (hne (hc.1.symm.trans hcls)).elim

theorem not_new_of_ind_ctor_decl {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n c : Std.U32} {d : DeclInfo} {np ni ctors rec refl nst all res idx}
    (hd : W.decl n = some d) (hk : d.kind = .Inductive np ni ctors rec refl nst all res idx)
    (hmem : c ∈ ctors.val) (hc : (W.decl c).isSome) : S_new n = false := by
  cases h : S_new n
  · rfl
  · obtain ⟨d', _, _, ctors', _, _, _, _, _, _, hd', hk', hnone⟩ := hS1.isIndNoCtor n h
    rw [hd] at hd'; cases hd'
    rw [hk] at hk'; cases hk'
    rw [hnone c hmem] at hc
    simp at hc

theorem classFits_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {c : nbe.Class} (hf : W.ClassFits n c) :
    (rekindWorld S_new W).ClassFits n (retagClass S_new n c) := by
  cases h : S_new n
  · have hrc : retagClass S_new n c = c := by cases c <;> simp [retagClass, h]
    rw [hrc, World.ClassFits, rekindWorld_cls_false h]
    exact hf
  · obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, hd, hk, _⟩ := hS1.isIndNoCtor n h
    have hcls : W.cls n = .Inductive := by simp [World.cls, classOf, hd, hk]
    rcases hf with rfl | rfl
    · rw [hcls]; simp [retagClass, h, World.ClassFits]
    · simp [retagClass, World.ClassFits]

theorem named_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {us : List Lvl} {v : CVal} (hn : W.Named n us v) :
    (rekindWorld S_new W).Named n us (retagVal S_new v) := by
  rcases hn with ⟨c, hf, rfl⟩
  exact ⟨retagClass S_new n c, hS1.classFits_retag hf, rfl⟩

theorem sameHead_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {h₁ h₂ : CHead} (hs : SameHead W h₁ h₂) :
    SameHead (rekindWorld S_new W) (retagHead S_new h₁) (retagHead S_new h₂) := by
  cases h₁ <;> cases h₂ <;> simp [SameHead, retagHead] at hs ⊢
  · rcases hs with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases hs with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases hs with ⟨rfl, rfl, hf1, hf2⟩
    exact ⟨rfl, rfl, hS1.classFits_retag hf1, hS1.classFits_retag hf2⟩
  · rcases hs with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  · subst hs; rfl
  · rcases hs with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem neutralApp_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {h : CHead} {args : List CVal} {a : CVal} (hna : NeutralApplication W h args a) :
    NeutralApplication (rekindWorld S_new W) (retagHead S_new h) (retagSpine S_new args) (retagVal S_new a) := by
  have hctor_inv : ∀ {hd : CHead} {n us}, retagHead S_new hd = .const n us .Constructor →
      hd = .const n us .Constructor := by
    intro hd n us heq
    cases hd with
    | const n' us' c =>
      cases c with
      | Inductive =>
        simp only [retagHead, retagClass] at heq
        cases hs : S_new n' <;> simp [hs] at heq
      | Constructor =>
        simp only [retagHead, retagClass, CHead.const.injEq] at heq
        rcases heq with ⟨rfl, rfl, _⟩; rfl
      | _ => simp [retagHead, retagClass] at heq
    | _ => simp [retagHead] at heq
  intro n us k hhd hsp ha
  have hh := hctor_inv hhd
  have hargs : args = [] := by cases args <;> simp [retagSpine] at hsp; rfl
  have ha' : a = .nat k := by cases a <;> simp [retagVal] at ha; subst ha; rfl
  have hci := hna n us k hh hargs ha'
  have hfn := hS1.not_new_of_cls_ne_ind hci (fun h => by cases h)
  exact ⟨by rw [rekindWorld_cls_false hfn]; exact hci.1, hci.2⟩

theorem projStuck_retag {W : World} {S_new : Std.U32 → Bool}
    {s : CVal} {n : Std.U32} {i : Nat} (hp : ProjStuck W s n i) :
    ProjStuck (rekindWorld S_new W) (retagVal S_new s) n i := by
  cases s with
  | neutral h args =>
    cases h with
    | const c us cls =>
      cases cls with
      | Constructor =>
        simp only [ProjStuck, retagVal, retagHead, retagClass] at hp ⊢
        obtain ⟨d, hd, hbad⟩ := hp
        cases hs : S_new c
        · refine ⟨d, by rw [rekindWorld_decl_false hs]; exact hd, fun n' p f hk => ?_⟩
          simpa only [retagSpine_length] using hbad n' p f hk
        · refine ⟨rekindDecl S_new c d, by simp [rekindWorld, hd], fun n' p f hk => ?_⟩
          simp [rekindDecl, hs] at hk
      | Inductive =>
        simp only [retagVal, retagHead, retagClass]
        cases S_new c <;> trivial
      | _ => trivial
    | _ => trivial
  | str _ | sort _ | pi _ _ _ | lam _ _ _ | nat _ => trivial
  | _ => cases hp

theorem natZeroV_retag {W : World} {S_new : Std.U32 → Bool} {v : CVal} (h : NatZeroV W v) :
    NatZeroV (rekindWorld S_new W) (retagVal S_new v) := by
  cases v with
  | nat k => cases k with | zero => trivial | succ _ => cases h
  | neutral hd args =>
    cases hd with
    | const z us cls =>
      cases cls with
      | Constructor =>
        cases args with
        | nil => exact h
        | cons _ _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem natPredV_retag {W : World} {S_new : Std.U32 → Bool} {v p : CVal} (h : NatPredV W v p) :
    NatPredV (rekindWorld S_new W) (retagVal S_new v) (retagVal S_new p) := by
  cases v with
  | nat k =>
    cases k with
    | zero => cases h
    | succ k' => simp [NatPredV] at h; subst h; rfl
  | neutral hd args =>
    cases hd with
    | const s us cls =>
      cases cls with
      | Constructor =>
        cases args with
        | cons a rest =>
          cases rest with
          | nil =>
            rcases h with ⟨hkn, rfl⟩
            exact ⟨hkn, rfl⟩
          | cons _ _ => cases h
        | nil => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem natCtor_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {k : Nat} {c : CVal} (h : NatCtor W k c) :
    NatCtor (rekindWorld S_new W) k (retagVal S_new c) := by
  cases k with
  | zero =>
    obtain ⟨z, hrs, hnm⟩ := h
    exact ⟨z, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | succ k' =>
    obtain ⟨s, hrs, cls, hf, rfl⟩ := h
    exact ⟨s, rekindWorld_reservedSafe_iff.mpr hrs, retagClass S_new s cls, hS1.classFits_retag hf, rfl⟩

theorem nativeResult_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {op : native.Op} {x y : Nat} {r : CVal} (h : NativeResult W op x y r) :
    NativeResult (rekindWorld S_new W) op x y (retagVal S_new r) := by
  cases op with
  | Beq =>
    simp only [NativeResult] at h ⊢
    by_cases hxy : (x == y) = true
    · simp only [hxy] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
    · simp only [hxy] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | Ble =>
    simp only [NativeResult] at h ⊢
    by_cases hxy : x ≤ y
    · simp only [hxy, ↓reduceIte] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
    · simp only [hxy, ↓reduceIte] at h ⊢
      obtain ⟨b, hrs, hnm⟩ := h
      exact ⟨b, rekindWorld_reservedSafe_iff.mpr hrs, hS1.named_retag hnm⟩
  | _ => simp only [NativeResult] at h ⊢; subst h; rfl

theorem stringWrapper_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {ol : Std.U32} (h : W.StringWrapper ol) : (rekindWorld S_new W).StringWrapper ol := by
  obtain ⟨hkn, d, value, hints, dom, body, hd, hk, hs, hval⟩ := h
  have hfn := hS1.not_new_of_nonInd hd (by intro _ _ _ _ _ _ _ _ _ h'; rw [hk] at h'; cases h')
  exact ⟨hkn, d, value, hints, dom, body, by rw [rekindWorld_decl_false hfn]; exact hd, hk, hs, hval⟩

theorem absentArg_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {n : Std.U32} {i : Nat} (h : AbsentArg W n i) : AbsentArg (rekindWorld S_new W) n i := by
  obtain ⟨d, value, hints, k, body, t, dom, rest, hd, hk, hs, hl, hlt, hav, hp, hnt, hav2⟩ := h
  have hfn := hS1.not_new_of_nonInd hd (by intro _ _ _ _ _ _ _ _ _ h'; rw [hk] at h'; cases h')
  exact ⟨d, value, hints, k, body, t, dom, rest, by rw [rekindWorld_decl_false hfn]; exact hd, hk, hs,
    (lamsTo_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl).mpr hl, hlt,
    avoids_rekind_iff.mpr hav,
    (pisTo_world_eq (W₁ := rekindWorld S_new W) (W₂ := W) rfl).mpr hp, hnt,
    avoids_rekind_iff.mpr hav2⟩

theorem tagRel_retag {W : World} {S_new : Std.U32 → Bool} (hS1 : Stage1World W S_new)
    {k : TagKind} {x y : k.Code} (ht : TagRel W.ClassFits k x y) :
    match k, x, y with
    | .val, x, y => TagRel (rekindWorld S_new W).ClassFits .val (retagVal S_new x) (retagVal S_new y)
    | .head, x, y => TagRel (rekindWorld S_new W).ClassFits .head (retagHead S_new x) (retagHead S_new y)
    | .spine, x, y => TagRel (rekindWorld S_new W).ClassFits .spine (retagSpine S_new x) (retagSpine S_new y)
    | .env, x, y => TagRel (rekindWorld S_new W).ClassFits .env (retagEnv S_new x) (retagEnv S_new y)
    | .cells, x, y => TagRel (rekindWorld S_new W).ClassFits .cells (retagCells S_new x) (retagCells S_new y) := by
  induction ht with
  | neutral _ _ ih1 ih2 => exact .neutral ih1 ih2
  | lam _ ih => exact .lam ih
  | pi _ ih => exact .pi ih
  | lamType _ _ ih1 ih2 => exact .lamType ih1 ih2
  | sort => exact .sort
  | nat => exact .nat
  | str => exact .str
  | unused => exact .unused
  | rigid _ ih => exact .rigid ih
  | loc _ ih => exact .loc ih
  | const hf1 hf2 => exact .const (hS1.classFits_retag hf1) (hS1.classFits_retag hf2)
  | proj _ ih => exact .proj ih
  | stuck _ ih => exact .stuck ih
  | letVal _ _ ihv iht => exact .letVal ihv iht
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2
  | env _ ih => exact .env ih
  | cellsNil => exact .cellsNil
  | none _ ih => exact .none ih
  | some _ _ ih1 ih2 => exact .some ih1 ih2

end Stage1World

/-- Helper: `.constType n us T` implies `(W.decl n).isSome`. -/
theorem derives_constType_decl {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl} {T : CVal}
    (h : Derives W Δ (.constType n us T)) : (W.decl n).isSome := by
  cases h with
  | constType hd _ _ _ => simp [hd]

/-- Helper: applying a spine to an `.Opaque` constant neutral preserves the head `.const n us .Opaque`. -/
theorem derives_applySpine_neutral_opaque {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl}
    {args xs : List CVal} {r : CVal}
    (h : Derives W Δ (.applySpine (.neutral (.const n us .Opaque) args) xs r)) :
    ∃ args', r = .neutral (.const n us .Opaque) args' := by
  generalize hf : Form.applySpine (.neutral (.const n us .Opaque) args) xs r = fm at h
  induction h generalizing args xs with
  | applySpineNil =>
    cases hf; exact ⟨args, rfl⟩
  | applySpineCons ha _ _ ih2 =>
    cases hf
    cases ha with
    | neutralApp _ => exact ih2 rfl
    | stuckApp hs => cases hs
  | _ => cases hf

/-- Helper: `.vtype g (.neutral (.const n us cls) args) τ` requires `(W.decl n).isSome`. -/
theorem derives_vtype_const_decl {W : World} {Δ : Ctx} {g : Grade} {n : Std.U32} {us : List Lvl}
    {cls : nbe.Class} {args : List CVal} {τ : CVal}
    (h : Derives W Δ (.vtype g (.neutral (.const n us cls) args) τ)) :
    (W.decl n).isSome := by
  generalize hf : Form.vtype g (.neutral (.const n us cls) args) τ = fm at h
  induction h generalizing g cls args τ with
  | vPiIO hpi _ _ => cases hf; cases hpi
  | vNeutral hhd _ _ _ =>
    cases hf
    cases hhd with
    | headConst hd _ _ _ => simp [hd]
  | vtypeVariant htv _ ih =>
    cases hf
    cases htv with
    | neutral hhd _ =>
      cases hhd with
      | const _ _ => exact ih rfl
  | vtypeIOOfFull _ ih =>
    cases hf
    exact ih rfl
  | _ => cases hf

/-- Induction motive for `derives_rekind_stage1`: unconditional on every form except
`.projProp .full (.neutral (.const n _ _) _) _`, which is gated on `S_new n = false` (always
discharged at its unique consumer `projType` via `constType ctor`). -/
def RekindMotive (S_new : Std.U32 → Bool) (W : World) (Δ : Ctx) (f : Form) : Prop :=
  match f with
  | .projProp .full (.neutral (.const n _ _) _) _ =>
      S_new n = false → Derives (rekindWorld S_new W) (retagCtx S_new Δ) (retagForm S_new f)
  | _ =>
      Derives (rekindWorld S_new W) (retagCtx S_new Δ) (retagForm S_new f)

private theorem retagVal_isStr (S_new : Std.U32 → Bool) (m : CVal) :
    (match retagVal S_new m with | .str _ => true | _ => false) =
    (match m with | .str _ => true | _ => false) := by
  cases m <;> rfl

/-- **Main B2-2 Transfer Theorem:** every Stage-1 `Derives W Δ f` replays in `rekindWorld S_new W`
(where newly declared formers `S_new` have `kind := .Axiom`) under tag erasure `retagVal S_new`. -/
theorem derives_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {Δ : Ctx} {f : Form} (h : Derives W Δ f) :
    RekindMotive S_new W Δ f := by
  let W' := rekindWorld S_new W
  induction h with
  | bound h1 h2 =>
    exact .bound h1 (by simp [retagEnv_cell, h2])
  | free h1 h2 h3 =>
    exact .free (l := retagLocal S_new _) h1 (by simp [retagCtx, retagLocals, h2]) h3
  | sort h1 h2 h3 =>
    subst h3; exact .sort h1 h2 (by simp [retagVal, lvl_under_retag])
  | const h1 h2 h3 h4 =>
    subst h4
    exact .const h1 h2 (hS1.classFits_retag h3) (by simp [retagVal, retagHead, retagSpine, lvl_under_retag])
  | nat h1 => exact .nat h1
  | str h1 => exact .str h1
  | lam h1 h2 h3 => exact .lam h1 (agree_retag h2) (retagEnv_restricts h3)
  | pi h1 h2 h3 => exact .pi h1 (agree_retag h2) (retagEnv_restricts h3)
  | app h1 _ _ _ ih1 ih2 ih3 => exact .app h1 ih1 ih2 ih3
  | letE h1 _ _ ih1 ih2 =>
    exact .letE h1 ih1 (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | proj h1 _ _ ih1 ih2 => exact .proj h1 ih1 ih2
  | beta _ ih =>
    exact .beta (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | @stuckApp _ f _ h1 =>
    exact .stuckApp (by cases f <;> simp [StuckHead, retagVal] at h1 ⊢)
  | neutralApp h1 =>
    dsimp only [RekindMotive, retagForm, retagVal]
    rw [retagSpine_append]
    exact .neutralApp (hS1.neutralApp_retag h1)
  | applySpineNil => exact .applySpineNil
  | applySpineCons _ _ ih1 ih2 => exact .applySpineCons ih1 ih2
  | @ctorProjNever _ c us args n i d p f r h1 h2 h3 h4 h5 =>
    have hfc := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    have hfn := hS1.noCtorParent _ _ _ _ _ h1 h2
    have h5' : NeverZeroOwner W' n := by
      obtain ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, u, hdn, hkn, hlv, hpos⟩ := h5
      exact ⟨d', np, ni, ctors, rec, refl, nst, all, res, idx, u,
        by rw [rekindWorld_decl_false hfn]; exact hdn, hkn, hlv, hpos⟩
    exact .ctorProjNever (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by simpa using h3) (by simp [h4]) h5'
  | ctorProjChecked h1 h2 h3 h4 _ _ ih1 ih2 =>
    have hfc := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    exact .ctorProjChecked (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by simpa using h3) (by simp [h4]) ih1 ih2
  | neutralProj h1 => exact .neutralProj (Stage1World.projStuck_retag h1)
  | strProj _ _ _ ih1 ih2 ih3 => exact .strProj ih1 ih2 ih3
  | strNil h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2 =>
    exact .strNil (rekindWorld_known_iff.mpr h1) (rekindWorld_known_iff.mpr h2) h3 h4
      (rekindWorld_known_iff.mpr h5) (hS1.named_retag h6) (hS1.named_retag h7) ih1 ih2
  | strCons _ h2 h3 h4 h5 h6 h7 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .strCons ih1 (rekindWorld_known_iff.mpr h2) (rekindWorld_known_iff.mpr h3)
      (rekindWorld_known_iff.mpr h4) (hS1.named_retag h5) (hS1.named_retag h6)
      (hS1.named_retag h7) ih2 ih3 ih4 ih5 ih6
  | strCtor h1 _ h3 h4 _ ih1 ih2 =>
    exact .strCtor h1 ih1 (hS1.stringWrapper_retag h3) (hS1.named_retag h4) ih2
  | stringIO h1 h2 h3 =>
    exact .stringIO (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2)
      (rekindWorld_stringTypeSchema_of h3)
  | stringFullSchema h1 h2 h3 =>
    exact .stringFullSchema (rekindWorld_known_iff.mpr h1) (hS1.named_retag h2)
      (rekindWorld_stringTypeSchema_of h3)
  | asNatLit _ ih => exact .asNatLit ih
  | asNatZero _ h2 ih => exact .asNatZero ih (rekindWorld_reservedSafe_iff.mpr h2)
  | asNatSucc _ h2 _ ih1 ih2 => exact .asNatSucc ih1 (rekindWorld_reservedSafe_iff.mpr h2) ih2
  | whnfRefl => exact .whnfRefl
  | whnfStep _ _ ih1 ih2 => exact .whnfStep ih1 ih2
  | stepLocal _ _ h3 ih1 ih2 =>
    exact .stepLocal ih1 ih2 (by simp [retagCtx, retagLocals, h3, retagLocal])
  | stepLet _ ih => exact .stepLet ih
  | stepProj _ _ _ ih1 ih2 ih3 => exact .stepProj ih1 ih2 ih3
  | stepNative h1 h2 h3 _ _ h6 ih1 ih2 =>
    have hfn := hS1.not_new_of_cls_ne_ind h1 (fun h => by cases h)
    exact .stepNative ⟨by rw [rekindWorld_cls_false hfn]; exact h1.1, h1.2⟩ h2 h3
      ih1 ih2 (hS1.nativeResult_retag h6)
  | stepSucc h1 h2 h3 h4 h5 _ ih =>
    have hfn := hS1.not_new_of_nonInd h3 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h4] at h'; cases h')
    exact .stepSucc h1 ⟨by rw [rekindWorld_cls_false hfn]; exact h2.1, h2.2⟩
      (by rw [rekindWorld_decl_false hfn]; exact h3) h4 h5 ih
  | stepDelta h1 h2 h3 h4 h5 _ _ ih1 ih2 =>
    have hfn := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    exact .stepDelta (by rw [rekindWorld_decl_false hfn]; exact h1) h2 h3 h4
      (retagEnv_isRoot h5) ih1 ih2
  | @stepIota Δ n us args d np ni nm nmin rules k induct m0 m1 m2 m3 c cus cargs rule cd
      cparent cparams fields σ₀ rhs r h1 h2 h3 h4 _ _ _ _ h9 h10 h11 h12 h13 _ h15 _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    have hfn := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    have hfc := hS1.not_new_of_nonInd h10 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h11] at h'; cases h')
    have ih5' : Derives (rekindWorld S_new W) (retagCtx S_new Δ)
        (.iotaCheck k (match retagVal S_new m3 with | .str _ => true | _ => false) n us
          ((retagSpine S_new args).take (np.val + nm.val + nmin.val + ni.val))
          (.neutral (.const c cus .Constructor) (retagSpine S_new cargs))) := by
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass] at ih5
      rw [retagSpine_take] at ih5
      rw [retagVal_isStr]
      exact ih5
    have ih7' : Derives (rekindWorld S_new W) (retagCtx S_new Δ)
        (.applySpine (retagVal S_new rhs)
          ((retagSpine S_new args).take (np.val + nm.val + nmin.val) ++
            (retagSpine S_new cargs).drop ((retagSpine S_new cargs).length - rule.nfields.val) ++
            (retagSpine S_new args).drop (np.val + nm.val + nmin.val + ni.val + 1))
          (retagVal S_new r)) := by
      simpa [RekindMotive, retagForm, retagSpine_append, retagSpine_take, retagSpine_drop, retagSpine_length] using ih7
    exact .stepIota (by rw [rekindWorld_decl_false hfn]; exact h1) h2 h3
      (by simp [h4]) ih1 ih2 ih3 ih4 h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11 h12
      (by simpa using h13) ih5' (retagEnv_isRoot h15) ih6 ih7'
  | stepQuot h1 h2 h3 _ _ h6 _ _ h9 ih1 ih2 ih3 ih4 =>
    have hfmc := hS1.not_new_of_cls_ne_ind h9 (fun h => by cases h)
    rcases h1 with rfl | rfl
    · have hfn := hS1.not_new_of_cls_ne_ind h2 (fun h => by cases h)
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass]
      exact .stepQuot (.inl rfl) ⟨by rw [rekindWorld_cls_false hfn]; exact h2.1, h2.2⟩
        (by simp [h3]) ih1
        (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, retagSpine,
          retagSpine_take] using ih2)
        (by simp [h6]) ih3
        (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih4)
        ⟨by rw [rekindWorld_cls_false hfmc]; exact h9.1, h9.2⟩
    · have hfn := hS1.not_new_of_cls_ne_ind h2 (fun h => by cases h)
      dsimp only [RekindMotive, retagForm, retagVal, retagHead, retagClass]
      exact .stepQuot (.inr rfl) ⟨by rw [rekindWorld_cls_false hfn]; exact h2.1, h2.2⟩
        (by simp [h3]) ih1
        (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, retagSpine,
          retagSpine_take] using ih2)
        (by simp [h6]) ih3
        (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih4)
        ⟨by rw [rekindWorld_cls_false hfmc]; exact h9.1, h9.2⟩
  | iotaPlain => exact .iotaPlain
  | iotaKLike _ ih => exact .iotaKLike ih
  | etaSame => exact .etaSame
  | etaExpand h1 _ ih => exact .etaExpand (fun hc => h1 ((isCtorV_retag_iff S_new _).mp hc)) ih
  | litSame => exact .litSame
  | litNat h1 => exact .litNat (hS1.natCtor_retag h1)
  | litStr _ _ ih1 ih2 => exact .litStr ih1 ih2
  | checkK => exact .checkK
  | checkPositive _ _ _ h4 h5 h6 h7 _ h9 _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_nonInd h5 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h6] at h'; cases h')
    exact .checkPositive ih1 ih2 ih3 h4
      (by rw [rekindWorld_decl_false hfc]; exact h5) h6
      ⟨by simpa using h7.1, h7.2⟩ ih4
      (by simpa using h9)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih5)
  | checkFamily _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 => exact .checkFamily ih1 ih2 ih3 ih4 ih5
  | quotPositive h1 h2 h3 _ ih =>
    exact .quotPositive h1 (by simp [h2]) (by simp [h3]) ih
  | quotFamily _ _ _ ih1 ih2 ih3 => exact .quotFamily ih1 ih2 ih3
  | @kCtor Δ induct np m ty i ls ci targs id inp ini ctors rec refl nst all res idx ctor cc c ct dir
      _ _ h3 h4 h5 h6 h7 h8 hsp hvt _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    have hmem : ctor ∈ ctors.val := List.mem_of_head? h7
    have hfi : S_new i = false := by
      cases hsi : S_new i
      · rfl
      · exfalso
        obtain ⟨id', _, _, ctors', _, _, _, _, _, _, hd', hk', hnone⟩ := hS1.isIndNoCtor i hsi
        rw [h5] at hd'; cases hd'
        rw [h6] at hk'; cases hk'
        have hcNone : W.decl ctor = none := hnone ctor hmem
        obtain ⟨cls, hfit, rfl⟩ := h8
        have hcls : cls = .Opaque := by
          rcases hfit with rfl | rfl
          · simp [World.cls, classOf, hcNone]
          · rfl
        subst hcls
        obtain ⟨args', rfl⟩ := derives_applySpine_neutral_opaque hsp
        have hisSome := derives_vtype_const_decl hvt
        rw [hcNone] at hisSome
        simp at hisSome
    exact .kCtor ih1 ih2 h3 (by simpa using h4)
      (by rw [rekindWorld_decl_false hfi]; exact h5) h6 h7
      (hS1.named_retag h8)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih3)
      ih4 ih5 ih6
  | structEta h1 h2 _ _ _ h6 h7 h8 h9 h10 h11 h12 h13 _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hmem : _ ∈ _ := List.mem_of_getElem? h9
    have hfi := hS1.not_new_of_ind_ctor_decl h6 h7 hmem (by simp [h10])
    have hfc := hS1.not_new_of_nonInd h10 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h11] at h'; cases h')
    exact .structEta
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk, hlen⟩ := h1
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, by rw [rekindWorld_decl_false hfi]; exact hd, hk, hlen⟩)
      (etaGrade_retag h2) ih1 ih2 ih3
      (by rw [rekindWorld_decl_false hfi]; exact h6) h7 h8 h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11
      (by simpa using h12) (hS1.named_retag h13)
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih4) ih5
  | etaNotProp _ ih => exact .etaNotProp ih
  | etaProofOnly _ _ ih1 ih2 => exact .etaProofOnly ih1 ih2
  | etaFieldsDone => exact .etaFieldsDone
  | etaFieldsNext h1 _ _ _ ih1 ih2 ih3 => exact .etaFieldsNext h1 ih1 ih2 ih3
  | proofOnly h1 h2 h3 h4 hct _ _ ih1 ih2 ih3 =>
    have hfi := hS1.not_new_of_ind_ctor_decl h1 h2 (List.mem_of_getElem? h3) (derives_constType_decl hct)
    exact .proofOnly (by rw [rekindWorld_decl_false hfi]; exact h1) h2 h3
      (by simpa using h4) ih1 (by simpa [RekindMotive, retagForm, retagSpine_take] using ih2) ih3
  | fieldsEnd _ h2 ih =>
    exact .fieldsEnd ih (by
      rcases h2 with rfl | rfl
      · dsimp [retagClass]; split <;> simp
      · exact .inr rfl)
  | fieldsStep _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .fieldsStep ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | instManyNil => exact .instManyNil
  | instManyCons _ h2 _ _ ih1 ih2 ih3 =>
    exact .instManyCons ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
  | majorPremise _ _ _ h4 _ ih1 ih2 ih3 ih4 =>
    exact .majorPremise ih1 ih2 ih3 ((isPi_retag_iff S_new _).mpr h4) ih4
  | sameFamily _ _ h3 _ ih1 ih2 ih3 => exact .sameFamily ih1 ih2 (by simpa using h3) ih3
  | convArgsNil => exact .convArgsNil
  | convArgsCons _ _ _ ih1 ih2 ih3 => exact .convArgsCons ih1 ih2 ih3
  | convRefl => exact .convRefl
  | convCong _ ih => exact .convCong ih
  | convStepL _ _ _ ih1 ih2 ih3 => exact .convStepL ih1 ih2 ih3
  | convStepR _ _ _ ih1 ih2 ih3 => exact .convStepR ih1 ih2 ih3
  | convWhnfL _ _ _ ih1 ih2 ih3 => exact .convWhnfL ih1 ih2 ih3
  | convWhnfR _ _ _ ih1 ih2 ih3 => exact .convWhnfR ih1 ih2 ih3
  | convLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convLam ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8
  | convPi h1 h2 _ _ _ _ h7 h8 h9 h10 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convPi ((isPi_retag_iff S_new _).mpr h1) ((isPi_retag_iff S_new _).mpr h2) ih1 ih2 ih3 ih4
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8)
      (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10) ih5 ih6 ih7 ih8
  | convPiUnused h1 h2 h3 h4 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .convPiUnused ((isPi_retag_iff S_new _).mpr h1) ((isPi_retag_iff S_new _).mpr h2)
      (piAvoids_retag h3) (piAvoids_retag h4) ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8
  | convNeutral h1 _ ih => exact .convNeutral (hS1.sameHead_retag h1) ih
  | convProj _ _ _ ih1 ih2 ih3 => exact .convProj ih1 ih2 ih3
  | convStuck _ _ _ ih1 ih2 ih3 => exact .convStuck ih1 ih2 ih3
  | convStrEq h1 h2 => exact .convStrEq h1 h2
  | convNatZero h1 h2 => exact .convNatZero (Stage1World.natZeroV_retag h1) (Stage1World.natZeroV_retag h2)
  | convNatPred h1 h2 _ _ ih1 ih2 =>
    exact .convNatPred (Stage1World.natPredV_retag h1) (Stage1World.natPredV_retag h2) ih1 ih2
  | convProof h1 h2 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .convProof (fun h => h1 ((isTypeOrLit_retag_iff S_new _).mp h))
      (fun h => h2 ((isTypeOrLit_retag_iff S_new _).mp h)) ih1 ih2 ih3 ih4 ih5
  | convEta _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    exact .convEta ih1 ih2 ((isPi_retag_iff S_new _).mpr h3) ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h8) (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10)
      (retagVal_below S_new _ _ h11) (retagVal_below S_new _ _ h12)
      ih7 ih8 (by dsimp only [RekindMotive, retagForm] at ih9; rw [retagEnv_push] at ih9; exact ih9)
      ih10 ih11 ih12 ih13 ih14
  | convEtaR _ _ h3 _ _ _ _ h8 h9 h10 h11 h12 _ _ _ _ _ _ _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 =>
    exact .convEtaR ih1 ih2 ((isPi_retag_iff S_new _).mpr h3) ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h8) (retagVal_below S_new _ _ h9) (retagVal_below S_new _ _ h10)
      (retagVal_below S_new _ _ h11) (retagVal_below S_new _ _ h12)
      ih7 ih8 (by dsimp only [RekindMotive, retagForm] at ih9; rw [retagEnv_push] at ih9; exact ih9)
      ih10 ih11 ih12 ih13 ih14
  | convNatL h1 _ ih => exact .convNatL (hS1.natCtor_retag h1) ih
  | convNatR h1 _ ih => exact .convNatR (hS1.natCtor_retag h1) ih
  | convStrL _ _ _ ih1 ih2 ih3 => exact .convStrL ih1 ih2 ih3
  | convStrR _ _ _ ih1 ih2 ih3 => exact .convStrR ih1 ih2 ih3
  | convStructEta _ ih => exact .convStructEta ih
  | convStructEtaR _ ih => exact .convStructEtaR ih
  | convUnit h1 h2 _ _ h5 h6 h7 h8 h9 h10 h11 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfi := hS1.not_new_of_ind_ctor_decl h6 h7 (List.mem_of_getElem? h9) (by simp [h10])
    have hfc := hS1.not_new_of_nonInd h10 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h11] at h'; cases h')
    exact .convUnit (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (fun h => h2 ((isTypeV_retag_iff S_new _).mp h)) ih1
      (by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih2)
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk, hlen⟩ := h5
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, by rw [rekindWorld_decl_false hfi]; exact hd, hk, hlen⟩)
      (by rw [rekindWorld_decl_false hfi]; exact h6) h7 (by simpa using h8) h9
      (by rw [rekindWorld_decl_false hfc]; exact h10) h11 ih3
      (fun hd => by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih4 hd)
      (fun hd => by simpa [RekindMotive, retagForm, retagVal, retagHead, retagClass, hfi] using ih5 hd)
  | etaConv h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_nonInd h2 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h3] at h'; cases h')
    have hfi := hS1.noCtorParent _ _ _ _ _ h2 h3
    exact .etaConv (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (by rw [rekindWorld_decl_false hfc]; exact h2) h3
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk, hlen⟩ := h4
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, by rw [rekindWorld_decl_false hfi]; exact hd, hk, hlen⟩)
      (by simpa using h5)
      ih1 ih2 ih3 ih4 (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih5)
  | etaConvFieldsNil => exact .etaConvFieldsNil
  | etaConvFieldsCons _ _ _ _ ih1 ih2 ih3 ih4 => exact .etaConvFieldsCons ih1 ih2 ih3 ih4
  | etaConvPartial h1 h2 h3 h4 h5 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    have hfc := hS1.not_new_of_nonInd h2 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h3] at h'; cases h')
    have hfi := hS1.noCtorParent _ _ _ _ _ h2 h3
    exact .etaConvPartial (fun h => h1 ((isTypeV_retag_iff S_new _).mp h))
      (by rw [rekindWorld_decl_false hfc]; exact h2) h3
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk, hlen⟩ := h4
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, by rw [rekindWorld_decl_false hfi]; exact hd, hk, hlen⟩)
      (by simpa using h5)
      ih1 ih2 ih3 ih4 ih5
  | etaConvUnderStep _ h2 _ h4 h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .etaConvUnderStep ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih3 ih4 ih5 ih6
  | etaConvUnderDone h1 h2 h3 h4 _ ih1 =>
    have hfc := hS1.not_new_of_nonInd h1 (by intro _ _ _ _ _ _ _ _ _ h'; rw [h2] at h'; cases h')
    have hfi := hS1.noCtorParent _ _ _ _ _ h1 h2
    exact .etaConvUnderDone (by rw [rekindWorld_decl_false hfc]; exact h1) h2
      (by obtain ⟨d, p, cts, rfl_, ns, al, rs, ix, hd, hk, hlen⟩ := h3
          exact ⟨d, p, cts, rfl_, ns, al, rs, ix, by rw [rekindWorld_decl_false hfi]; exact hd, hk, hlen⟩)
      (by simpa using h4) (by simpa [RekindMotive, retagForm, retagSpine_drop] using ih1)
  | spinesNil => exact .spinesNil
  | spinesApp _ _ _ ih1 ih2 ih3 =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesApp ih1 ih2 ih3
  | spinesProof _ h2 _ ih1 ih2 =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesProof ih1 (by simpa using h2) (by simpa [RekindMotive, retagForm, retagSpine_length] using ih2)
  | spinesAbsent _ h2 h3 ih =>
    dsimp only [RekindMotive, retagForm]
    rw [retagSpine_append, retagSpine_append]
    exact .spinesAbsent ih (by simpa using h2) (by simpa [retagSpine_length] using hS1.absentArg_retag h3)
  | @sigArg Δ n k d T h1 _ _ ih1 ih2 =>
    exact .sigArg (d := rekindDecl S_new n d) (by simp [rekindWorld, h1])
      (by simpa [RekindMotive, retagForm] using ih1) ih2
  | teleHere _ h2 _ _ h5 ih1 ih2 ih3 =>
    exact .teleHere ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3 h5
  | teleNext h1 _ h3 _ h5 h6 _ _ ih1 ih2 ih3 ih4 =>
    exact .teleNext h1 ih1 ((isPi_retag_iff S_new _).mpr h3) ih2
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih3 ih4
  | congRefl => exact .congRefl
  | congClosure h1 => exact .congClosure (sameClosure_retag h1)
  | congConv _ _ ih1 ih2 => exact .congConv ih1 ih2
  | congOfBody _ ih => exact .congOfBody ih
  | congNeutral h1 _ ih => exact .congNeutral (hS1.sameHead_retag h1) ih
  | congPi _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .congPi ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8
  | congArgsNil => exact .congArgsNil
  | congArgsCons _ _ _ ih1 ih2 ih3 => exact .congArgsCons ih1 ih2 ih3
  | congBodyRefl => exact .congBodyRefl
  | congBodyClosure h1 => exact .congBodyClosure (sameClosure_retag h1)
  | congBodyNeutral h1 _ ih => exact .congBodyNeutral (hS1.sameHead_retag h1) ih
  | congBodyProj _ _ _ ih1 ih2 ih3 => exact .congBodyProj ih1 ih2 ih3
  | congBodyLam _ _ _ _ h5 h6 h7 h8 _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .congBodyLam ih1 ih2 ih3 ih4 (retagEnv_below S_new _ _ h5) (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (retagVal_below S_new _ _ h8) ih5 ih6 ih7 ih8
  | congBodyPi _ ih => exact .congBodyPi ih
  | domLam _ ih => exact .domLam ih
  | domPi _ ih => exact .domPi ih
  | domLamType => exact .domLamType
  | @constType Δ n us d σ₀ T h1 h2 h3 _ ih =>
    exact .constType (d := rekindDecl S_new n d) (by simp [rekindWorld, h1]) (by simpa using h2)
      (retagEnv_isRoot (S_new := S_new) (by simpa using h3))
      (by simpa [RekindMotive, retagForm] using ih)
  | headRigid => exact .headRigid
  | headLoc => exact .headLoc
  | @headConst Δ g n us c d T h1 h2 h3 _ ih =>
    exact .headConst (d := rekindDecl S_new n d) (by simp [rekindWorld, h1]) (by simpa using h2)
      (fun hg => ⟨fun hu => (rekindDecl_safe S_new n d).mpr ((h3 hg).1 hu), (h3 hg).2⟩) ih
  | headProj _ _ ih1 ih2 => exact .headProj ih1 ih2
  | headStuck _ ih => exact .headStuck ih
  | headLet => exact .headLet
  | inferBound h1 h2 _ ih => exact .inferBound h1 (by simp [retagEnv_cell, h2]) ih
  | @inferFree Δ g σ e i lid l h1 h2 h3 =>
    exact .inferFree (lid := lid) (l := retagLocal S_new l) h1 (by simp [retagCtx, retagLocals, h2]) h3
  | inferSort h1 h2 h3 =>
    dsimp only [RekindMotive, retagForm, retagVal]
    rw [← lvl_under_retag S_new]
    exact .inferSort h1 h2 (fun hg => ⟨by simpa [lvl_under_retag] using (h3 hg).1,
      fun hns => rekindWorld_levelUsesOnly_iff.mpr ((h3 hg).2 (by simpa using hns))⟩)
  | @inferConst Δ g σ e n us ls d T h1 h2 h3 h4 h5 _ ih =>
    exact .inferConst (d := rekindDecl S_new n d) h1 h2 (by simp [rekindWorld, h3]) (by simpa using h4)
      (fun hg => ⟨fun hu => (rekindDecl_safe S_new n d).mpr ((h5 hg).1 hu),
        by simpa [lvl_under_retag] using (h5 hg).2.1,
        fun hns j hj => rekindWorld_levelUsesOnly_iff.mpr ((h5 hg).2.2 (by simpa using hns) j hj)⟩)
      (by simpa [RekindMotive, retagForm, lvl_under_retag] using ih)
  | inferNat h1 h2 h3 =>
    exact .inferNat h1 (rekindWorld_reservedSafe_iff.mpr h2) (hS1.named_retag h3)
  | inferStr h1 _ ih => exact .inferStr h1 ih
  | appIOUses h1 _ _ h4 _ _ ih1 ih2 ih3 ih4 =>
    exact .appIOUses h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4
  | appIOAvoids h1 _ _ h4 h5 _ ih1 ih2 ih3 =>
    exact .appIOAvoids h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) (piAvoids_retag h5) ih3
  | appFullUses h1 _ _ h4 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    exact .appFullUses h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4 ih5 ih6 ih7 ih8
  | appFullAvoids h1 _ _ h4 _ _ _ _ h9 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .appFullAvoids h1 ih1 ih2 ((isPi_retag_iff S_new _).mpr h4) ih3 ih4 ih5 ih6
      (piAvoids_retag h9) ih7
  | appFullLamClosed h1 h2 _ _ _ h6 h7 _ _ _ _ h12 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .appFullLamClosed h1 h2 ih1 ih2 ih3 (retagEnv_below S_new _ _ h6)
      (retagVal_below S_new _ _ h7) (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4)
      ih5 ih6 ih7 (retagVal_below S_new _ _ h12)
  | inferAgree h1 h2 _ ih => exact .inferAgree (agree_retag h1) (retagEnv_restricts h2) ih
  | lamIO h1 _ h3 h4 ih => exact .lamIO h1 ih (agree_retag h3) (retagEnv_restricts h4)
  | lamFull h1 _ _ _ h5 h6 _ h8 h9 ih1 ih2 ih3 ih4 =>
    exact .lamFull h1 ih1 ih2 ih3 (retagEnv_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) (agree_retag h8) (retagEnv_restricts h9)
  | inferPi h1 _ _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .inferPi h1 ih1 ih2 ih3 (retagEnv_below S_new _ _ h5) (retagVal_below S_new _ _ h6)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) ih5
  | letIO h1 _ _ ih1 ih2 =>
    exact .letIO h1 ih1 (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | letFull h1 _ _ _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    simp only [RekindMotive, retagForm] at ih8
    split at ih8
    · exact .letFull (wrapped := true) h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7 (by
        simpa [retagEnv_push, retagVal, retagHead, retagSpine] using ih8)
    · exact .letFull (wrapped := false) h1 ih1 ih2 ih3 ih4 ih5 ih6 ih7 (by
        simpa [retagEnv_push] using ih8)
  | inferProj h1 _ _ _ ih1 ih2 ih3 => exact .inferProj h1 ih1 ih2 ih3
  | ioOfFull _ ih => exact .ioOfFull ih
  | vSortIO => exact .vSortIO
  | vSortFull h1 => exact .vSortFull h1
  | vNat h1 h2 => exact .vNat (rekindWorld_reservedSafe_iff.mpr h1) (hS1.named_retag h2)
  | vStr _ ih => exact .vStr ih
  | vLamIO _ ih => exact .vLamIO ih
  | vLamFull _ _ _ h4 h5 _ ih1 ih2 ih3 ih4 =>
    exact .vLamFull ih1 ih2 ih3 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4)
  | vPiIO h1 _ ih => exact .vPiIO ((isPi_retag_iff S_new _).mpr h1) ih
  | vPiFull _ _ _ h4 h5 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .vPiFull ih1 ih2 ih3 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih4) ih5
  | vLamTypeFull _ _ h3 h4 _ _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .vLamTypeFull ih1 ih2 (retagVal_below S_new _ _ h3) (retagEnv_below S_new _ _ h4) ih3 ih4 ih5
  | vNeutral _ _ ih1 ih2 => exact .vNeutral ih1 ih2
  | vtypeVariant h1 _ ih => exact .vtypeVariant (hS1.tagRel_retag h1) ih
  | vtypeIOOfFull _ ih => exact .vtypeIOOfFull ih
  | spineNil => exact .spineNil
  | spineAppIO _ h2 _ _ ih1 ih2 ih3 =>
    exact .spineAppIO ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 (by simpa [RekindMotive, retagForm] using ih3)
  | spineAppFull _ h2 _ _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .spineAppFull ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3 ih4 ih5 ih6
      (by simpa [RekindMotive, retagForm] using ih7)
  | instPi _ ih => exact .instPi (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | instLamType _ ih => exact .instLamType (by simpa [RekindMotive, retagForm, retagEnv_push] using ih)
  | levelSort _ ih => exact .levelSort ih
  | levelPi _ h2 _ _ h5 h6 _ _ ih1 ih2 ih3 ih4 ih5 =>
    exact .levelPi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2 ih3
      (retagVal_below S_new _ _ h5) (retagVal_below S_new _ _ h6) ih4 ih5
  | levelNeutral _ _ _ ih1 ih2 ih3 => exact .levelNeutral ih1 ih2 ih3
  | propSort _ ih => exact .propSort ih
  | propPi _ h2 _ h4 h5 _ _ ih1 ih2 ih3 ih4 =>
    exact .propPi ih1 ((isPi_retag_iff S_new _).mpr h2) ih2
      (retagVal_below S_new _ _ h4) (retagVal_below S_new _ _ h5) ih3 ih4
  | propYes _ _ _ h4 ih1 ih2 ih3 => exact .propYes ih1 ih2 ih3 h4
  | propNo _ _ _ h4 ih1 ih2 ih3 => exact .propNo ih1 ih2 ih3 h4
  | propGuardSkip => exact .propGuardSkip
  | propGuardCheck _ ih => exact .propGuardCheck ih
  | projPropIO => exact .projPropIO
  | projPropDeclared h1 =>
    intro hfn
    obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk, hlv, hiff⟩ := h1
    exact .projPropDeclared ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u,
      by rw [rekindWorld_decl_false hfn]; exact hd, hk, hlv, hiff⟩
  | projPropCheck h1 _ ih =>
    intro hfn
    obtain ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u, hd, hk, hlv, hiff⟩ := h1
    exact .projPropCheck ⟨d, np, ni, ctors, rec, refl, nst, all, res, idx, u,
      by rw [rekindWorld_decl_false hfn]; exact hd, hk, hlv, hiff⟩ ih
  | @projType Δ g s st n i τ ls cs sargs d params indices ctors rec refl nst all res idx
      ctor prop T0 T1 T2 P _ h2 hs h3 h4 h5 _ hct _ _ _ h11 _ _
      ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 =>
    have hmem : ctor ∈ ctors.val := by rw [h4]; exact List.mem_cons_self ..
    have hfn := hS1.not_new_of_ind_ctor_decl h2 h3 hmem (derives_constType_decl hct)
    have ih2' : Derives W' (retagCtx S_new Δ)
        (.projProp g (.neutral (.const n ls (retagClass S_new n cs)) (retagSpine S_new sargs)) prop) := by
      cases g with
      | full => exact ih2 hfn
      | io => exact ih2
    exact .projType ih1 (by rw [rekindWorld_decl_false hfn]; exact h2) hs h3 h4
      ⟨h5.1, by simpa using h5.2⟩ ih2' ih3
      (by simpa [RekindMotive, retagForm, retagSpine_take] using ih4)
      ih5 ih6 ((isPi_retag_iff S_new _).mpr h11) ih7 ih8
  | projFieldsDone => exact .projFieldsDone
  | projFieldsUses h1 _ h3 _ _ _ _ _ ih1 ih2 ih3 ih4 ih5 ih6 =>
    exact .projFieldsUses h1 ih1 ((isPi_retag_iff S_new _).mpr h3) ih2 ih3 ih4 ih5 ih6
  | projFieldsAvoids h1 _ h3 h4 _ _ ih1 ih2 ih3 =>
    exact .projFieldsAvoids h1 ih1 ((isPi_retag_iff S_new _).mpr h3) (piAvoids_retag h4) ih2 ih3
  | checkValueBase _ _ _ _ ih1 ih2 ih3 ih4 => exact .checkValueBase ih1 ih2 ih3 ih4
  | checkValueLamSame h1 h2 _ h4 h5 _ ih1 ih2 =>
    exact .checkValueLamSame h1 h2 ih1 (retagEnv_below S_new _ _ h4) (retagVal_below S_new _ _ h5)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih2)
  | checkValueLamDiff h1 h2 h3 _ _ _ _ _ _ h10 h11 _ ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    exact .checkValueLamDiff h1 h2 h3 ih1 ih2 ih3 ih4 ih5 ih6
      (retagEnv_below S_new _ _ h10) (retagVal_below S_new _ _ h11)
      (by simpa [RekindMotive, retagForm, retagEnv_push] using ih7)

/-! #### `Replays`, `ConvReplays`, and `WhnfCert` wrappers for B2-2 -/

private theorem oframe_retag_pre {S_new : Std.U32 → Bool} {T : LocalTable} {Δ Δ' : Ctx}
    (hf : OFrame (retagLocalTable S_new T) (retagCtx S_new Δ) (.dependent (retagCtx S_new Δ).context) Δ') :
    OFrame T Δ (.dependent Δ.context) { Δ' with locals := T Δ'.context } ∧
    retagCtx S_new { Δ' with locals := T Δ'.context } = Δ' := by
  refine ⟨⟨fun _ => rfl, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2⟩, ?_⟩
  cases Δ' with | mk dep ps sc u pa locs ctx =>
  simp only [retagCtx]
  congr 1
  funext i
  exact (hf.1 i).symm

theorem replays_infer_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {g : Grade} {σ : CEnv} {e : Std.U32} {τ : CVal}
    (h : Replays W T Δ (.infer g σ e τ)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.infer g (retagEnv S_new σ) e (retagVal S_new τ)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.infer g (retagEnv S_new σ) e (retagVal S_new τ)) := derives_rekind_stage1 hS1 (h _ hf0)
  rw [heq] at hd
  exact hd

theorem replays_whnf_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {v r : CVal}
    (h : Replays W T Δ (.whnf v r)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.whnf (retagVal S_new v) (retagVal S_new r)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.whnf (retagVal S_new v) (retagVal S_new r)) := derives_rekind_stage1 hS1 (h _ hf0)
  rw [heq] at hd
  exact hd

theorem replays_eval_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {σ : CEnv} {e : Std.U32} {v : CVal}
    (h : Replays W T Δ (.eval σ e v)) :
    Replays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (.eval (retagEnv S_new σ) e (retagVal S_new v)) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  have hd : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
      (.eval (retagEnv S_new σ) e (retagVal S_new v)) := derives_rekind_stage1 hS1 (h _ hf0)
  rw [heq] at hd
  exact hd

theorem convReplays_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {a b : CVal}
    (h : ConvReplays W T Δ a b) :
    ConvReplays (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ)
      (retagVal S_new a) (retagVal S_new b) := fun Δ' hf => by
  obtain ⟨hf0, heq⟩ := oframe_retag_pre hf
  rcases h _ hf0 with hd | hd
  · left
    have hd' : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
        (.conv (retagVal S_new a) (retagVal S_new b)) := derives_rekind_stage1 hS1 hd
    rw [heq] at hd'; exact hd'
  · right
    have hd' : Derives (rekindWorld S_new W) (retagCtx S_new { Δ' with locals := T Δ'.context })
        (.conv (retagVal S_new b) (retagVal S_new a)) := derives_rekind_stage1 hS1 hd
    rw [heq] at hd'; exact hd'

theorem whnfCert_rekind_stage1 {W : World} {S_new : Std.U32 → Bool}
    (hS1 : Stage1World W S_new) {T : LocalTable} {Δ : Ctx} {e w : Std.U32}
    (h : WhnfCert W T Δ e w) :
    WhnfCert (rekindWorld S_new W) (retagLocalTable S_new T) (retagCtx S_new Δ) e w := by
  obtain ⟨τe, ue, τw, uw, a, b, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨retagVal S_new τe, ue, retagVal S_new τw, uw, retagVal S_new a, retagVal S_new b,
    replays_infer_rekind_stage1 hS1 h1,
    replays_whnf_rekind_stage1 hS1 h2,
    replays_infer_rekind_stage1 hS1 h3,
    replays_whnf_rekind_stage1 hS1 h4,
    replays_eval_rekind_stage1 hS1 h5,
    replays_eval_rekind_stage1 hS1 h6,
    convReplays_rekind_stage1 hS1 h7⟩

/-! ### 4. Sub-Derivation Extractors (`inferPi`, `appFull`, `letFull`) -/

/-- Inversion of `.infer .full σ e τ` on a `Pi` node (`W.node e = some (.Pi dom body)`),
handling arbitrary `inferAgree` wrappers. Used to pull `hrecTele` domain derivations from
`minor_premise`'s `ck.checked_local(it, None)`. -/
theorem derives_inferFull_pi_inv {W : World} {Δ : Ctx} {σ : CEnv} {e dom body : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Pi dom body)) :
    ∃ σ' dt u₁ d k bt u₂,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' dom dt) ∧ Derives W Δ (.whnf dt (.sort u₁)) ∧
      Derives W Δ (.eval σ' dom d) ∧ σ'.Below k ∧ d.Below k ∧
      Derives W Δ (.infer .full (σ'.push (.rigidVar k d)) body bt) ∧
      Derives W Δ (.whnf bt (.sort u₂)) ∧ τ = .sort (u₁.imax u₂) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', dt, u₁, d, k, bt, u₂, ha', hr', h1, h2, h3, h4, h5, h6, h7, hτ⟩ := ih rfl
    refine ⟨σ', dt, u₁, d, k, bt, u₂,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7, hτ⟩
  | inferPi h1 h2 h3 h4 h5 h6 h7 h8 =>
    cases hf
    rw [hnd] at h1; cases h1
    exact ⟨_, _, _, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, h7, h8, rfl⟩
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | letFull h1 _ _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Inversion of `.infer .full σ e τ` on an `App` node (`W.node e = some (.App f a)`) whose
function head is not a raw `.Lam` (covering constructor/motive application spines in `check_ctor`
and `minor_premise` for `htgt` and `SetRegular` indices). -/
theorem derives_inferFull_app_inv {W : World} {Δ : Ctx} {σ : CEnv} {e f a : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.App f a))
    (hnoLam : ∀ d b, W.node f ≠ some (.Lam d b)) :
    ∃ σ' T P D ta,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' f T) ∧ Derives W Δ (.whnf T P) ∧ IsPi P ∧
      Derives W Δ (.dom P D) ∧ Derives W Δ (.infer .full σ' a ta) ∧
      (Derives W Δ (.conv D ta) ∨ Derives W Δ (.conv ta D)) ∧
      ((∃ A, Derives W Δ (.eval σ' a A) ∧ Derives W Δ (.inst P A τ)) ∨
        (PiAvoids W P ∧ Derives W Δ (.inst P .unused τ))) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', T, P, D, ta, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', T, P, D, ta,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | @appFullUses _ _ _ _ _ _ _ _ _ dir _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, ?_, .inl ⟨_, h9, h10⟩⟩
    cases dir
    · exact .inr (h8 rfl)
    · exact .inl (h7 rfl)
  | @appFullAvoids _ _ _ _ _ _ _ _ _ dir _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, h6, ?_, .inr ⟨h9, h10⟩⟩
    cases dir
    · exact .inr (h8 rfl)
    · exact .inl (h7 rfl)
  | appFullLamClosed h1 h2 _ _ _ _ _ _ _ _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
    exact (hnoLam _ _ h2).elim
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | lamFull h1 _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _
  | letFull h1 _ _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Inversion of `.infer .full σ e τ` on a `Let` node (`W.node e = some (.Let t v b)`). -/
theorem derives_inferFull_let_inv {W : World} {Δ : Ctx} {σ : CEnv} {e t v b : Std.U32} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Let t v b)) :
    ∃ σ' tt u vt tv, ∃ wrapped : Bool, ∃ x,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      Derives W Δ (.infer .full σ' t tt) ∧ Derives W Δ (.whnf tt (.sort u)) ∧
      Derives W Δ (.infer .full σ' v vt) ∧ Derives W Δ (.eval σ' t tv) ∧
      (Derives W Δ (.conv tv vt) ∨ Derives W Δ (.conv vt tv)) ∧
      Derives W Δ (.eval σ' v x) ∧
      Derives W Δ (.infer .full (σ'.push (if wrapped then .neutral (.letVal x tv) List.nil else x)) b τ) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', tt, u, vt, tv, wrapped, x, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', tt, u, vt, tv, wrapped, x,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | @letFull _ _ _ _ _ _ _ _ _ _ dir wrapped _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    cases hf; rw [hnd] at h1; cases h1
    refine ⟨_, _, _, _, _, wrapped, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, h5, ?_, h8, h9⟩
    cases dir
    · exact .inr (h7 rfl)
    · exact .inl (h6 rfl)
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _ | inferConst h1 _ _ _ _ _
  | inferNat h1 _ _ | inferStr h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _ | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf

/-- Pushing an arbitrary (possibly dirty) value `x` at index `0` preserves `CleanEnvFor` on any
term `t` that avoids `0` (`Avoids W₀ t 0`) when the outer environment satisfies `CleanEnvForBody`. -/
theorem cleanEnvFor_push_avoid {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ : CEnv} {x : CVal}
    (hσ : CleanEnvForBody W₀ S_new F_ok t σ) (hav0 : Avoids W₀ t 0) :
    CleanEnvFor W₀ S_new F_ok t (σ.push x) :=
  cleanEnvFor_iff.mpr fun i v hc hna => by
    cases i with
    | zero => exact (hna hav0).elim
    | succ i =>
      cases σ
      simp only [CEnv.push, CEnv.cell, CEnv.cells, List.getElem?_cons_succ] at hc
      exact (cleanEnvForBody_iff.mp hσ) i v (by simpa [CEnv.cell, CEnv.cells] using hc) hna

/-- `Restricts` preserves `CleanEnvFor` and `CleanEnvForBody`. -/
theorem cleanEnvFor_restricts {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ' σ : CEnv} (hr : σ'.Restricts σ) (hσ : CleanEnvFor W₀ S_new F_ok t σ) :
    CleanEnvFor W₀ S_new F_ok t σ' :=
  cleanEnvFor_iff.mpr fun i v hc hna => (cleanEnvFor_iff.mp hσ) i v (hr.2 i v hc) hna

theorem cleanEnvForBody_restricts {W₀ : World} {S_new : Std.U32 → Bool} {F_ok : Nat → Prop}
    {t : Std.U32} {σ' σ : CEnv} (hr : σ'.Restricts σ) (hσ : CleanEnvForBody W₀ S_new F_ok t σ) :
    CleanEnvForBody W₀ S_new F_ok t σ' :=
  cleanEnvForBody_iff.mpr fun i v hc hna => (cleanEnvForBody_iff.mp hσ) i v (hr.2 i v hc) hna

/-- Inversion of `.constType n us T`: exposes the declaration `d` and root evaluation of `d.ty`. -/
theorem derives_constType_inv {W : World} {Δ : Ctx} {n : Std.U32} {us : List Lvl} {T : CVal}
    (h : Derives W Δ (.constType n us T)) :
    ∃ d σ₀, W.decl n = some d ∧ d.params.length = us.length ∧ σ₀.IsRoot d.params us ∧
      Derives W Δ (.eval σ₀ d.ty T) := by
  cases h with
  | constType h1 h2 h3 h4 => exact ⟨_, _, h1, h2, h3, h4⟩

/-- Inversion of `.infer .full σ e τ` on a `Const` node (`W.node e = some (.Const n us)`),
handling arbitrary `inferAgree` wrappers. Together with `derives_constType_inv`, this allows peeling
`I_s params tgt_0 ... tgt_{k-1}`'s head `I_s ∈ S_new` down to its Stage-0 `CleanTerm` type `d.ty`. -/
theorem derives_inferFull_const_inv {W : World} {Δ : Ctx} {σ : CEnv} {e n : Std.U32}
    {us : expr_ast.universe_args.UniverseArgs} {τ : CVal}
    (h : Derives W Δ (.infer .full σ e τ)) (hnd : W.node e = some (.Const n us)) :
    ∃ σ' ls d,
      Agree W e σ' σ ∧ σ'.Restricts σ ∧
      W.args us = some ls ∧ W.decl n = some d ∧ d.params.length = ls.length ∧
      (Δ.unsafe_ = false → d.Safe) ∧
      (∀ u ∈ ls.map (·.under σ'), Δ.Allows u) ∧
      (σ'.noSubst = true → ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j Δ.params) ∧
      Derives W Δ (.constType n (ls.map (·.under σ')) τ) := by
  generalize hf : Form.infer .full σ e τ = fm at h
  induction h generalizing σ with
  | inferAgree ha hr _ ih =>
    cases hf
    obtain ⟨σ', ls, d, ha', hr', h1, h2, h3, h4, h5, h6, h7⟩ := ih rfl
    exact ⟨σ', ls, d,
      ⟨ha'.1.trans ha.1, fun i hna => (ha'.2 i hna).trans (ha.2 i hna)⟩,
      hr'.trans hr, h1, h2, h3, h4, h5, h6, h7⟩
  | inferConst h1 h2 h3 h4 h5 h6 =>
    cases hf; rw [hnd] at h1; cases h1
    exact ⟨_, _, _, ⟨rfl, fun _ _ => rfl⟩, .refl _, h2, h3, h4, (h5 rfl).1, (h5 rfl).2.1, (h5 rfl).2.2, h6⟩
  | inferBound h1 _ _ | inferFree h1 _ _ | inferSort h1 _ _
  | inferNat h1 _ _ | inferStr h1 _ | appFullUses h1 _ _ _ _ _ _ _ _ _
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ | appFullLamClosed h1 _ _ _ _ _ _ _ _ _ _ _
  | lamFull h1 _ _ _ _ _ _ _ _ | inferPi h1 _ _ _ _ _ _ _ | letFull h1 _ _ _ _ _ _ _ _
  | inferProj h1 _ _ _ =>
    cases hf; rw [hnd] at h1; cases h1
  | _ => cases hf


/-! ### 5. Direct `Nat` and `Bool` Self-Declaration Witnesses (`builtins::validate` Fast Path) -/

/-- Direct `InductiveBlockWF` witness for `Nat` self-declaration (discharged from `builtins::validate`
without invoking Stage-1 `derives_sound`, avoiding Stage-1 `WorldAgreesC.reservedBuiltins` circularity). -/
theorem nat_inductiveBlockWF {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    InductiveBlockWF E₀ (Metalean.Nat.block (ζ := ζ₀)) :=
  Metalean.Nat.wf E₀

/-- Direct `SetSmall` witness for `Nat` self-declaration. -/
theorem nat_setSmall {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    (Metalean.Nat.block (ζ := ζ₀)).SetSmall E₀ :=
  ⟨rfl,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Nat.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Nat.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, ⟨0, _⟩ => exact ⟨.nil, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

/-- Direct `InductiveBlockWF` witness for `Bool` self-declaration (discharged from `builtins::validate`). -/
theorem bool_inductiveBlockWF {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    InductiveBlockWF E₀ (Metalean.Bool.block (ζ := ζ₀)) :=
  Metalean.Bool.wf E₀

/-- Direct `SetSmall` witness for `Bool` self-declaration. -/
theorem bool_setSmall {ζ₀ : Sigs} (E₀ : Env ζ₀) :
    (Metalean.Bool.block (ζ := ζ₀)).SetSmall E₀ :=
  ⟨rfl,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Bool.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f,
    fun s c f => by
      rcases s with ⟨sv, sh⟩
      have hsv : sv = 0 := by dsimp [Metalean.Bool.sig] at sh; omega
      subst hsv
      rcases c with ⟨cv, ch⟩
      match cv, ch, f with
      | 0, _, f => exact Fin.elim0 f
      | 1, _, f => exact Fin.elim0 f⟩


end Layered.Check
