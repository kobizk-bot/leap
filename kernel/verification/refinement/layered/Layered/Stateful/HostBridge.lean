import Model.Step
import Layered.Stateful.Native.Sound
import Layered.Check.DeclDerivesCert
import Layered.Check.TermLevelsIn
import Layered.Check.FootprintClosure
import Layered.Check.WorkerJobSound
import SessionTheory.ListLemmas

/-!
# Shared Physical-to-Model Host Bridge (`Layered/Stateful/HostBridge.lean`)

Decomposes the shared semantic bridge connecting physical evaluator derivations (`Layered.Nbe.Derives`)
on a packed `Kernel` world `W` to host-parametric model evidence (`Model.ConstCheckEv`,
`Model.BlockCheckEv`, `Model.Answers`), simultaneously resolving:

1. **Finding 1 (`ConeRefsClosed`):** under `ConeRefsClosed C` (`∀ r ∈ C, ∀ n ∈ r.refs, ∃ r' ∈ C, r'.name = n`),
   every declaration inside the cone `C` is closed under `CRowEdge` inside `C`, so masking everything
   outside `C` (`restrictWorld W (keepOfCone C decodeName)`) yields a `WorldSubClosed` world.
2. **Finding 2 (Option 2A, masked-world transfer):** flagged builtins (such as `unsafe axiom And`,
   `outParam`, `String`, etc.) and unrelated/post-`idx` declarations lie outside `C` and are masked
   out via `Strengthen.derives_strengthen_stage1`, keeping `Model.cone`, `CRowEdge`, and `WorldAgreesC`
   unchanged. Safe checks only mention safe declared names (`derives_safeCheck`), and
   `Nat`/`Bool` builtins resolved from `before` stay in `C` via `spelledNames` (`fixedSpellings`).
3. **Finding 3 (native verifier discharge):** `WorldAgreesC.nativeSound` is discharged via
   `Layered.Stateful.Native.worldAgrees_nativeSound_of_verified` from `VerifiedClosed` witnesses
   produced by `Layered.Stateful.Native.native_verify_verifiedClosed`.

All six sections are decomposed into small mechanical lemmas for the prover, with `predBindingTable`,
`predLogicalWorld`, `fixedSpellings_iff_spelledNames`, `predBindingTable_denoteCoord_eq`,
`predBindingTable_litC_eq`, `predBindingTable_litN_eq`, `resolvesSafeFoot_of_keep`,
`worldAgreesC_of_hosts`, and `query_worldAgreesC_of_pred` proved outright (0 sorry).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Leap.EndStatement
  (Occurrence RoleCoord IndBlockDecor BindingTable LocalContext denoteCoord litC litN litL litS
   StageOwnerOK splitFields ExprDenotes UnivDenotes fixedSpellings arenaCell)
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Stateful.Native
open Metalean.Checker.Value (punitEnv)

namespace Layered.Stateful.HostBridge

/-! ### 1. Cone-closed masking & Stage-1 `Derives` transfer (Finding 2 Option 2A + R2/R3) -/

/-- Every row in `C` references only names present in `C` (no safe row in `C` references a
flagged or missing declaration). -/
abbrev ConeRefsClosed (C : List Model.Row) : Prop :=
  Model.RowRefsClosed C

/-- Physical world restricted to declarations in `keep` (`Layered.Check.maskWorld W (!keep ·)`). -/
def restrictWorld (W : Layered.Nbe.World) (keep : U32 → Bool) : Layered.Nbe.World :=
  { W with decl := fun n => if keep n then W.decl n else none }

/-- `Nat`-indexed node table read from `W.node`. -/
def nodesOfWorld (W : Layered.Nbe.World) (i : Nat) : Option expr_ast.Node :=
  if i < 2 ^ 32 then W.node ⟨BitVec.ofNat 32 i⟩ else none

/-- `Nat`-indexed source-level table read from `W.srcLevel`. -/
def srcLevelsOfWorld (W : Layered.Nbe.World) (i : Nat) : Option level_ast.Univ :=
  if i < 2 ^ 32 then W.srcLevel ⟨BitVec.ofNat 32 i⟩ else none

theorem nodesOfWorld_u32 (W : Layered.Nbe.World) (e : U32) :
    nodesOfWorld W e.val = W.node e := by
  have hlt : e.val < 2 ^ 32 := e.bv.isLt
  simp only [nodesOfWorld, hlt, ↓reduceIte]
  congr 1
  cases e with | mk bv =>
  simp [UScalar.val]

theorem srcLevelsOfWorld_u32 (W : Layered.Nbe.World) (l : U32) :
    srcLevelsOfWorld W l.val = W.srcLevel l := by
  have hlt : l.val < 2 ^ 32 := l.bv.isLt
  simp only [srcLevelsOfWorld, hlt, ↓reduceIte]
  congr 1
  cases l with | mk bv =>
  simp [UScalar.val]

/-- `Nat`/`Bool` builtin slots resolved in `W.known` are kept (`Strengthen.KnownClean`). -/
def KnownKept (W : Layered.Nbe.World) (keep : U32 → Bool) : Prop :=
  (∀ n, W.known.nat = some n → keep n = true) ∧
  (∀ n, W.known.nat_zero = some n → keep n = true) ∧
  (∀ n, W.known.nat_succ = some n → keep n = true) ∧
  (∀ n, W.known.bool_true = some n → keep n = true) ∧
  (∀ n, W.known.bool_false = some n → keep n = true)

/-- String-expansion builtin slots resolved in `W.known` are kept (`Strengthen.StringKnownClean`). -/
def StringKnownKept (W : Layered.Nbe.World) (keep : U32 → Bool) : Prop :=
  (∀ n, W.known.string = some n → keep n = true) ∧
  (∀ n, W.known.string_of_list = some n → keep n = true) ∧
  (∀ n, W.known.char_ = some n → keep n = true) ∧
  (∀ n, W.known.char_of_nat = some n → keep n = true) ∧
  (∀ n, W.known.list = some n → keep n = true) ∧
  (∀ n, W.known.list_nil = some n → keep n = true) ∧
  (∀ n, W.known.list_cons = some n → keep n = true)

/-- Kept declarations in `W` form a closed, free-variable-free subworld (`WorldSubClosed` for
`restrictWorld W keep` with `S_new := (!keep ·)`). -/
structure KeepClosed (W : Layered.Nbe.World) (keep : U32 → Bool) : Prop where
  rowClosed : ∀ n d m, keep n = true → W.decl n = some d → CRowEdge W n m → keep m = true
  declSafe : ∀ n d, keep n = true → W.decl n = some d → d.Safe
  declNoFree : ∀ n d, keep n = true → W.decl n = some d →
    NoFree W.node d.ty ∧
    (∀ val hints, d.kind = .Definition val hints → NoFree W.node val) ∧
    (∀ np ni nm nmin rules k ind r, d.kind = .Recursor np ni nm nmin rules k ind →
      r ∈ rules.val → NoFree W.node r.rhs)
  declStrClean : ∀ n d, keep n = true → W.decl n = some d →
    (Layered.Check.CTermHasStr W.node d.ty → StringKnownKept W keep) ∧
    (∀ val hints, d.kind = .Definition val hints → Layered.Check.CTermHasStr W.node val → StringKnownKept W keep) ∧
    (∀ np ni nm nmin rules k ind r, d.kind = .Recursor np ni nm nmin rules k ind →
      r ∈ rules.val → Layered.Check.CTermHasStr W.node r.rhs → StringKnownKept W keep)

/-- The ten string-literal support slots resolved in `W.known` (`String`, `String.ofList`, `Char`,
`Char.ofNat`, `List`, `List.nil`, `List.cons`, `Nat`, `Nat.zero`, `Nat.succ`) are safe declarations
(`StringTypeSchema`, `nbe/string_schema.rs:140-146`). -/
def StringSupportSafe (W : Layered.Nbe.World) : Prop :=
  ∀ n, (W.known.string = some n ∨ W.known.string_of_list = some n ∨
        W.known.char_ = some n ∨ W.known.char_of_nat = some n ∨
        W.known.list = some n ∨ W.known.list_nil = some n ∨ W.known.list_cons = some n ∨
        W.known.nat = some n ∨ W.known.nat_zero = some n ∨ W.known.nat_succ = some n) →
    ∃ d, W.decl n = some d ∧ d.Safe

/-- The ten string-literal support slots all resolve in `W.known` to safe declarations, as the string
schema a checked string literal's type passes requires (`StringTypeSchema`). -/
def StringSupportResolved (W : Layered.Nbe.World) : Prop :=
  ∀ o ∈ [W.known.string, W.known.string_of_list, W.known.char_, W.known.char_of_nat, W.known.list,
      W.known.list_nil, W.known.list_cons, W.known.nat, W.known.nat_zero, W.known.nat_succ],
    ∃ n d, o = some n ∧ W.decl n = some d ∧ d.Safe

/-- `Nat` resolves in `W.known` to a safe declaration, as the type of a checked numeral requires. -/
def NatSupportResolved (W : Layered.Nbe.World) : Prop :=
  ∃ n d, W.known.nat = some n ∧ W.decl n = some d ∧ d.Safe

/-- What a safe full check establishes about a term DAG `e` it accepts: every constant and
projection owner in `e` is a safe declaration (`check_constant`, `nbe.rs:5002-5038`), every
universe level in `e` uses only the parameters `ps`, a string literal in `e` has its ten support
slots resolved to safe declarations, and a numeral in `e` has `Nat` resolved to a safe declaration. -/
def SafeTerm (W : Layered.Nbe.World) (ps : List U32) (e : U32) : Prop :=
  (∀ c, CTermNames W.node e c → ∃ d, W.decl c = some d ∧ d.Safe) ∧
  Layered.Check.TermLevelsIn W ps e ∧
  (Layered.Check.CTermHasStr W.node e → StringSupportResolved W) ∧
  (Layered.Check.CTermHasNat W.node e → NatSupportResolved W)

/-- Motive of `derives_safeCheck`: a full inference under a substitution-free environment in a safe
context accepts only `SafeTerm`s, and a safe `checkValue` against a `SafeTerm` type accepts only
`SafeTerm` values. -/
def SafeCheckMotive (W : Layered.Nbe.World) (Δ : Layered.Nbe.Ctx) : Layered.Nbe.Form → Prop
  | .infer g σ e _ => g = .full → Δ.unsafe_ = false → σ.noSubst = true → SafeTerm W Δ.params e
  | .checkValue _ σ v t => Δ.unsafe_ = false → σ.noSubst = true →
      SafeTerm W Δ.params t → SafeTerm W Δ.params v
  | _ => True

private theorem nd_eq {node : U32 → Option expr_ast.Node} {e : U32} {a b : expr_ast.Node}
    (h : node e = some a) (h' : node e = some b) : a = b :=
  Option.some.inj (h.symm.trans h')

section SafeTermBuild
variable {W : Layered.Nbe.World} {ps : List U32} {e : U32}

theorem safeTerm_bound {i : U32} (h : W.node e = some (.Bound i)) : SafeTerm W ps e :=
  ⟨fun _ hc => by cases hc <;> exact absurd (nd_eq h ‹_›) (by simp), .bound h,
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp),
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_free {i : U32} (h : W.node e = some (.Free i)) : SafeTerm W ps e :=
  ⟨fun _ hc => by cases hc <;> exact absurd (nd_eq h ‹_›) (by simp), .free h,
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp),
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_nat {k : alloc.sync.Arc num_bigint.biguint.BigUint} (h : W.node e = some (.Nat k))
    (hns : NatSupportResolved W) : SafeTerm W ps e :=
  ⟨fun _ hc => by cases hc <;> exact absurd (nd_eq h ‹_›) (by simp), .natLit h,
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp),
   fun _ => hns⟩

theorem safeTerm_str {s : alloc.sync.Arc String} (h : W.node e = some (.Str s))
    (hss : StringSupportResolved W) : SafeTerm W ps e :=
  ⟨fun _ hc => by cases hc <;> exact absurd (nd_eq h ‹_›) (by simp), .strLit h, fun _ => hss,
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_sort {j : U32} (h : W.node e = some (.«Sort» j)) (hl : W.LevelUsesOnly j ps) :
    SafeTerm W ps e :=
  ⟨fun _ hc => by cases hc <;> exact absurd (nd_eq h ‹_›) (by simp), .sort h hl,
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp),
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_const {n : U32} {us : expr_ast.universe_args.UniverseArgs}
    (h : W.node e = some (.Const n us)) (hd : ∃ d, W.decl n = some d ∧ d.Safe)
    (hl : ∀ j ∈ Leap.EndStatement.UniverseArgs.toList us, W.LevelUsesOnly j ps) : SafeTerm W ps e :=
  ⟨fun c hc => by
     cases hc with
     | const h' => cases nd_eq h h'; exact hd
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   .const h hl, fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp),
   fun hs => by cases hs <;> exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_app {f a : U32} (h : W.node e = some (.App f a)) (hf : SafeTerm W ps f)
    (ha : SafeTerm W ps a) : SafeTerm W ps e :=
  ⟨fun c hc => by
     cases hc with
     | appL h' hc => cases nd_eq h h'; exact hf.1 c hc
     | appR h' hc => cases nd_eq h h'; exact ha.1 c hc
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   .app h hf.2.1 ha.2.1, fun hs => by
     cases hs with
     | appL h' hs => cases nd_eq h h'; exact hf.2.2.1 hs
     | appR h' hs => cases nd_eq h h'; exact ha.2.2.1 hs
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   fun hs => by
     cases hs with
     | appL h' hs => cases nd_eq h h'; exact hf.2.2.2 hs
     | appR h' hs => cases nd_eq h h'; exact ha.2.2.2 hs
     | _ => exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_lam {d b : U32} (h : W.node e = some (.Lam d b)) (hd : SafeTerm W ps d)
    (hb : SafeTerm W ps b) : SafeTerm W ps e :=
  ⟨fun c hc => by
     cases hc with
     | lamDom h' hc => cases nd_eq h h'; exact hd.1 c hc
     | lamBody h' hc => cases nd_eq h h'; exact hb.1 c hc
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   .lam h hd.2.1 hb.2.1, fun hs => by
     cases hs with
     | lamDom h' hs => cases nd_eq h h'; exact hd.2.2.1 hs
     | lamBody h' hs => cases nd_eq h h'; exact hb.2.2.1 hs
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   fun hs => by
     cases hs with
     | lamDom h' hs => cases nd_eq h h'; exact hd.2.2.2 hs
     | lamBody h' hs => cases nd_eq h h'; exact hb.2.2.2 hs
     | _ => exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_pi {d b : U32} (h : W.node e = some (.Pi d b)) (hd : SafeTerm W ps d)
    (hb : SafeTerm W ps b) : SafeTerm W ps e :=
  ⟨fun c hc => by
     cases hc with
     | piDom h' hc => cases nd_eq h h'; exact hd.1 c hc
     | piBody h' hc => cases nd_eq h h'; exact hb.1 c hc
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   .pi h hd.2.1 hb.2.1, fun hs => by
     cases hs with
     | piDom h' hs => cases nd_eq h h'; exact hd.2.2.1 hs
     | piBody h' hs => cases nd_eq h h'; exact hb.2.2.1 hs
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   fun hs => by
     cases hs with
     | piDom h' hs => cases nd_eq h h'; exact hd.2.2.2 hs
     | piBody h' hs => cases nd_eq h h'; exact hb.2.2.2 hs
     | _ => exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_pi_inv {d b : U32} (h : W.node e = some (.Pi d b)) (he : SafeTerm W ps e) :
    SafeTerm W ps d ∧ SafeTerm W ps b := by
  obtain ⟨hn, hl, hs, hns⟩ := he
  have hl' : Layered.Check.TermLevelsIn W ps d ∧ Layered.Check.TermLevelsIn W ps b := by
    cases hl with
    | pi h' hd hb => cases nd_eq h h'; exact ⟨hd, hb⟩
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  exact ⟨⟨fun c hc => hn c (.piDom h hc), hl'.1, fun hs' => hs (.piDom h hs'),
      fun hs' => hns (.piDom h hs')⟩,
    ⟨fun c hc => hn c (.piBody h hc), hl'.2, fun hs' => hs (.piBody h hs'),
      fun hs' => hns (.piBody h hs')⟩⟩

theorem safeTerm_let {t v b : U32} (h : W.node e = some (.Let t v b)) (ht : SafeTerm W ps t)
    (hv : SafeTerm W ps v) (hb : SafeTerm W ps b) : SafeTerm W ps e :=
  ⟨fun c hc => by
     cases hc with
     | letTy h' hc => cases nd_eq h h'; exact ht.1 c hc
     | letVal h' hc => cases nd_eq h h'; exact hv.1 c hc
     | letBody h' hc => cases nd_eq h h'; exact hb.1 c hc
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   .letE h ht.2.1 hv.2.1 hb.2.1, fun hs => by
     cases hs with
     | letTy h' hs => cases nd_eq h h'; exact ht.2.2.1 hs
     | letVal h' hs => cases nd_eq h h'; exact hv.2.2.1 hs
     | letBody h' hs => cases nd_eq h h'; exact hb.2.2.1 hs
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   fun hs => by
     cases hs with
     | letTy h' hs => cases nd_eq h h'; exact ht.2.2.2 hs
     | letVal h' hs => cases nd_eq h h'; exact hv.2.2.2 hs
     | letBody h' hs => cases nd_eq h h'; exact hb.2.2.2 hs
     | _ => exact absurd (nd_eq h ‹_›) (by simp)⟩

theorem safeTerm_proj {n i s : U32} (h : W.node e = some (.Proj n i s))
    (hn : ∃ d, W.decl n = some d ∧ d.Safe) (hs : SafeTerm W ps s) : SafeTerm W ps e :=
  ⟨fun c hc => by
     cases hc with
     | projOwner h' => cases nd_eq h h'; exact hn
     | projRecv h' hc => cases nd_eq h h'; exact hs.1 c hc
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   .proj h hs.2.1, fun hs' => by
     cases hs' with
     | projRecv h' hs' => cases nd_eq h h'; exact hs.2.2.1 hs'
     | _ => exact absurd (nd_eq h ‹_›) (by simp),
   fun hs' => by
     cases hs' with
     | projRecv h' hs' => cases nd_eq h h'; exact hs.2.2.2 hs'
     | _ => exact absurd (nd_eq h ‹_›) (by simp)⟩

end SafeTermBuild

/-- A string schema resolves all ten support slots to safe declarations. -/
theorem stringSupportResolved_of_schema {W : Layered.Nbe.World} {e : U32} (h : W.StringTypeSchema e) :
    StringSupportResolved W := by
  obtain ⟨-, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    h1, h1d, h1s, h2, h2d, h2s, h3, h3d, h3s, h4, h4d, h4s, h5, h5d, h5s, h6, h6d, h6s,
    h7, h7d, h7s, h8, h8d, h8s, h9, h9d, h9s, h10, h10d, h10s, -⟩ := h
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, h1, h1d, h1s⟩
  · exact ⟨_, _, h2, h2d, h2s⟩
  · exact ⟨_, _, h3, h3d, h3s⟩
  · exact ⟨_, _, h4, h4d, h4s⟩
  · exact ⟨_, _, h5, h5d, h5s⟩
  · exact ⟨_, _, h6, h6d, h6s⟩
  · exact ⟨_, _, h7, h7d, h7s⟩
  · exact ⟨_, _, h8, h8d, h8s⟩
  · exact ⟨_, _, h9, h9d, h9s⟩
  · exact ⟨_, _, h10, h10d, h10s⟩

theorem stringSupportSafe_of_schema {W : Layered.Nbe.World} {e : U32} (h : W.StringTypeSchema e) :
    StringSupportSafe W := by
  obtain ⟨-, nStr, nOfList, nChar, nOfNat, nList, nNil, nCons, nNat, nZero, nSucc,
    dStr, dOfList, dChar, dOfNat, dList, dNil, dCons, dNat, dZero, dSucc,
    h1, h1d, h1s, h2, h2d, h2s, h3, h3d, h3s, h4, h4d, h4s, h5, h5d, h5s, h6, h6d, h6s,
    h7, h7d, h7s, h8, h8d, h8s, h9, h9d, h9s, h10, h10d, h10s, -⟩ := h
  intro n hn
  rcases hn with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
  · rw [h1] at hn; cases hn; exact ⟨_, h1d, h1s⟩
  · rw [h2] at hn; cases hn; exact ⟨_, h2d, h2s⟩
  · rw [h3] at hn; cases hn; exact ⟨_, h3d, h3s⟩
  · rw [h4] at hn; cases hn; exact ⟨_, h4d, h4s⟩
  · rw [h5] at hn; cases hn; exact ⟨_, h5d, h5s⟩
  · rw [h6] at hn; cases hn; exact ⟨_, h6d, h6s⟩
  · rw [h7] at hn; cases hn; exact ⟨_, h7d, h7s⟩
  · rw [h8] at hn; cases hn; exact ⟨_, h8d, h8s⟩
  · rw [h9] at hn; cases hn; exact ⟨_, h9d, h9s⟩
  · rw [h10] at hn; cases hn; exact ⟨_, h10d, h10s⟩

/-- Every derivation satisfies `SafeCheckMotive` (induction on `Derives`). The non-congruence cases
are `inferConst` (its `.full` premise gives `d.Safe` and the level scope), `inferSort` (level scope),
`inferProj` (the owner's `d.Safe` from the `projType` premise), `inferNat` (`W.known.nat` reserved safe),
`inferStr` (`stringFullSchema`'s `StringTypeSchema`), and `checkValueLamSame` (the shared domain is safe
as part of the type). -/
theorem derives_safeCheck {W : Layered.Nbe.World} {Δ : Layered.Nbe.Ctx} {f : Layered.Nbe.Form}
    (h : Derives W Δ f) : SafeCheckMotive W Δ f := by
  induction h with
  | inferBound h1 _ _ _ => intro _ _ _; exact safeTerm_bound h1
  | inferFree h1 _ _ => intro _ _ _; exact safeTerm_free h1
  | inferSort h1 _ h3 => intro hg _ hns; exact safeTerm_sort h1 ((h3 hg).2 hns)
  | inferConst h1 _ h3 _ h5 _ _ =>
    intro hg hu hns
    obtain ⟨hs, -, hl⟩ := h5 hg
    exact safeTerm_const h1 ⟨_, h3, hs hu⟩ (hl hns)
  | inferNat h1 h2 _ =>
    intro _ _ _
    obtain ⟨hk, d, hd, hs⟩ := h2
    exact safeTerm_nat h1 ⟨_, d, hk, hd, hs⟩
  | inferStr h1 hst _ =>
    intro hg _ _
    subst hg
    cases hst with
    | stringFullSchema _ _ hsch => exact safeTerm_str h1 (stringSupportResolved_of_schema hsch)
  | appFullUses h1 _ _ _ _ _ _ _ _ _ ihf _ _ iha _ _ _ _ =>
    intro _ hu hns; exact safeTerm_app h1 (ihf rfl hu hns) (iha rfl hu hns)
  | appFullAvoids h1 _ _ _ _ _ _ _ _ _ ihf _ _ iha _ _ _ =>
    intro _ hu hns; exact safeTerm_app h1 (ihf rfl hu hns) (iha rfl hu hns)
  | appFullLamClosed h1 h2 _ _ _ _ _ _ _ _ _ _ ihd _ _ ihb iha _ _ =>
    intro _ hu hns
    exact safeTerm_app h1 (safeTerm_lam h2 (ihd rfl hu hns) (ihb rfl hu hns))
      (iha rfl hu hns)
  | inferAgree _ h2 _ ih =>
    intro hg hu hns; exact ih hg hu (by rw [h2.noSubst_eq]; exact hns)
  | lamFull h1 _ _ _ _ _ _ _ _ ihd _ _ ihb =>
    intro _ hu hns; exact safeTerm_lam h1 (ihd rfl hu hns) (ihb rfl hu hns)
  | inferPi h1 _ _ _ _ _ _ _ ihd _ _ ihb _ =>
    intro hg hu hns; exact safeTerm_pi h1 (ihd hg hu hns) (ihb hg hu hns)
  | letFull h1 _ _ _ _ _ _ _ _ iht _ ihv _ _ _ _ ihb =>
    intro _ hu hns
    exact safeTerm_let h1 (iht rfl hu hns) (ihv rfl hu hns) (ihb rfl hu hns)
  | inferProj h1 _ _ h4 ihs _ _ =>
    intro hg hu hns
    subst hg
    cases h4 with
    | projType _ hd hsf _ _ _ _ _ _ _ _ _ _ _ => exact safeTerm_proj h1 ⟨_, hd, hsf rfl hu⟩ (ihs rfl hu hns)
  | checkValueBase _ _ _ _ ihv _ _ _ => intro hu hns _; exact ihv rfl hu hns
  | checkValueLamSame h1 h2 _ _ _ _ _ ihb =>
    intro hu hns ht
    obtain ⟨ha, htb⟩ := safeTerm_pi_inv h2 ht
    exact safeTerm_lam h1 ha (ihb hu hns htb)
  | checkValueLamDiff h1 h2 _ _ _ _ _ _ _ _ _ _ iha _ _ _ _ _ ihb =>
    intro hu hns ht
    obtain ⟨-, htb⟩ := safeTerm_pi_inv h2 ht
    exact safeTerm_lam h1 (iha rfl hu hns) (ihb hu hns htb)
  | _ => first | exact True.intro | (intro hg; cases hg)

theorem safeTerm_of_infer_full {W : Layered.Nbe.World} {Δ : Layered.Nbe.Ctx} {e : U32} {τ : CVal}
    (hsafe : Δ.unsafe_ = false) (hd : Derives W Δ (.infer .full CEnv.empty e τ)) :
    SafeTerm W Δ.params e := by
  exact derives_safeCheck hd rfl hsafe rfl

theorem safeTerm_of_checkValue {W : Layered.Nbe.World} {Δ : Layered.Nbe.Ctx}
    {allSame : Bool} {v ty : U32} {τ : CVal}
    (hsafe : Δ.unsafe_ = false) (hinfTy : Derives W Δ (.infer .full CEnv.empty ty τ))
    (hd : Derives W Δ (.checkValue allSame CEnv.empty v ty)) :
    SafeTerm W Δ.params v := by
  exact derives_safeCheck hd hsafe rfl (safeTerm_of_infer_full hsafe hinfTy)

theorem noFree_frees_false {node : U32 → Option expr_ast.Node} {e : U32} (h : NoFree node e) :
    ∀ {i}, ¬ Layered.Check.CTermFrees node e i := by
  induction h with
  | bound h | sort h | const h | nat h | str h =>
    intro i hf; cases hf <;> exact absurd (nd_eq h ‹_›) (by simp)
  | app h _ _ ihf iha =>
    intro i hf
    cases hf with
    | appL h' hf => cases nd_eq h h'; exact ihf hf
    | appR h' hf => cases nd_eq h h'; exact iha hf
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | lam h _ _ ihd ihb =>
    intro i hf
    cases hf with
    | lamDom h' hf => cases nd_eq h h'; exact ihd hf
    | lamBody h' hf => cases nd_eq h h'; exact ihb hf
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | pi h _ _ ihd ihb =>
    intro i hf
    cases hf with
    | piDom h' hf => cases nd_eq h h'; exact ihd hf
    | piBody h' hf => cases nd_eq h h'; exact ihb hf
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | letE h _ _ _ iht ihv ihb =>
    intro i hf
    cases hf with
    | letTy h' hf => cases nd_eq h h'; exact iht hf
    | letVal h' hf => cases nd_eq h h'; exact ihv hf
    | letBody h' hf => cases nd_eq h h'; exact ihb hf
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | proj h _ ihs =>
    intro i hf
    cases hf with
    | projRecv h' hf => cases nd_eq h h'; exact ihs hf
    | _ => exact absurd (nd_eq h ‹_›) (by simp)

theorem restrict_decl_some {W : Layered.Nbe.World} {keep : U32 → Bool} {n : U32} {d : DeclInfo}
    (h : (restrictWorld W keep).decl n = some d) : keep n = true ∧ W.decl n = some d := by
  simp only [restrictWorld] at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

theorem crowEdge_of_restrict {W : Layered.Nbe.World} {keep : U32 → Bool} {n m : U32}
    (h : CRowEdge (restrictWorld W keep) n m) : CRowEdge W n m := by
  cases h with
  | ty hd hc => exact .ty (restrict_decl_some hd).2 hc
  | defVal hd hs hk hc => exact .defVal (restrict_decl_some hd).2 hs hk hc
  | recRuleCtor hd hk hr => exact .recRuleCtor (restrict_decl_some hd).2 hk hr
  | recRuleRhs hd hk hr hc => exact .recRuleRhs (restrict_decl_some hd).2 hk hr hc
  | ctorInduct hd hk => exact .ctorInduct (restrict_decl_some hd).2 hk
  | recInduct hd hk => exact .recInduct (restrict_decl_some hd).2 hk
  | indCtor hd hk hc => exact .indCtor (restrict_decl_some hd).2 hk hc
  | indAll hd hk hc => exact .indAll (restrict_decl_some hd).2 hk hc

private theorem cleanTerm_of_keep {W : Layered.Nbe.World} {keep : U32 → Bool} {e : U32}
    (hnoFree : NoFree W.node e)
    (hnames : ∀ c, CTermNames W.node e c → keep c = true)
    (hstr : Layered.Check.CTermHasStr W.node e → StringKnownKept W keep) :
    Layered.Check.CleanTerm (restrictWorld W keep) (fun n => !keep n) (fun _ => False) e := by
  refine ⟨fun c hc => by simp [hnames c hc], fun i hi => noFree_frees_false hnoFree hi, fun hs => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hstr hs
  exact ⟨fun n hn => by simp [h1 n hn], fun n hn => by simp [h2 n hn], fun n hn => by simp [h3 n hn],
    fun n hn => by simp [h4 n hn], fun n hn => by simp [h5 n hn], fun n hn => by simp [h6 n hn],
    fun n hn => by simp [h7 n hn]⟩

/-- Restricting `W` to a `KeepClosed` set is a closed subworld with the dropped rows as `S_new`. -/
theorem worldSubClosed_restrict {W : Layered.Nbe.World} {keep : U32 → Bool}
    (hclosed : KeepClosed W keep) :
    Layered.Check.WorldSubClosed (restrictWorld W keep) W (fun n => !keep n) := by
  exact {
    node_eq := rfl
    srcLevel_eq := rfl
    level_eq := rfl
    known_eq := rfl
    natOp_eq := rfl
    authorized_clean := fun _ _ => Iff.rfl
    decl_clean := fun n hn => by
      have hk : keep n = true := by simpa using hn
      simp [restrictWorld, hk]
    decl_new := fun n hn => by
      have hk : keep n = false := by simpa using hn
      simp [restrictWorld, hk]
    row_closed := fun n d m hd he => by
      obtain ⟨hk, hd'⟩ := restrict_decl_some hd
      simp [hclosed.rowClosed n d m hk hd' (crowEdge_of_restrict he)]
    decl_ty_clean := fun n d hd => by
      obtain ⟨hk, hd'⟩ := restrict_decl_some hd
      exact cleanTerm_of_keep (hclosed.declNoFree n d hk hd').1
        (fun c hc => hclosed.rowClosed n d c hk hd' (.ty hd' hc)) (hclosed.declStrClean n d hk hd').1
    decl_def_clean := fun n d val hints hd hs hkd => by
      obtain ⟨hk, hd'⟩ := restrict_decl_some hd
      exact cleanTerm_of_keep ((hclosed.declNoFree n d hk hd').2.1 val hints hkd)
        (fun c hc => hclosed.rowClosed n d c hk hd' (.defVal hd' hs hkd hc))
        ((hclosed.declStrClean n d hk hd').2.1 val hints hkd)
    decl_rec_clean := fun n d np ni nm nmin rules k ind r hd hkd hr => by
      obtain ⟨hk, hd'⟩ := restrict_decl_some hd
      exact cleanTerm_of_keep ((hclosed.declNoFree n d hk hd').2.2 np ni nm nmin rules k ind r hkd hr)
        (fun c hc => hclosed.rowClosed n d c hk hd' (.recRuleRhs hd' hkd hr hc))
        ((hclosed.declStrClean n d hk hd').2.2 np ni nm nmin rules k ind r hkd hr) }

theorem knownClean_restrict {W : Layered.Nbe.World} {keep : U32 → Bool}
    (hknown : KnownKept W keep) :
    Layered.Check.KnownClean (restrictWorld W keep) (fun n => !keep n) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hknown
  exact ⟨fun n hn => by simp [h1 n hn], fun n hn => by simp [h2 n hn], fun n hn => by simp [h3 n hn],
    fun n hn => by simp [h4 n hn], fun n hn => by simp [h5 n hn]⟩

theorem cleanTerm_restrict {W : Layered.Nbe.World} {keep : U32 → Bool} {e : U32}
    (hnoFree : NoFree W.node e)
    (hnames : ∀ c, CTermNames W.node e c → keep c = true)
    (hstr : Layered.Check.CTermHasStr W.node e → StringKnownKept W keep) :
    Layered.Check.CleanTerm (restrictWorld W keep) (fun n => !keep n) (fun _ => False) e := by
  exact cleanTerm_of_keep hnoFree hnames hstr

/-- A worker certificate in `W` is one in the restriction of `W` to a `KeepClosed` set holding
every name the declaration mentions (`Layered.Check.declDerivesCert_strengthen`). -/
theorem declDerivesCert_restrict {W : Layered.Nbe.World} {keep : U32 → Bool}
    {d : env.Decl} {value : Option U32} {thm : Bool}
    (hclosed : KeepClosed W keep) (hknown : KnownKept W keep)
    (hcert : Layered.Check.DeclDerivesCert W d value thm)
    (hnoFreeTy : NoFree W.node d.ty)
    (hnamesTy : ∀ c, CTermNames W.node d.ty c → keep c = true)
    (hstrTy : Layered.Check.CTermHasStr W.node d.ty → StringKnownKept W keep)
    (hval : ∀ v, value = some v →
      NoFree W.node v ∧ (∀ c, CTermNames W.node v c → keep c = true) ∧
      (Layered.Check.CTermHasStr W.node v → StringKnownKept W keep)) :
    Layered.Check.DeclDerivesCert (restrictWorld W keep) d value thm := by
  exact Layered.Check.declDerivesCert_strengthen (worldSubClosed_restrict hclosed)
    (knownClean_restrict hknown) hcert (cleanTerm_restrict hnoFreeTy hnamesTy hstrTy)
    (fun v hv => (hval v hv).elim fun a bc => cleanTerm_restrict a bc.1 bc.2)

/-! ### 2. Physical-to-Model environment coupling (`PhysTermTree`, `PhysRowCoupled`, `PhysWorldCoupled`) -/

/-- Exact equivalence between `Leap.EndStatement.fixedSpellings` and `Model.spelledNames` (0 sorry). -/
theorem fixedSpellings_iff_spelledNames (sp : Lean.Name) :
    sp ∈ fixedSpellings ↔ sp ∈ Model.spelledNames := by
  constructor <;> intro h
  · simp only [fixedSpellings, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · simp only [Model.spelledNames, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide

/-- Source level handle `l` in `srcLevels` decodes to abstract `Model.ULevel` tree `u` via `decodeName`. -/
inductive PhysLevelTree (srcLevels : Nat → Option level_ast.Univ)
    (decodeName : U32 → Option Model.Name) : U32 → Model.ULevel → Prop where
  | zero {l} : srcLevels l.val = some .Zero → PhysLevelTree srcLevels decodeName l .zero
  | succ {l a u} : srcLevels l.val = some (.Succ a) →
      PhysLevelTree srcLevels decodeName a u → PhysLevelTree srcLevels decodeName l (.succ u)
  | max {l a b u v} : srcLevels l.val = some (.Max a b) →
      PhysLevelTree srcLevels decodeName a u → PhysLevelTree srcLevels decodeName b v →
      PhysLevelTree srcLevels decodeName l (.max u v)
  | imax {l a b u v} : srcLevels l.val = some (.IMax a b) →
      PhysLevelTree srcLevels decodeName a u → PhysLevelTree srcLevels decodeName b v →
      PhysLevelTree srcLevels decodeName l (.imax u v)
  | param {l p nm} : srcLevels l.val = some (.Param p) → decodeName p = some nm →
      PhysLevelTree srcLevels decodeName l (.param nm)

/-- Source term handle `e` in `nodes` decodes to abstract `Model.Term` tree `t` via `decodeName`. -/
inductive PhysTermTree (nodes : Nat → Option expr_ast.Node)
    (srcLevels : Nat → Option level_ast.Univ)
    (decodeName : U32 → Option Model.Name) : U32 → Model.Term → Prop where
  | bound {e i} : nodes e.val = some (.Bound i) →
      PhysTermTree nodes srcLevels decodeName e (.bound i.val)
  | free {e i} : nodes e.val = some (.Free i) →
      PhysTermTree nodes srcLevels decodeName e (.free i.val)
  | sort {e l u} : nodes e.val = some (.«Sort» l) →
      PhysLevelTree srcLevels decodeName l u →
      PhysTermTree nodes srcLevels decodeName e (.sort u)
  | const {e n nm us ls} : nodes e.val = some (.Const n us) →
      decodeName n = some nm →
      List.Forall₂ (PhysLevelTree srcLevels decodeName) (Leap.EndStatement.UniverseArgs.toList us) ls →
      PhysTermTree nodes srcLevels decodeName e (.const nm ls)
  | app {e f a fT aT} : nodes e.val = some (.App f a) →
      PhysTermTree nodes srcLevels decodeName f fT →
      PhysTermTree nodes srcLevels decodeName a aT →
      PhysTermTree nodes srcLevels decodeName e (.app fT aT)
  | lam {e d b dT bT} : nodes e.val = some (.Lam d b) →
      PhysTermTree nodes srcLevels decodeName d dT →
      PhysTermTree nodes srcLevels decodeName b bT →
      PhysTermTree nodes srcLevels decodeName e (.lam dT bT)
  | pi {e d b dT bT} : nodes e.val = some (.Pi d b) →
      PhysTermTree nodes srcLevels decodeName d dT →
      PhysTermTree nodes srcLevels decodeName b bT →
      PhysTermTree nodes srcLevels decodeName e (.pi dT bT)
  | letE {e ty v b tyT vT bT} : nodes e.val = some (.Let ty v b) →
      PhysTermTree nodes srcLevels decodeName ty tyT →
      PhysTermTree nodes srcLevels decodeName v vT →
      PhysTermTree nodes srcLevels decodeName b bT →
      PhysTermTree nodes srcLevels decodeName e (.letE tyT vT bT)
  | proj {e owner nm idx s sT} : nodes e.val = some (.Proj owner idx s) →
      decodeName owner = some nm →
      PhysTermTree nodes srcLevels decodeName s sT →
      PhysTermTree nodes srcLevels decodeName e (.proj nm idx.val sT)
  | natLit {e k} : nodes e.val = some (.Nat k) →
      PhysTermTree nodes srcLevels decodeName e (.natLit k.val)
  | strLit {e s} : nodes e.val = some (.Str s) →
      PhysTermTree nodes srcLevels decodeName e (.strLit (alloc.sync.Arc.deref s))

/-- Physical `DeclInfo` matches an abstract `Model.Row` under `decodeName`. -/
structure PhysRowCoupled (nodes : Nat → Option expr_ast.Node)
    (srcLevels : Nat → Option level_ast.Univ)
    (decodeName : U32 → Option Model.Name)
    (d : DeclInfo) (r : Model.Row) : Prop where
  params : List.Forall₂ (fun p nm => decodeName p = some nm) d.params r.params
  ty : PhysTermTree nodes srcLevels decodeName d.ty r.type
  unsafeEq : d.unsafe_ = r.unsafeFlag
  partialEq : d.partial_ = r.partialFlag
  kindAxiom : d.kind = .Axiom ↔ r.kind = .axiom
  kindOpaque : d.kind = .Opaque ↔ r.kind = .opaque
  kindDef : ∀ val hints, d.kind = .Definition val hints →
    ∃ vT hT, r.kind = .definition vT hT ∧ PhysTermTree nodes srcLevels decodeName val vT
  kindDefRev : ∀ vT hT, r.kind = .definition vT hT →
    ∃ val hints, d.kind = .Definition val hints ∧ PhysTermTree nodes srcLevels decodeName val vT
  kindFormer : ∀ np ni ctors rec refl nst all res idx,
    d.kind = .Inductive np ni ctors rec refl nst all res idx →
    ∃ ctorsN allN resU idxU,
      r.kind = .former np.val ni.val ctorsN rec refl nst.val allN resU idxU ∧
      List.Forall₂ (fun h nm => decodeName h = some nm) ctors.val ctorsN ∧
      List.Forall₂ (fun h nm => decodeName h = some nm) all.val allN ∧
      PhysLevelTree srcLevels decodeName res resU ∧
      PhysLevelTree srcLevels decodeName idx idxU
  kindCtor : ∀ ind np nf, d.kind = .Constructor ind np nf →
    ∃ indN, r.kind = .ctor indN np.val nf.val ∧ decodeName ind = some indN
  kindCtorRev : ∀ indN np nf, r.kind = .ctor indN np nf →
    ∃ ind np' nf', d.kind = .Constructor ind np' nf' ∧ decodeName ind = some indN ∧
      np'.val = np ∧ nf'.val = nf
  kindRec : ∀ np ni nm nmin rules k ind,
    d.kind = .Recursor np ni nm nmin rules k ind →
    ∃ rulesM indN,
      r.kind = .recursor np.val ni.val nm.val nmin.val rulesM k indN ∧
      decodeName ind = some indN ∧
      List.Forall₂ (fun (rl : env.Rule) (rm : Model.Rule) =>
        decodeName rl.ctor = some rm.ctor ∧ rl.nfields.val = rm.nfields ∧
        PhysTermTree nodes srcLevels decodeName rl.rhs rm.rhs) rules.val rulesM
  kindQuot : ∀ q, d.kind = .Quot q →
    ∃ qk fam eqName, r.kind = .quotient qk fam eqName ∧
      (q = "type" ↔ qk = .type) ∧ (q = "ctor" ↔ qk = .ctor) ∧
      (q = "lift" ↔ qk = .lift) ∧ (q = "ind" ↔ qk = .ind)

/-- Whether `t : Model.Term` contains any `.natLit` leaf. -/
abbrev TermHasNatTree : Model.Term → Prop := Model.TermHasNatTree

/-- Whether `t : Model.Term` contains any `.strLit` leaf. -/
abbrev TermHasStrTree : Model.Term → Prop := Model.TermHasStrTree

/-- Whether any term stored in `r : Model.Row` contains a `.natLit` leaf. -/
abbrev RowHasNatTree : Model.Row → Prop := Model.RowHasNatTree

/-- Whether any term stored in `r : Model.Row` contains a `.strLit` leaf. -/
abbrev RowHasStrTree : Model.Row → Prop := Model.RowHasStrTree

/-- Keep predicate selecting exactly the physical declaration handles belonging to cone `C`. -/
noncomputable def keepOfCone (C : List Model.Row) (decodeName : U32 → Option Model.Name)
    (n : U32) : Bool := by
  classical exact decide (∃ r ∈ C, decodeName n = some r.name)

theorem keepOfCone_eq_true_iff {C : List Model.Row} {decodeName : U32 → Option Model.Name} {n : U32} :
    keepOfCone C decodeName n = true ↔ ∃ r ∈ C, decodeName n = some r.name := by
  classical simp [keepOfCone]

/-- Every `Nat` literal support spelling resolves in `g` to a safe declaration kept in `C`. -/
def NatLitInCone (W : Layered.Nbe.World) (g : GenContextC) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) : Prop :=
  ∀ sp ∈ ([`Nat, `Nat.zero, `Nat.succ] : List Model.Name),
    ∃ h d, g.resolve sp = some h ∧ W.decl h = some d ∧ d.Safe ∧
      keepOfCone C decodeName h = true

/-- Every `String` literal support spelling resolves in `g` to a safe declaration kept in `C`. -/
def StrLitInCone (W : Layered.Nbe.World) (g : GenContextC) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) : Prop :=
  ∀ sp ∈ ([`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons,
           `Nat, `Nat.zero, `Nat.succ] : List Model.Name),
    ∃ h d, g.resolve sp = some h ∧ W.decl h = some d ∧ d.Safe ∧
      keepOfCone C decodeName h = true

/-- Support spellings actually observed by `Model.Roles.litN k`. -/
def natLiteralHeads : Nat → List Model.Name
  | 0 => [`Nat.zero]
  | _ + 1 => [`Nat.succ, `Nat.zero]

/-- Support spellings actually observed by `Model.Roles.litL cs`. -/
def stringListHeads : List Char → List Model.Name
  | [] => [`List.nil, `Char]
  | c :: cs => [`List.cons, `Char, `Char.ofNat] ++ natLiteralHeads c.toNat ++ stringListHeads cs

/-- Support spellings actually observed by `Model.Roles.litS text`. -/
def stringLiteralHeads (text : String) : List Model.Name :=
  `String.ofList :: stringListHeads text.toList

/-- The literal `text` occurs as a `.strLit` node inside `t`. -/
def TermHasString (text : String) : Model.Term → Prop
  | .strLit s => s = text
  | .app f a | .lam f a | .pi f a => TermHasString text f ∨ TermHasString text a
  | .letE t v b => TermHasString text t ∨ TermHasString text v ∨ TermHasString text b
  | .proj _ _ s => TermHasString text s
  | _ => False

/-- The literal `text` occurs as a `.strLit` node inside `r`'s type, definition value, or a
recursor rule RHS. -/
def RowHasString (text : String) (r : Model.Row) : Prop :=
  TermHasString text r.type ∨
  match r.kind with
  | .definition v _ => TermHasString text v
  | .recursor _ _ _ _ rules _ _ => ∃ rl ∈ rules, TermHasString text rl.rhs
  | _ => False

/-- Every head in `stringLiteralHeads text` is a fixed spelling, a fixed model name, and a member
of the ten-name `StrLitInCone` support list. -/
private theorem natLiteralHeads_mem_strLit {k : Nat} {sp : Model.Name}
    (h : sp ∈ natLiteralHeads k) :
    sp ∈ ([`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons,
           `Nat, `Nat.zero, `Nat.succ] : List Model.Name) := by
  cases k <;> simp only [natLiteralHeads, List.mem_cons, List.not_mem_nil, or_false] at h
  · subst h; decide
  · rcases h with rfl | rfl <;> decide

private theorem stringListHeads_mem_strLit {cs : List Char} {sp : Model.Name}
    (h : sp ∈ stringListHeads cs) :
    sp ∈ ([`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons,
           `Nat, `Nat.zero, `Nat.succ] : List Model.Name) := by
  induction cs with
  | nil =>
    simp only [stringListHeads, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide
  | cons c cs ih =>
    simp only [stringListHeads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (((rfl | rfl | rfl) | hn) | hr)
    · decide
    · decide
    · decide
    · exact natLiteralHeads_mem_strLit hn
    · exact ih hr

theorem stringLiteralHeads_mem_strLit {text : String} {sp : Model.Name}
    (h : sp ∈ stringLiteralHeads text) :
    sp ∈ ([`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons,
           `Nat, `Nat.zero, `Nat.succ] : List Model.Name) := by
  rcases List.mem_cons.mp h with rfl | hr
  · decide
  · exact stringListHeads_mem_strLit hr

private theorem strLit_mem_fixedSpellings {sp : Model.Name}
    (h : sp ∈ ([`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons,
                `Nat, `Nat.zero, `Nat.succ] : List Model.Name)) :
    sp ∈ fixedSpellings ∧ sp ∈ Model.fixedNames := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

theorem termHasString_to_tree {text : String} {t : Model.Term}
    (h : TermHasString text t) : TermHasStrTree t := by
  induction t with
  | strLit s => trivial
  | app f a ihf iha => exact h.elim (fun hf => .inl (ihf hf)) (fun ha => .inr (iha ha))
  | lam f a ihf iha => exact h.elim (fun hf => .inl (ihf hf)) (fun ha => .inr (iha ha))
  | pi f a ihf iha => exact h.elim (fun hf => .inl (ihf hf)) (fun ha => .inr (iha ha))
  | letE t v b iht ihv ihb =>
    rcases h with ht | hv | hb
    · exact .inl (iht ht)
    · exact .inr (.inl (ihv hv))
    · exact .inr (.inr (ihb hb))
  | proj _ _ s ihs => exact ihs h
  | _ => cases h

/-- Every support head actually observed by `Model.Roles.litS text` resolves in `g` to a safe
declaration kept in `C`. -/
def StrLitHeadsInCone (W : Layered.Nbe.World) (g : GenContextC) (C : List Model.Row)
    (decodeName : U32 → Option Model.Name) (text : String) : Prop :=
  ∀ sp ∈ stringLiteralHeads text,
    ∃ h d, g.resolve sp = some h ∧ W.decl h = some d ∧ d.Safe ∧
      keepOfCone C decodeName h = true

theorem StrLitInCone.toHeads {W : Layered.Nbe.World} {g : GenContextC} {C : List Model.Row}
    {decodeName : U32 → Option Model.Name}
    (hS : StrLitInCone W g C decodeName) (text : String) :
    StrLitHeadsInCone W g C decodeName text :=
  fun _ hsp => hS _ (stringLiteralHeads_mem_strLit hsp)

private theorem head_some_coord {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {ℓ : Nat} {sp : Lean.Name} {us : List (Level ℓ)} {e : Expr ζ ℓ 0}
    (read : ρ.head sp us = some e) : ∃ rc, ρ.coord sp = some rc := by
  obtain ⟨rc, coord, _⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨rc, coord⟩

private theorem litN_coord {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {ℓ : Nat} :
    ∀ {k : Nat} {e : Expr ζ ℓ 0}, ρ.litN k = some e →
      ∀ sp ∈ natLiteralHeads k, ∃ rc, ρ.coord sp = some rc
  | 0, e, read, sp, mem => by
    simp only [natLiteralHeads, List.mem_singleton] at mem
    subst sp
    exact head_some_coord (by simpa only [Model.Roles.litN] using read)
  | k + 1, e, read, sp, mem => by
    simp only [Model.Roles.litN, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨succ, hs, prev, hp, _⟩ := read
    simp only [natLiteralHeads, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact head_some_coord hs
    · exact litN_coord hp _ (by cases k <;> simp [natLiteralHeads])

private theorem litL_coord {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {ℓ : Nat} :
    ∀ {cs : List Char} {e : Expr ζ ℓ 0}, ρ.litL cs = some e →
      ∀ sp ∈ stringListHeads cs, ∃ rc, ρ.coord sp = some rc
  | [], e, read, sp, mem => by
    simp only [Model.Roles.litL, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨nil, hn, chr, hc, _⟩ := read
    simp only [stringListHeads, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact head_some_coord hn
    · exact head_some_coord hc
  | c :: cs, e, read, sp, mem => by
    simp only [Model.Roles.litL, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
    obtain ⟨cons, hc, chr, hchr, ofNat, ho, lit, hl, tail, ht, _⟩ := read
    simp only [stringListHeads, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (((rfl | rfl | rfl) | hn) | hrest)
    · exact head_some_coord hc
    · exact head_some_coord hchr
    · exact head_some_coord ho
    · exact litN_coord hl _ hn
    · exact litL_coord ht _ hrest

private theorem litS_coord {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {ℓ : Nat} {text : String} {e : Expr ζ ℓ 0}
    (read : ρ.litS text = some e) :
    ∀ sp ∈ stringLiteralHeads text, ∃ rc, ρ.coord sp = some rc := by
  simp only [Model.Roles.litS, Option.bind_eq_bind, Option.bind_eq_some_iff] at read
  obtain ⟨ofList, ho, chars, hc, _⟩ := read
  intro sp mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact head_some_coord ho
  · exact litL_coord hc _ mem

theorem reads_stringCoord {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {R : HeadRuleSet ζ} {ρ : Model.Roles E pre} {ps : List Lean.Name} {hnd : ps.Nodup}
    {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : Nat → Option (Var n)}
    {t : Model.Term} {e : Expr ζ ps.length n} (read : Model.Reads E R ρ ps hnd Ξ φ t e)
    {text : String} :
    TermHasString text t → ∀ sp ∈ stringLiteralHeads text, ∃ rc, ρ.coord sp = some rc := by
  induction read with
  | bound _ | free _ | sort _ | const _ _ | natLit _ => exact False.elim
  | strLit lit =>
    intro same
    cases same
    exact litS_coord lit
  | app _ _ f a | lam _ _ f a | pi _ _ f a =>
    intro h sp mem; exact h.elim (fun h => f h sp mem) (fun h => a h sp mem)
  | letE _ _ _ t v b =>
    intro h sp mem
    rcases h with h | h | h
    · exact t h sp mem
    · exact v h sp mem
    · exact b h sp mem
  | proj _ _ _ _ _ _ _ _ _ ih => exact ih

/-- Every string-literal support head actually observed by a `.strLit text` occurring in a row
`r ∈ P.rows` has a coordinate in `P.ρ`. -/
theorem row_stringCoord {P : Model.Pred} {r : Model.Row} {text : String}
    (row : r ∈ P.rows) (contains : RowHasString text r) :
    ∀ sp ∈ stringLiteralHeads text, ∃ rc, P.ρ.coord sp = some rc := by
  obtain ⟨_, _, _, _, _, ty, _, _, _, defn, _, _, recur, _⟩ := P.denotes.reads r row
  rcases contains with tyStr | kindStr
  · exact reads_stringCoord ty tyStr
  · cases kind : r.kind with
    | definition val hints =>
      simp only [kind] at kindStr
      obtain ⟨hu, hp⟩ := P.denotes.safe r row
      obtain ⟨_, read, _⟩ := defn val hints kind hu hp
      exact reads_stringCoord read kindStr
    | recursor np ni nm nmin rules k ind =>
      simp only [kind] at kindStr
      obtain ⟨rule, mem, termStr⟩ := kindStr
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, reads⟩ := recur np ni nm nmin rules k ind kind
      obtain ⟨_, _, _, _, read, _⟩ := reads rule mem
      exact reads_stringCoord read termStr
    | _ => simp only [kind] at kindStr

/-- Static coupling between a physical world `W` (possibly holding extra post-`idx` or flagged rows),
its spelling context `g`, its injective `decodeName`, and the logical cone `C ⊆ Model.logical before`. -/
structure PhysWorldCoupled (W : Layered.Nbe.World) (g : GenContextC)
    (decodeName : U32 → Option Model.Name) (C : List Model.Row) : Prop where
  decodeInj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂
  coneSafe : ∀ r ∈ C, r.unsafeFlag = false ∧ r.partialFlag = false
  coneRow : ∀ h r, r ∈ C → decodeName h = some r.name →
    ∃ d, W.decl h = some d ∧ PhysRowCoupled (nodesOfWorld W) (srcLevelsOfWorld W) decodeName d r
  coneNoFree : ∀ h r d, r ∈ C → decodeName h = some r.name → W.decl h = some d →
    NoFree W.node d.ty ∧
    (∀ val hints, d.kind = .Definition val hints → NoFree W.node val) ∧
    (∀ np ni nm nmin rules k ind r', d.kind = .Recursor np ni nm nmin rules k ind →
      r' ∈ rules.val → NoFree W.node r'.rhs)
  knownMatch : GenKnownMatch W g
  spellingsDecode : ∀ sp ∈ fixedSpellings, ∀ h, g.resolve sp = some h → decodeName h = some sp
  spellingsInCone : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames → ∀ h d, g.resolve sp = some h →
    W.decl h = some d → d.Safe → ∃ r ∈ C, r.name = sp
  levelsAgree : ∀ l u, W.level l = some u → RawUnivEval (srcLevelsOfWorld W) l u
  /-- R2: `Nat`/`Bool` builtins that are both resolved in `W.known` and declared in `W.decl` are
  safe (`builtins.rs:75-77`, matching `EnvOK.reservedSafe`; an input may intern `"Nat"` without
  declaring it). -/
  knownReservedSafe :
    (∀ n d, W.known.nat = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.nat_zero = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.nat_succ = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.bool_true = some n → W.decl n = some d → d.Safe) ∧
    (∀ n d, W.known.bool_false = some n → W.decl n = some d → d.Safe)
  /-- Reserved package coherence: when `Nat` (resp. `Bool`) is safely resolved in `g`, its
  constructors `Nat.zero`/`Nat.succ` (resp. `Bool.true`/`Bool.false`) are safely resolved too. -/
  natCtorsResolved : ∀ n d, g.resolve `Nat = some n → W.decl n = some d → d.Safe →
    (∃ hZ dZ, g.resolve `Nat.zero = some hZ ∧ W.decl hZ = some dZ ∧ dZ.Safe) ∧
    (∃ hS dS, g.resolve `Nat.succ = some hS ∧ W.decl hS = some dS ∧ dS.Safe)
  boolCtorsResolved : ∀ n d, g.resolve `Bool = some n → W.decl n = some d → d.Safe →
    (∃ hT dT, g.resolve `Bool.true = some hT ∧ W.decl hT = some dT ∧ dT.Safe) ∧
    (∃ hF dF, g.resolve `Bool.false = some hF ∧ W.decl hF = some dF ∧ dF.Safe)
  /-- Every universe level in a row of `C` uses only the row's parameters (`check_universe_scope`
  at install, `parse.rs:1793-1797`; generated block rows, `Model/Inductive/Generate.lean:346-350`). -/
  coneLevelsScoped : ∀ r ∈ C, r.type.LevelsIn r.params ∧
    (∀ v hs, r.kind = .definition v hs → v.LevelsIn r.params) ∧
    (∀ np ni nm nmin rules k ind, r.kind = .recursor np ni nm nmin rules k ind →
      ∀ rl ∈ rules, rl.rhs.LevelsIn r.params)
  /-- Any `.natLit` (resp. `.strLit`) occurring in a row of `C` has its literal support safely
  resolved in `g` and kept in `C` (discharged at install time by `literal_dependencies` and
  `canonical_string_package`, with `sp` carrying the resolved safe `spelledNames`). -/
  natLitInCone : (∃ r ∈ C, RowHasNatTree r) → NatLitInCone W g C decodeName
  strLitInCone : ∀ text, (∃ r ∈ C, RowHasString text r) → StrLitHeadsInCone W g C decodeName text

private theorem node_eq_of {nodes : Nat → Option expr_ast.Node} {e : U32} {a b : expr_ast.Node}
    (h : nodes e.val = some a) (h' : (fun x : U32 => nodes x.val) e = some b) : a = b :=
  Option.some.inj (h.symm.trans h')

/-- Any `CTermNames` of a physical term matching `t : Model.Term` decodes to a name in `t.mentions`. -/
theorem ctermNames_in_mentions {nodes : Nat → Option expr_ast.Node}
    {srcLevels : Nat → Option level_ast.Univ} {decodeName : U32 → Option Model.Name}
    {e c : U32} {t : Model.Term}
    (ht : PhysTermTree nodes srcLevels decodeName e t)
    (hc : CTermNames (fun x => nodes x.val) e c) :
    ∃ nm, decodeName c = some nm ∧ nm ∈ t.mentions := by
  induction ht generalizing c with
  | bound h | free h | natLit h | strLit h =>
    cases hc <;> exact absurd (node_eq_of h ‹_›) (by simp)
  | sort h _ =>
    cases hc <;> exact absurd (node_eq_of h ‹_›) (by simp)
  | const h hdec _ =>
    cases hc with
    | const h' =>
      cases node_eq_of h h'
      exact ⟨_, hdec, by simp [Model.Term.mentions]⟩
    | _ => exact absurd (node_eq_of h ‹_›) (by simp)
  | app h _ _ ihf iha =>
    cases hc with
    | appL h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := ihf hs
                    exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | appR h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := iha hs
                    exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | _ => exact absurd (node_eq_of h ‹_›) (by simp)
  | lam h _ _ ihd ihb =>
    cases hc with
    | lamDom h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := ihd hs
                      exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | lamBody h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := ihb hs
                       exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | _ => exact absurd (node_eq_of h ‹_›) (by simp)
  | pi h _ _ ihd ihb =>
    cases hc with
    | piDom h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := ihd hs
                     exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | piBody h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := ihb hs
                      exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | _ => exact absurd (node_eq_of h ‹_›) (by simp)
  | letE h _ _ _ iht ihv ihb =>
    cases hc with
    | letTy h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := iht hs
                     exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | letVal h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := ihv hs
                      exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | letBody h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := ihb hs
                       exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | _ => exact absurd (node_eq_of h ‹_›) (by simp)
  | proj h hdec _ ihs =>
    cases hc with
    | projOwner h' =>
      cases node_eq_of h h'
      exact ⟨_, hdec, by simp [Model.Term.mentions]⟩
    | projRecv h' hs => cases node_eq_of h h'; obtain ⟨nm, hd, hm⟩ := ihs hs
                        exact ⟨nm, hd, by simp [Model.Term.mentions, hm]⟩
    | _ => exact absurd (node_eq_of h ‹_›) (by simp)

/-- Augmenting a keep-mask with undeclared names does not change `restrictWorld`. -/
theorem restrictWorld_keep_or_isNone (W : Layered.Nbe.World) (keep : U32 → Bool) :
    restrictWorld W (fun n => keep n || (W.decl n).isNone) = restrictWorld W keep := by
  unfold restrictWorld
  congr 1
  funext n
  cases h : W.decl n <;> simp [h]

/-- `KeepClosed` is preserved when undeclared names are added to `keep`. -/
theorem KeepClosed.or_isNone {W : Layered.Nbe.World} {keep : U32 → Bool}
    (h : KeepClosed W keep) :
    KeepClosed W (fun n => keep n || (W.decl n).isNone) := by
  have hk : ∀ n d, (keep n || (W.decl n).isNone) = true → W.decl n = some d → keep n = true := by
    intro n d h' hd
    rw [hd] at h'
    simpa using h'
  have hsk : ∀ hstr : StringKnownKept W keep,
      StringKnownKept W (fun n => keep n || (W.decl n).isNone) := fun hs =>
    ⟨fun n hn => by simp [hs.1 n hn], fun n hn => by simp [hs.2.1 n hn],
     fun n hn => by simp [hs.2.2.1 n hn], fun n hn => by simp [hs.2.2.2.1 n hn],
     fun n hn => by simp [hs.2.2.2.2.1 n hn], fun n hn => by simp [hs.2.2.2.2.2.1 n hn],
     fun n hn => by simp [hs.2.2.2.2.2.2 n hn]⟩
  refine ⟨fun n d m hkn hd hedge => by simp [h.rowClosed n d m (hk n d hkn hd) hd hedge],
    fun n d hkn hd => h.declSafe n d (hk n d hkn hd) hd,
    fun n d hkn hd => h.declNoFree n d (hk n d hkn hd) hd,
    fun n d hkn hd =>
      let hsc := h.declStrClean n d (hk n d hkn hd) hd
      ⟨fun hs => hsk (hsc.1 hs),
       fun val hints hkd hs => hsk (hsc.2.1 val hints hkd hs),
       fun np ni nm nmin rules k ind r hkd hr hs => hsk (hsc.2.2 np ni nm nmin rules k ind r hkd hr hs)⟩⟩

/-- `KnownKept W (fun n => keepOfCone C decodeName n || (W.decl n).isNone)` follows directly from
`PhysWorldCoupled` (undeclared builtin slots stay `none` in `restrictWorld`, and declared ones are
safe by `knownReservedSafe` hence in `C`). -/
theorem knownKept_of_coupled {W : Layered.Nbe.World} {g : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C) :
    KnownKept W (fun n => keepOfCone C decodeName n || (W.decl n).isNone) := by
  have helper : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames → ∀ n, g.resolve sp = some n →
      (∀ d, W.decl n = some d → d.Safe) →
      (keepOfCone C decodeName n || (W.decl n).isNone) = true := by
    intro sp hsp hfix n hres hsafe
    cases hd : W.decl n with
    | none => simp
    | some d =>
      simp only [Option.isNone_some, Bool.or_false, keepOfCone_eq_true_iff]
      obtain ⟨r, hrC, hrn⟩ := hc.spellingsInCone sp hsp hfix n d hres hd (hsafe d hd)
      exact ⟨r, hrC, hrn ▸ hc.spellingsDecode sp hsp n hres⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn; exact helper `Nat (by decide) (by decide) n (hc.knownMatch.nat ▸ hn) (fun d hd => hc.knownReservedSafe.1 n d hn hd)
  · intro n hn; exact helper `Nat.zero (by decide) (by decide) n (hc.knownMatch.nat_zero ▸ hn) (fun d hd => hc.knownReservedSafe.2.1 n d hn hd)
  · intro n hn; exact helper `Nat.succ (by decide) (by decide) n (hc.knownMatch.nat_succ ▸ hn) (fun d hd => hc.knownReservedSafe.2.2.1 n d hn hd)
  · intro n hn; exact helper `Bool.true (by decide) (by decide) n (hc.knownMatch.bool_true ▸ hn) (fun d hd => hc.knownReservedSafe.2.2.2.1 n d hn hd)
  · intro n hn; exact helper `Bool.false (by decide) (by decide) n (hc.knownMatch.bool_false ▸ hn) (fun d hd => hc.knownReservedSafe.2.2.2.2 n d hn hd)

/-- Close a keep predicate whose kept declarations come from the cone and which keeps every
cone handle. Undeclared handles may also be kept. -/
theorem keepClosed_of_coneRefsClosed_of_keep {W : Layered.Nbe.World} {g : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row} {keep : U32 → Bool}
    (hc : PhysWorldCoupled W g decodeName C) (hclosed : ConeRefsClosed C)
    (hkeep : ∀ n, keepOfCone C decodeName n = true → keep n = true)
    (hrows : ∀ n d, keep n = true → W.decl n = some d → keepOfCone C decodeName n = true)
    (hstrC : ∀ h r d, r ∈ C → decodeName h = some r.name → W.decl h = some d →
      (Layered.Check.CTermHasStr W.node d.ty ∨
       (∃ val hints, d.kind = .Definition val hints ∧ Layered.Check.CTermHasStr W.node val) ∨
       (∃ np ni nm nmin rules k ind rl, d.kind = .Recursor np ni nm nmin rules k ind ∧
         rl ∈ rules.val ∧ Layered.Check.CTermHasStr W.node rl.rhs)) →
      StringKnownKept W keep) :
    KeepClosed W keep := by
  have hnodes : (fun x : U32 => nodesOfWorld W x.val) = W.node := funext (nodesOfWorld_u32 W)
  have names : ∀ {e c : U32} {t : Model.Term},
      PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t → CTermNames W.node e c →
      ∃ nm, decodeName c = some nm ∧ nm ∈ t.mentions :=
    fun ht hc' => ctermNames_in_mentions
      ht (hnodes ▸ hc')
  have row : ∀ n d, keep n = true → W.decl n = some d →
      ∃ r ∈ C, decodeName n = some r.name ∧
        PhysRowCoupled (nodesOfWorld W) (srcLevelsOfWorld W) decodeName d r := by
    intro n d hk hd
    obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp (hrows n d hk hd)
    obtain ⟨d', hd', hcp⟩ := hc.coneRow n r hrC hdec
    rw [hd] at hd'
    cases hd'
    exact ⟨r, hrC, hdec, hcp⟩
  have keepOf : ∀ r ∈ C, ∀ m nm, decodeName m = some nm → nm ∈ r.refs →
      keep m = true := by
    intro r hrC m nm hm hnm
    obtain ⟨r', hr'C, hr'n⟩ := hclosed r hrC nm hnm
    exact hkeep m (keepOfCone_eq_true_iff.mpr ⟨r', hr'C, hr'n ▸ hm⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d m hk hd he
    obtain ⟨r, hrC, -, hcp⟩ := row n d hk hd
    cases he with
    | ty hd' hc' =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨nm, hm, hmem⟩ := names hcp.ty hc'
      exact keepOf r hrC m nm hm (List.mem_append_left _ hmem)
    | defVal hd' _ hk' hc' =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨vT, hT, hrk, hvt⟩ := hcp.kindDef _ _ hk'
      obtain ⟨nm, hm, hmem⟩ := names hvt hc'
      refine keepOf r hrC m nm hm (List.mem_append_right _ ?_)
      rw [hrk]
      exact hmem
    | recRuleCtor hd' hk' hr =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨rulesM, indN, hrk, -, hrules⟩ := hcp.kindRec _ _ _ _ _ _ _ hk'
      obtain ⟨rm, hrm, hctor, -, -⟩ := List.Forall₂.mem_left hrules hr
      refine keepOf r hrC _ _ hctor (List.mem_append_right _ ?_)
      rw [hrk]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨rm, hrm, List.mem_cons_self ..⟩)
    | recRuleRhs hd' hk' hr hc' =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨rulesM, indN, hrk, -, hrules⟩ := hcp.kindRec _ _ _ _ _ _ _ hk'
      obtain ⟨rm, hrm, -, -, hrhs⟩ := List.Forall₂.mem_left hrules hr
      obtain ⟨nm, hm, hmem⟩ := names hrhs hc'
      refine keepOf r hrC _ _ hm (List.mem_append_right _ ?_)
      rw [hrk]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨rm, hrm, List.mem_cons_of_mem _ hmem⟩)
    | ctorInduct hd' hk' =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨indN, hrk, hind⟩ := hcp.kindCtor _ _ _ hk'
      refine keepOf r hrC _ _ hind (List.mem_append_right _ ?_)
      rw [hrk]
      exact List.mem_singleton_self _
    | recInduct hd' hk' =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨rulesM, indN, hrk, hind, -⟩ := hcp.kindRec _ _ _ _ _ _ _ hk'
      refine keepOf r hrC _ _ hind (List.mem_append_right _ ?_)
      rw [hrk]
      exact List.mem_cons_self ..
    | indCtor hd' hk' hcm =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨ctorsN, allN, resU, idxU, hrk, hctors, -, -, -⟩ := hcp.kindFormer _ _ _ _ _ _ _ _ _ hk'
      obtain ⟨nm, hnm, hdecc⟩ := List.Forall₂.mem_left hctors hcm
      refine keepOf r hrC _ _ hdecc (List.mem_append_right _ ?_)
      rw [hrk]
      exact List.mem_append_left _ hnm
    | indAll hd' hk' hcm =>
      rw [hd] at hd'
      cases hd'
      obtain ⟨ctorsN, allN, resU, idxU, hrk, -, hall, -, -⟩ := hcp.kindFormer _ _ _ _ _ _ _ _ _ hk'
      obtain ⟨nm, hnm, hdecc⟩ := List.Forall₂.mem_left hall hcm
      refine keepOf r hrC _ _ hdecc (List.mem_append_right _ ?_)
      rw [hrk]
      exact List.mem_append_right _ hnm
  · intro n d hk hd
    obtain ⟨r, hrC, -, hcp⟩ := row n d hk hd
    obtain ⟨hu, hp⟩ := hc.coneSafe r hrC
    exact ⟨hcp.unsafeEq.trans hu, hcp.partialEq.trans hp⟩
  · intro n d hk hd
    obtain ⟨r, hrC, hdec, -⟩ := row n d hk hd
    exact hc.coneNoFree n r d hrC hdec hd
  · intro n d hk hd
    obtain ⟨r, hrC, hdec, -⟩ := row n d hk hd
    have hs := hstrC n r d hrC hdec hd
    exact ⟨fun h => hs (.inl h), fun val hints hk' h => hs (.inr (.inl ⟨val, hints, hk', h⟩)),
      fun np ni nm nmin rules k ind rl hk' hr h =>
        hs (.inr (.inr ⟨np, ni, nm, nmin, rules, k, ind, rl, hk', hr, h⟩))⟩

/-- Under `ConeRefsClosed C`, `keepOfCone C decodeName` satisfies `KeepClosed W` (all cone rows
are safe, closed under `CRowEdge`, free-variable-free, and string-builtin-clean). -/
theorem keepClosed_of_coneRefsClosed {W : Layered.Nbe.World} {g : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C) (hclosed : ConeRefsClosed C)
    (hstrC : ∀ h r d, r ∈ C → decodeName h = some r.name → W.decl h = some d →
      (Layered.Check.CTermHasStr W.node d.ty ∨
       (∃ val hints, d.kind = .Definition val hints ∧ Layered.Check.CTermHasStr W.node val) ∨
       (∃ np ni nm nmin rules k ind rl, d.kind = .Recursor np ni nm nmin rules k ind ∧
         rl ∈ rules.val ∧ Layered.Check.CTermHasStr W.node rl.rhs)) →
      StringKnownKept W (keepOfCone C decodeName)) :
    KeepClosed W (keepOfCone C decodeName) :=
  keepClosed_of_coneRefsClosed_of_keep hc hclosed (fun _ h => h) (fun _ _ h _ => h) hstrC

/-! ### 3. `predBindingTable` and `predLogicalWorld` (0-sorry constructions!) -/

/-- Canonical `Occurrence` encoding of a physical declaration handle `h : U32`. -/
def handleOcc (h : U32) : Occurrence := ⟨0, h.val, 0⟩

/-- `Leap.EndStatement.BindingTable` constructed from a host `(P : Model.Pred, ν : Model.Renaming)`
hosting cone `C` under injective `decodeName` (0 sorry!). -/
noncomputable def predBindingTable (P : Model.Pred) (ν : Model.Renaming)
    (g : GenContextC) (decodeName : U32 → Option Model.Name) (C : List Model.Row)
    (hdecodeInj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂) :
    BindingTable P.E P.pre where
  resolve h :=
    if keepOfCone C decodeName h then some (handleOcc h) else none
  coord occ :=
    open Classical in
    if h : occ.epoch = 0 ∧ occ.rowInBlock = 0 ∧
        ∃ (hId : U32) (r : Model.Row), hId.val = occ.eventIdx ∧ r ∈ C ∧ decodeName hId = some r.name
    then P.ρ.coord (ν.f h.2.2.choose_spec.choose.name)
    else none
  indDecor := P.ρ.indDecor
  coordInj := by
    classical
    intro o₁ o₂ rc h₁ h₂
    split at h₁ <;> [rename_i p₁; exact nomatch h₁]
    split at h₂ <;> [rename_i p₂; exact nomatch h₂]
    have heqName : ν.f p₁.2.2.choose_spec.choose.name = ν.f p₂.2.2.choose_spec.choose.name :=
      P.ρ.coordInj _ _ rc h₁ h₂
    have hrName : p₁.2.2.choose_spec.choose.name = p₂.2.2.choose_spec.choose.name :=
      ν.inj heqName
    have hh1 := p₁.2.2.choose_spec.choose_spec
    have hh2 := p₂.2.2.choose_spec.choose_spec
    have hhEq : p₁.2.2.choose = p₂.2.2.choose :=
      hdecodeInj _ _ _ hh1.2.2 (hrName ▸ hh2.2.2)
    have hidx : o₁.eventIdx = o₂.eventIdx :=
      hh1.1.symm.trans ((congrArg (fun x : U32 => x.val) hhEq).trans hh2.1)
    cases o₁; cases o₂
    simp only [Occurrence.mk.injEq]
    exact ⟨p₁.1.trans p₂.1.symm, hidx, p₁.2.1.trans p₂.2.1.symm⟩
  seedPriv := by
    classical
    intro o rc h
    split at h <;> [exact P.ρ.seedPriv _ rc h; exact nomatch h]
  support sp :=
    match g.resolve sp with
    | some h => if keepOfCone C decodeName h then some (handleOcc h) else none
    | none => none

/-- `LogicalWorld` built from `(P, ν, C)` over `W`'s frozen node/source-level tables (0 sorry!). -/
noncomputable def predLogicalWorld (P : Model.Pred) (ν : Model.Renaming)
    (W : Layered.Nbe.World) (g : GenContextC)
    (decodeName : U32 → Option Model.Name) (C : List Model.Row)
    (hdecodeInj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂)
    (ps : List U32) (hnd : ps.Nodup) (u p : Bool) : LogicalWorld where
  ζ := P.ζ
  E := P.E
  hE := P.wf
  pre := P.pre
  B := predBindingTable P ν g decodeName C hdecodeInj
  nodes := nodesOfWorld W
  srcLevels := srcLevelsOfWorld W
  ps := ps
  hnodup := hnd
  unsafe_ := u
  partial_ := p

/-- `predBindingTable.coord` at `handleOcc h` for `r ∈ C` equals `P.ρ.coord (ν.f r.name)` (0 sorry!). -/
theorem predBindingTable_coord_eq {P : Model.Pred} {ν : Model.Renaming} {g : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {hdecodeInj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂}
    {h : U32} {r : Model.Row} (hr : r ∈ C) (hd : decodeName h = some r.name) :
    (predBindingTable P ν g decodeName C hdecodeInj).coord (handleOcc h) = P.ρ.coord (ν.f r.name) := by
  classical
  have hex : (handleOcc h).epoch = 0 ∧ (handleOcc h).rowInBlock = 0 ∧
      ∃ (hId : U32) (r₀ : Model.Row), hId.val = (handleOcc h).eventIdx ∧ r₀ ∈ C ∧ decodeName hId = some r₀.name :=
    ⟨rfl, rfl, h, r, rfl, hr, hd⟩
  dsimp only [predBindingTable]
  split
  · rename_i hcond
    have hspec := hcond.2.2.choose_spec.choose_spec
    have hEq : hcond.2.2.choose = h := by
      have hv : hcond.2.2.choose.val = h.val := hspec.1
      cases hc₁ : hcond.2.2.choose with
      | mk bv₁ =>
        cases h with
        | mk bv₂ =>
          rw [hc₁] at hv
          congr 1; exact BitVec.eq_of_toNat_eq hv
    have h1 : decodeName h = some hcond.2.2.choose_spec.choose.name :=
      (congrArg decodeName hEq).symm.trans hspec.2.2
    have hnm : hcond.2.2.choose_spec.choose.name = r.name :=
      Option.some.inj (h1.symm.trans hd)
    rw [hnm]
  · rename_i hneg
    exact absurd hex hneg

/-- `denoteCoord` under `predBindingTable` is definitionally `P.ρ.denote` (0 sorry!). -/
theorem predBindingTable_denoteCoord_eq {P : Model.Pred} {ν : Model.Renaming} {g : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {hdecodeInj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂}
    {ℓ : Nat} (rc : RoleCoord (ζ := P.ζ)) (us : List (Level ℓ)) :
    denoteCoord P.E (predBindingTable P ν g decodeName C hdecodeInj) rc us = P.ρ.denote rc us := by
  cases rc <;> rfl

/-- `litC` under `predBindingTable` for any safe fixed spelling `sp ∈ fixedSpellings` in `Model.fixedNames`
equals `P.ρ.head sp us` (0 sorry!). -/
theorem predBindingTable_litC_eq {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C)
    {sp : Lean.Name} (hsp : sp ∈ fixedSpellings) (hfix : sp ∈ Model.fixedNames)
    {h : U32} {d : DeclInfo} (hres : g.resolve sp = some h)
    (hdecl : W.decl h = some d) (hsafe : d.Safe) {ℓ : Nat} (us : List (Level ℓ)) :
    litC P.E (predBindingTable P ν g decodeName C hc.decodeInj) sp us = P.ρ.head sp us := by
  obtain ⟨r, hrC, hrn⟩ := hc.spellingsInCone sp hsp hfix h d hres hdecl hsafe
  have hdec : decodeName h = some r.name := hrn ▸ hc.spellingsDecode sp hsp h hres
  have hkeep : keepOfCone C decodeName h = true := keepOfCone_eq_true_iff.mpr ⟨r, hrC, hdec⟩
  have hsup : (predBindingTable P ν g decodeName C hc.decodeInj).support sp = some (handleOcc h) := by
    simp [predBindingTable, hres, hkeep]
  have hco := predBindingTable_coord_eq (P := P) (ν := ν) (g := g) (hdecodeInj := hc.decodeInj) hrC hdec
  unfold litC Model.Roles.head
  rw [hsup]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hco, hrn, ν.fixed sp hfix]
  cases P.ρ.coord sp with
  | none => rfl
  | some rc => exact predBindingTable_denoteCoord_eq rc us

/-- `litN` under `predBindingTable` matches Peano iteration over `P.ρ.head `Nat.zero` / `Nat.succ` (0 sorry!). -/
theorem predBindingTable_litN_eq {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C)
    {hZ hS : U32} {dZ dS : DeclInfo}
    (hresZ : g.resolve `Nat.zero = some hZ) (hdeclZ : W.decl hZ = some dZ) (hsafeZ : dZ.Safe)
    (hresS : g.resolve `Nat.succ = some hS) (hdeclS : W.decl hS = some dS) (hsafeS : dS.Safe)
    {zT sT : Expr P.ζ 0 0}
    (hz : P.ρ.head `Nat.zero List.nil = some zT)
    (hs : P.ρ.head `Nat.succ List.nil = some sT) :
    ∀ k : Nat, litN P.E (predBindingTable P ν g decodeName C hc.decodeInj) k =
      some (Nat.rec zT (fun _ acc => .app sT acc) k) := by
  have hZ := predBindingTable_litC_eq (P := P) (ν := ν) hc (by decide) (by decide) hresZ hdeclZ hsafeZ (List.nil : List (Level 0))
  have hS := predBindingTable_litC_eq (P := P) (ν := ν) hc (by decide) (by decide) hresS hdeclS hsafeS (List.nil : List (Level 0))
  intro k
  induction k with
  | zero => simp [litN, hZ, hz]
  | succ k ih => simp [litN, hS, hs, ih]

/-! ### 4. Tree-to-DAG reading equivalences & native soundness adapter -/

private theorem lv_eq' {lv : U32 → Option level_ast.Univ} {e : U32} {a b : level_ast.Univ}
    (h : lv e = some a) (h' : lv e = some b) : a = b :=
  Option.some.inj (h.symm.trans h')

/-- A physical level using only `psH` decodes to a model level whose parameters are in `psN`. -/
theorem physLevel_paramsIn {W : Layered.Nbe.World} {decodeName : U32 → Option Model.Name}
    {psH : List U32} {psN : List Model.Name}
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN) :
    ∀ {l : U32} {u : Model.ULevel}, PhysLevelTree (srcLevelsOfWorld W) decodeName l u →
      W.LevelUsesOnly l psH → u.ParamsIn psN := by
  intro l u hl hu
  induction hl with
  | zero _ => trivial
  | succ h _ ih =>
    rw [srcLevelsOfWorld_u32] at h
    cases hu with
    | succ h' hu' => cases lv_eq' h h'; exact ih hu'
    | _ => exact absurd (lv_eq' h ‹_›) (by simp)
  | max h _ _ iha ihb =>
    rw [srcLevelsOfWorld_u32] at h
    cases hu with
    | max h' ha hb => cases lv_eq' h h'; exact ⟨iha ha, ihb hb⟩
    | _ => exact absurd (lv_eq' h ‹_›) (by simp)
  | imax h _ _ iha ihb =>
    rw [srcLevelsOfWorld_u32] at h
    cases hu with
    | imax h' ha hb => cases lv_eq' h h'; exact ⟨iha ha, ihb hb⟩
    | _ => exact absurd (lv_eq' h ‹_›) (by simp)
  | param h hdec =>
    rw [srcLevelsOfWorld_u32] at h
    cases hu with
    | param h' hp =>
      cases lv_eq' h h'
      obtain ⟨nm', hnm', hd'⟩ := List.Forall₂.mem_left hps hp
      rw [hdec] at hd'
      cases hd'
      exact hnm'
    | _ => exact absurd (lv_eq' h ‹_›) (by simp)

/-- A physical term whose levels use only `psH` decodes to a model term whose levels use only the
decoded `psN`. -/
theorem physTermTree_levelsIn {W : Layered.Nbe.World} {decodeName : U32 → Option Model.Name}
    {psH : List U32} {psN : List Model.Name} {e : U32} {t : Model.Term}
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t)
    (hlv : Layered.Check.TermLevelsIn W psH e) :
    t.LevelsIn psN := by
  induction ht with
  | bound _ | free _ | natLit _ | strLit _ => trivial
  | sort h hl =>
    rw [nodesOfWorld_u32] at h
    cases hlv with
    | sort h' hu => cases nd_eq h h'; exact physLevel_paramsIn hps hl hu
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | const h _ hls =>
    rw [nodesOfWorld_u32] at h
    cases hlv with
    | const h' hus =>
      cases nd_eq h h'
      intro l hl
      obtain ⟨x, hx, hxl⟩ := List.Forall₂.mem_right hls _ hl
      exact physLevel_paramsIn hps hxl (hus x hx)
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | app h _ _ ihf iha =>
    rw [nodesOfWorld_u32] at h
    cases hlv with
    | app h' hf ha => cases nd_eq h h'; exact ⟨ihf hf, iha ha⟩
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | lam h _ _ ihd ihb =>
    rw [nodesOfWorld_u32] at h
    cases hlv with
    | lam h' hd hb => cases nd_eq h h'; exact ⟨ihd hd, ihb hb⟩
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | pi h _ _ ihd ihb =>
    rw [nodesOfWorld_u32] at h
    cases hlv with
    | pi h' hd hb => cases nd_eq h h'; exact ⟨ihd hd, ihb hb⟩
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | letE h _ _ _ iht ihv ihb =>
    rw [nodesOfWorld_u32] at h
    cases hlv with
    | letE h' ht hv hb => cases nd_eq h h'; exact ⟨iht ht, ihv hv, ihb hb⟩
    | _ => exact absurd (nd_eq h ‹_›) (by simp)
  | proj h _ _ ihs =>
    rw [nodesOfWorld_u32] at h
    cases hlv with
    | proj h' hs => cases nd_eq h h'; exact ihs hs
    | _ => exact absurd (nd_eq h ‹_›) (by simp)


/-! #### Level count casts -/

theorem ulv_zero {ps : List Model.Name} {a : Nat} (h : a = ps.length) :
    Model.ULevel.Denotes ps .zero (h ▸ (⟦RawLevel.zero⟧ : Level a)) := by
  subst h; exact .zero

theorem ulv_succ {ps : List Model.Name} {a : Nat} (h : a = ps.length) {l : Model.ULevel}
    {r : RawLevel a} (hd : Model.ULevel.Denotes ps l (h ▸ (⟦r⟧ : Level a))) :
    Model.ULevel.Denotes ps (.succ l) (h ▸ (⟦RawLevel.succ r⟧ : Level a)) := by
  subst h; exact .succ hd

theorem ulv_max {ps : List Model.Name} {a : Nat} (h : a = ps.length) {l₁ l₂ : Model.ULevel}
    {r₁ r₂ : RawLevel a} (hd₁ : Model.ULevel.Denotes ps l₁ (h ▸ (⟦r₁⟧ : Level a)))
    (hd₂ : Model.ULevel.Denotes ps l₂ (h ▸ (⟦r₂⟧ : Level a))) :
    Model.ULevel.Denotes ps (.max l₁ l₂) (h ▸ (⟦RawLevel.max r₁ r₂⟧ : Level a)) := by
  subst h; exact .max hd₁ hd₂

theorem ulv_imax {ps : List Model.Name} {a : Nat} (h : a = ps.length) {l₁ l₂ : Model.ULevel}
    {r₁ r₂ : RawLevel a} (hd₁ : Model.ULevel.Denotes ps l₁ (h ▸ (⟦r₁⟧ : Level a)))
    (hd₂ : Model.ULevel.Denotes ps l₂ (h ▸ (⟦r₂⟧ : Level a))) :
    Model.ULevel.Denotes ps (.imax l₁ l₂) (h ▸ (⟦RawLevel.imax r₁ r₂⟧ : Level a)) := by
  subst h; exact .imax hd₁ hd₂

theorem ulv_param {ps : List Model.Name} {a : Nat} (h : a = ps.length) (i : Fin a) :
    Model.ULevel.Denotes ps (.param ps[i.val]) (h ▸ (⟦RawLevel.param i⟧ : Level a)) := by
  subst h; exact .param i

private theorem lvl_eq_of {levels : Nat → Option level_ast.Univ} {l : U32} {a b : level_ast.Univ}
    (h : levels l.val = some a) (h' : levels l.val = some b) : a = b :=
  Option.some.inj (h.symm.trans h')

/-- A physical level tree with a raw reading reads, through `decodeName`, as the model level. -/
theorem physLevel_ulevel_denotes {srcLevels : Nat → Option level_ast.Univ}
    {decodeName : U32 → Option Model.Name} {psH : List U32} {psN : List Model.Name}
    {hndH : psH.Nodup} (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN) :
    ∀ {l : U32} {u : Model.ULevel} {r : RawLevel psH.length},
      PhysLevelTree srcLevels decodeName l u → Leap.EndStatement.RawUnivDenotes srcLevels psH hndH l r →
      Model.ULevel.Denotes psN u (hps.length_eq ▸ (⟦r⟧ : Level psH.length)) := by
  intro l u r hl hr
  induction hl generalizing r with
  | zero h =>
    cases hr with
    | zero _ => exact ulv_zero hps.length_eq
    | _ => exact absurd (lvl_eq_of h ‹_›) (by simp)
  | succ h _ ih =>
    cases hr with
    | succ h' hr' => cases lvl_eq_of h h'; exact ulv_succ hps.length_eq (ih hr')
    | _ => exact absurd (lvl_eq_of h ‹_›) (by simp)
  | max h _ _ iha ihb =>
    cases hr with
    | max h' ha hb => cases lvl_eq_of h h'; exact ulv_max hps.length_eq (iha ha) (ihb hb)
    | _ => exact absurd (lvl_eq_of h ‹_›) (by simp)
  | imax h _ _ iha ihb =>
    cases hr with
    | imax h' ha hb => cases lvl_eq_of h h'; exact ulv_imax hps.length_eq (iha ha) (ihb hb)
    | _ => exact absurd (lvl_eq_of h ‹_›) (by simp)
  | param h hdec =>
    cases hr with
    | param h' hi =>
      rename_i i
      cases lvl_eq_of h h'
      have hget := List.Forall₂.getElem hps i.val i.isLt (hps.length_eq ▸ i.isLt)
      have hnm := Option.some.inj (hdec.symm.trans (hi ▸ hget))
      rw [hnm]
      exact ulv_param hps.length_eq i
    | _ => exact absurd (lvl_eq_of h ‹_›) (by simp)

/-- A structural level reading is a semantic one. -/
theorem denotes_lvlDenotes {ps : List Model.Name} {u : Model.ULevel} {lv : Level ps.length}
    (h : Model.ULevel.Denotes ps u lv) : Model.LvlDenotes ps u lv := by
  intro ν φ hφ
  induction h with
  | zero => rfl
  | succ _ ih => simp [Model.ULevel.eval, ih]
  | max _ _ iha ihb => simp [Model.ULevel.eval, iha, ihb]
  | imax _ _ iha ihb => simp [Model.ULevel.eval, iha, ihb, Nat.imax]
  | param i => simp only [Model.ULevel.eval]; exact hφ i

/-- A level tree whose parameters are among `psN` has a raw reading over `psH`. -/
theorem raw_of_physLevel {srcLevels : Nat → Option level_ast.Univ}
    {decodeName : U32 → Option Model.Name} {psH : List U32} {psN : List Model.Name}
    {hndH : psH.Nodup}
    (hinj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂)
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN) :
    ∀ {l : U32} {u : Model.ULevel}, PhysLevelTree srcLevels decodeName l u → u.ParamsIn psN →
      ∃ r, Leap.EndStatement.RawUnivDenotes srcLevels psH hndH l r := by
  intro l u hl hu
  induction hl with
  | zero h => exact ⟨_, .zero h⟩
  | succ h _ ih => obtain ⟨r, hr⟩ := ih hu; exact ⟨_, .succ h hr⟩
  | max h _ _ iha ihb =>
    obtain ⟨r₁, hr₁⟩ := iha hu.1; obtain ⟨r₂, hr₂⟩ := ihb hu.2; exact ⟨_, .max h hr₁ hr₂⟩
  | imax h _ _ iha ihb =>
    obtain ⟨r₁, hr₁⟩ := iha hu.1; obtain ⟨r₂, hr₂⟩ := ihb hu.2; exact ⟨_, .imax h hr₁ hr₂⟩
  | param h hdec =>
    obtain ⟨i, hi, hnm⟩ := List.getElem_of_mem (show _ ∈ psN from hu)
    have hiH : i < psH.length := hps.length_eq ▸ hi
    have hget := List.Forall₂.getElem hps i hiH hi
    rw [hnm] at hget
    exact ⟨.param ⟨i, hiH⟩, .param h (hinj _ _ _ hget hdec)⟩

theorem level_cast_inj {a b : Nat} (h : a = b) {x y : Level a}
    (hxy : (h ▸ x : Level b) = h ▸ y) : x = y := by
  subst h; exact hxy

/-- Level reading equivalence: `PhysLevelTree` matches `Model.LvlDenotes` and `UnivDenotes` for a
level whose parameters are among `psN`. -/
theorem univDenotes_iff_lvlDenotes {srcLevels : Nat → Option level_ast.Univ}
    {decodeName : U32 → Option Model.Name}
    {psH : List U32} {psN : List Model.Name} {hndH : psH.Nodup} {hndN : psN.Nodup}
    {l : U32} {u : Model.ULevel} {lv : Level psH.length}
    (hinj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂)
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    (hl : PhysLevelTree srcLevels decodeName l u) (hu : u.ParamsIn psN) :
    UnivDenotes srcLevels psH hndH l lv ↔
      Model.LvlDenotes psN u (hps.length_eq ▸ lv) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact denotes_lvlDenotes (physLevel_ulevel_denotes hps hl hr)
  · intro hL
    obtain ⟨r, hr⟩ := raw_of_physLevel (hndH := hndH) hinj hps hl hu
    refine ⟨r, hr, ?_⟩
    have hR := denotes_lvlDenotes (physLevel_ulevel_denotes hps hl hr)
    apply level_cast_inj hps.length_eq
    apply Level.ext
    intro ν
    classical
    let φ : Model.Name → Nat := fun n =>
      if hx : ∃ i : Fin psN.length, psN[i] = n then ν hx.choose else 0
    have hφ : ∀ i : Fin psN.length, φ psN[i] = ν i := by
      intro i
      have hex : ∃ j : Fin psN.length, psN[j] = psN[i] := ⟨i, rfl⟩
      simp only [φ, dite_eq_left hex]
      congr 1
      exact Fin.ext ((List.Nodup.getElem_inj_iff hndN).mp hex.choose_spec)
    rw [← hL ν φ hφ, ← hR ν φ hφ]

/-- Pairwise level reading of a universe argument list. -/
theorem forall₂_levels {srcLevels : Nat → Option level_ast.Univ}
    {decodeName : U32 → Option Model.Name} {psH : List U32} {psN : List Model.Name}
    {hndH : psH.Nodup} (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN) :
    ∀ {xs : List U32} {us : List Model.ULevel} {ls : List (Level psH.length)},
      List.Forall₂ (PhysLevelTree srcLevels decodeName) xs us →
      List.Forall₂ (UnivDenotes srcLevels psH hndH) xs ls →
      List.Forall₂ (fun u (x : Level psH.length) => Model.ULevel.Denotes psN u (hps.length_eq ▸ x)) us ls
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => by
    obtain ⟨r, hr, rfl⟩ := h2
    exact .cons (physLevel_ulevel_denotes hps h1 hr) (forall₂_levels hps t1 t2)

/-! #### Literal expansions at fixed spellings -/

private theorem stage_denote {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ρ : Model.Roles E pre}
    (decor : ∀ {ι} (η : Head ζ (.inductive ι)), B.indDecor η = ρ.indDecor η)
    {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) :
    denoteCoord E B rc us = ρ.denote rc us := by
  cases rc <;> simp only [denoteCoord, Model.Roles.denote, decor]; rfl

private theorem litC_to_head {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ρ : Model.Roles E pre}
    (decor : ∀ {ι} (η : Head ζ (.inductive ι)), B.indDecor η = ρ.indDecor η)
    (support : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames → ∀ occ, B.support sp = some occ → B.coord occ = ρ.coord sp)
    {sp : Lean.Name} (hsp : sp ∈ fixedSpellings)
    (hfix : sp ∈ Model.fixedNames) {ℓ : Nat} {us : List (Level ℓ)} {x : Expr ζ ℓ 0}
    (h : litC E B sp us = some x) :
    ρ.head sp us = some x := by
  unfold litC at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨rc, ⟨occ, hsup, hco⟩, hden⟩ := h
  rw [support sp hsp hfix occ hsup] at hco
  rw [stage_denote decor] at hden
  simp [Model.Roles.head, hco, hden]

private theorem litN_to_rho {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ρ : Model.Roles E pre}
    (decor : ∀ {ι} (η : Head ζ (.inductive ι)), B.indDecor η = ρ.indDecor η)
    (support : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames → ∀ occ, B.support sp = some occ → B.coord occ = ρ.coord sp)
    {ℓ : Nat} :
    ∀ (k : Nat) {x : Expr ζ ℓ 0},
      litN E B k = some x → ρ.litN k = some x
  | 0, x, h => litC_to_head decor support (by decide) (by decide) h
  | k + 1, x, h => by
    simp only [litN, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨s, hs, n, hn, hx⟩ := h
    have hs' := litC_to_head decor support (by decide) (by decide) hs
    have hn' := litN_to_rho decor support k hn
    simp only [Model.Roles.litN, hs', hn', Option.bind_eq_bind, Option.bind_some]
    exact hx

private theorem litL_to_rho {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ρ : Model.Roles E pre}
    (decor : ∀ {ι} (η : Head ζ (.inductive ι)), B.indDecor η = ρ.indDecor η)
    (support : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames → ∀ occ, B.support sp = some occ → B.coord occ = ρ.coord sp)
    {ℓ : Nat} :
    ∀ (cs : List Char) {x : Expr ζ ℓ 0},
      litL E B cs = some x → ρ.litL cs = some x
  | [], x, h => by
    simp only [litL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, hx⟩ := h
    have ha' := litC_to_head decor support (by decide) (by decide) ha
    have hb' := litC_to_head decor support (by decide) (by decide) hb
    simp only [Model.Roles.litL, ha', hb', Option.bind_eq_bind, Option.bind_some]
    exact hx
  | c :: cs, x, h => by
    simp only [litL, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, o, ho, n, hn, tl, htl, hx⟩ := h
    have ha' := litC_to_head decor support (by decide) (by decide) ha
    have hb' := litC_to_head decor support (by decide) (by decide) hb
    have ho' := litC_to_head decor support (by decide) (by decide) ho
    have hn' := litN_to_rho decor support _ hn
    have htl' := litL_to_rho decor support cs htl
    simp only [Model.Roles.litL, ha', hb', ho', hn', htl', Option.bind_eq_bind, Option.bind_some]
    exact hx

private theorem litS_to_rho {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ρ : Model.Roles E pre}
    (decor : ∀ {ι} (η : Head ζ (.inductive ι)), B.indDecor η = ρ.indDecor η)
    (support : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames → ∀ occ, B.support sp = some occ → B.coord occ = ρ.coord sp)
    {ℓ : Nat} {text : String} {x : Expr ζ ℓ 0}
    (h : litS E B text = some x) :
    ρ.litS text = some x := by
  simp only [litS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, l, hl, hx⟩ := h
  have ha' := litC_to_head decor support (by decide) (by decide) ha
  have hl' := litL_to_rho decor support _ hl
  simp only [Model.Roles.litS, ha', hl', Option.bind_eq_bind, Option.bind_some]
  exact hx

/-! #### `Reads` constructors across the level-count cast -/

section Casts
variable {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
  {ρ : Model.Roles E pre} {ps : List Model.Name} {hnd : ps.Nodup}

private theorem reads_cast_bound {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)} {i : Nat}
    (hi : i < n) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.bound i)
      (h ▸ (Expr.var ⟨n - 1 - i, by omega⟩ : Expr ζ a n)) := by
  subst h; exact .bound hi

private theorem reads_cast_sort {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {l : Model.ULevel} {u : Level a} (hd : Model.ULevel.Denotes ps l (h ▸ u)) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.sort l) (h ▸ (Expr.sort u : Expr ζ a n)) := by
  subst h; exact .sort hd

private theorem reads_cast_const {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {c : Model.Name} {us : List Model.ULevel} {ls : List (Level a)} {rc : RoleCoord (ζ := ζ)}
    {t : Expr ζ a 0}
    (hls : List.Forall₂ (fun u (x : Level a) => Model.ULevel.Denotes ps u (h ▸ x)) us ls)
    (hco : ρ.coord c = some rc) (hden : ρ.denote rc ls = some t) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.const c us)
      (h ▸ (t.wkClosed : Expr ζ a n)) := by
  subst h
  exact .const hls (by simp [Model.Roles.head, hco, hden])

private theorem reads_cast_app {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {f x : Model.Term} {f' x' : Expr ζ a n}
    (hf : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ f (h ▸ f'))
    (hx : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ x (h ▸ x')) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.app f x) (h ▸ Expr.app f' x') := by
  subst h; exact .app hf hx

private theorem reads_cast_lam {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {d b : Model.Term} {d' : Expr ζ a n} {b' : Expr ζ a (n + 1)}
    (hd : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ d (h ▸ d'))
    (hb : Model.Reads E R ρ ps hnd (h ▸ Ξ.snocVar d') (Model.liftFree ψ) b (h ▸ b')) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.lam d b) (h ▸ Expr.lam d' b') := by
  subst h; exact .lam hd hb

private theorem reads_cast_pi {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {d b : Model.Term} {d' : Expr ζ a n} {b' : Expr ζ a (n + 1)}
    (hd : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ d (h ▸ d'))
    (hb : Model.Reads E R ρ ps hnd (h ▸ Ξ.snocVar d') (Model.liftFree ψ) b (h ▸ b')) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.pi d b) (h ▸ Expr.forallE d' b') := by
  subst h; exact .pi hd hb

private theorem reads_cast_letE {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {t v b : Model.Term} {t' v' : Expr ζ a n} {b' : Expr ζ a (n + 1)}
    (ht : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ t (h ▸ t'))
    (hv : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ v (h ▸ v'))
    (hb : Model.Reads E R ρ ps hnd (h ▸ Ξ.snocLet t' v') (Model.liftFree ψ) b (h ▸ b')) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.letE t v b) (h ▸ Expr.letE t' v' b') := by
  subst h; exact .letE ht hv hb

private theorem reads_cast_natLit {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {k : Nat} {t : Expr ζ a 0} (hl : ρ.litN k = some t) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.natLit k) (h ▸ (t.wkClosed : Expr ζ a n)) := by
  subst h; exact .natLit hl

private theorem reads_cast_strLit {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {text : String} {t : Expr ζ a 0} (hl : ρ.litS text = some t) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.strLit text) (h ▸ (t.wkClosed : Expr ζ a n)) := by
  subst h; exact .strLit hl

private theorem reads_cast_proj {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {ι : IndSig} {η : Head ζ (.inductive ι)} {owner : Model.Name} {idx : Nat} {s : Model.Term}
    {s' : Expr ζ a n} {sSort c hi ls v ps_raw fieldIdx d}
    (hco : ρ.coord owner = some (.ind η sSort)) (hdec : ρ.indDecor η = some d)
    (huniq : ∀ c' : Fin (ι.nctors sSort), c' = c)
    (hlt : idx < ι.allCtorArity (.inl sSort) c)
    (hf : fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩))
    (hs : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ s (h ▸ s'))
    (hty : E[Ξ.toCtx] ⊢[R] s'.subst Ξ.letSubst :
      .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim)
    (hst : StageOwnerOK R η)
    (htp : Leap.EndStatement.TelescopeProjOK E η (Head.here.map pre.sigs) sSort c hi ls v
      (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx, hlt⟩) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.proj owner idx s)
      (h ▸ Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v
        ps_raw fieldIdx s') := by
  subst h
  exact .proj hco hdec huniq hlt hf hs hty hst htp


private theorem reads_cast_free {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m}
    {ψ : Nat → Option (Var n)} {i : Nat} {v : Var n} (hit : ψ i = some v) :
    Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.free i) (h ▸ (Expr.var v : Expr ζ a n)) := by
  subst h; exact .free hit

end Casts

private theorem node_eq {nodes : Nat → Option expr_ast.Node} {e : U32} {a b : expr_ast.Node}
    (h : nodes e.val = some a) (h' : nodes e.val = some b) : a = b :=
  Option.some.inj (h.symm.trans h')

/-- Read a physical term at the host by matching its explicit heads and fixed literal support. -/
theorem exprDenotes_to_reads_stage {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ρ : Model.Roles E pre}
    {ν : Model.Renaming} {priv privHost : Nat → Model.Name}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {decodeName : U32 → Option Model.Name}
    (decor : ∀ {ι} (η : Head ζ (.inductive ι)), B.indDecor η = ρ.indDecor η)
    {psH : List U32} {psN : List Model.Name} {hndH : psH.Nodup} {hndN : psN.Nodup}
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    (support : ∀ sp ∈ fixedSpellings, sp ∈ Model.fixedNames → ∀ occ, B.support sp = some occ → B.coord occ = ρ.coord sp)
    {n m : Nat} (Ξ : Leap.EndStatement.LocalContext ζ psH.length n m)
    {φ : U32 → Option (Var n)} {ψ : Nat → Option (Var n)}
    (agree : ∀ i, φ i = ψ i.val)
    {e : U32} {t : Model.OpenTerm} {e' : Expr ζ psH.length n}
    (ht : PhysTermTree nodes levels decodeName e (t.close priv))
    (coord : ∀ hd, t.MentionsHd hd → ∀ h occ, decodeName h = some (Model.SessionHead.close priv hd) →
      B.resolve h = some occ → B.coord occ = ρ.coord (Model.SessionHead.close privHost (Model.SessionHead.rename ν hd)))
    (hden : ExprDenotes E .all B nodes levels psH hndH Ξ φ e e') :
    Model.Reads E .all ρ psN hndN (hps.length_eq ▸ Ξ) ψ ((t.rename ν).close privHost)
      (hps.length_eq ▸ e') := by
  induction t generalizing n m e with
  | bound i =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | bound hn' =>
      cases hden with
      | bound hlt hn =>
        cases node_eq hn hn'
        exact reads_cast_bound hps.length_eq hlt
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | free i =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | free hn' =>
      cases hden with
      | free hn hφv =>
        cases node_eq hn hn'
        exact reads_cast_free hps.length_eq ((agree _).symm.trans hφv)
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | sort l =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | sort hn' hl =>
      cases hden with
      | sort hn hu =>
        cases node_eq hn hn'
        obtain ⟨r, hr, rfl⟩ := hu
        exact reads_cast_sort hps.length_eq (physLevel_ulevel_denotes hps hl hr)
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | const hd us =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | const hn' hdec hlsM =>
      cases hden with
      | const hn hres hco hls hden =>
        cases node_eq hn hn'
        rw [coord hd rfl _ _ hdec hres] at hco
        rw [stage_denote decor] at hden
        exact reads_cast_const hps.length_eq (forall₂_levels hps hlsM hls) hco hden
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | app f x ihf iha =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | app hn' hf ha =>
      cases hden with
      | app hn hd hx =>
        cases node_eq hn hn'
        exact reads_cast_app hps.length_eq (ihf Ξ agree hf (fun h m => coord h (.inl m)) hd)
          (iha Ξ agree ha (fun h m => coord h (.inr m)) hx)
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | lam d b ihd ihb =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | lam hn' hd hb =>
      cases hden with
      | lam hn hD hB =>
        cases node_eq hn hn'
        exact reads_cast_lam hps.length_eq (ihd Ξ agree hd (fun h m => coord h (.inl m)) hD)
          (ihb _ (ψ := Model.liftFree ψ) (fun x => by simp [Leap.EndStatement.liftFree, Model.liftFree, agree x])
            hb (fun h m => coord h (.inr m)) hB)
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | pi d b ihd ihb =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | pi hn' hd hb =>
      cases hden with
      | pi hn hD hB =>
        cases node_eq hn hn'
        exact reads_cast_pi hps.length_eq (ihd Ξ agree hd (fun h m => coord h (.inl m)) hD)
          (ihb _ (ψ := Model.liftFree ψ) (fun x => by simp [Leap.EndStatement.liftFree, Model.liftFree, agree x])
            hb (fun h m => coord h (.inr m)) hB)
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | letE ty v b iht ihv ihb =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | letE hn' htt hv hb =>
      cases hden with
      | letE hn hT hV hB =>
        cases node_eq hn hn'
        exact reads_cast_letE hps.length_eq (iht Ξ agree htt (fun h m => coord h (.inl m)) hT)
          (ihv Ξ agree hv (fun h m => coord h (.inr (.inl m))) hV)
          (ihb _ (ψ := Model.liftFree ψ) (fun x => by simp [Leap.EndStatement.liftFree, Model.liftFree, agree x])
            hb (fun h m => coord h (.inr (.inr m))) hB)
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | natLit k =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | natLit hn' =>
      cases hden with
      | natLit hn hl =>
        cases node_eq hn hn'
        exact reads_cast_natLit hps.length_eq (litN_to_rho decor support _ hl)
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | strLit s =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | strLit hn' =>
      cases hden with
      | strLit hn hl =>
        cases node_eq hn hn'
        exact reads_cast_strLit hps.length_eq (litS_to_rho decor support hl)
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)
  | proj hd i s ihs =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | proj hn' hdecN hsT =>
      cases hden with
      | proj hn hres hco hdec huniq hlt hf hS hty hst htp =>
        cases node_eq hn hn'
        rw [coord hd (.inl rfl) _ _ hdecN hres] at hco
        rw [decor] at hdec
        exact reads_cast_proj hps.length_eq hco hdec huniq hlt hf
          (ihs Ξ agree hsT (fun h m => coord h (.inr m)) hS) hty hst htp
      | _ => exact absurd (node_eq hn' ‹_›) (by simp)

/-- Transfer a term reading under free maps that agree on every physical local index. -/
theorem exprDenotes_to_reads_open {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C)
    {psH : List U32} {psN : List Model.Name} {hndH : psH.Nodup} {hndN : psN.Nodup}
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    {n m : Nat} (Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m)
    {φ : U32 → Option (Var n)} {ψ : Nat → Option (Var n)}
    (agree : ∀ i, φ i = ψ i.val)
    {e : U32} {t : Model.Term} {e' : Expr P.ζ psH.length n}
    (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t)
    (hden : ExprDenotes P.E .all (predBindingTable P ν g decodeName C hc.decodeInj)
      (nodesOfWorld W) (srcLevelsOfWorld W)
      psH hndH Ξ φ e e') :
    Model.Reads P.E .all P.ρ psN hndN (hps.length_eq ▸ Ξ) ψ (t.rename ν)
      (hps.length_eq ▸ e') := by
  let priv := fun _ : Nat => Lean.Name.anonymous
  have tree : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e
      (t.toOpen.close priv) := by rw [Model.OpenTerm.close_toOpen]; exact ht
  rw [← Model.OpenTerm.close_toOpen priv (t.rename ν), ← Model.openTerm_rename_toOpen]
  refine exprDenotes_to_reads_stage (B := predBindingTable P ν g decodeName C hc.decodeInj)
    (fun _ => rfl) hps ?_ Ξ agree tree ?_ hden
  · intro sp hsp fixed occ hsup
    simp only [predBindingTable] at hsup
    cases hres : g.resolve sp with
    | none => simp [hres] at hsup
    | some hh =>
      simp only [hres] at hsup
      split at hsup
      · rename_i hk
        cases hsup
        obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
        have hrn := Option.some.inj (hdec.symm.trans (hc.spellingsDecode sp hsp hh hres))
        rw [predBindingTable_coord_eq hrC hdec, hrn, ν.fixed sp fixed]
      · cases hsup
  intro hd mem h occ dec res
  cases hd with
  | priv a => exact (Model.Term.toOpen_not_mentions_priv a t mem).elim
  | «name» nm =>
    simp only [predBindingTable] at res
    split at res
    · rename_i hk
      cases res
      obtain ⟨r, hrC, hdr⟩ := keepOfCone_eq_true_iff.mp hk
      have hrn : r.name = nm := Option.some.inj (hdr.symm.trans dec)
      rw [predBindingTable_coord_eq hrC hdr, hrn]
      rfl
    · cases res

/-- Forward term reading transfer (`ExprDenotes` → `Model.Reads`, requiring no extra literal
support hypotheses). -/
theorem exprDenotes_to_reads {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C)
    {psH : List U32} {psN : List Model.Name} {hndH : psH.Nodup} {hndN : psN.Nodup}
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    {n m : Nat} (Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m)
    {e : U32} {t : Model.Term} {e' : Expr P.ζ psH.length n}
    (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t)
    (hden : ExprDenotes P.E .all (predBindingTable P ν g decodeName C hc.decodeInj)
      (nodesOfWorld W) (srcLevelsOfWorld W)
      psH hndH Ξ (fun _ => none) e e') :
    Model.Reads P.E .all P.ρ psN hndN (hps.length_eq ▸ Ξ) (fun _ => none) (t.rename ν)
      (hps.length_eq ▸ e') := by
  exact exprDenotes_to_reads_open hc hps Ξ (fun _ => rfl) ht hden

/-! #### Literal expansions agree when their support is kept -/

theorem litN_B_eq {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C) (hN : NatLitInCone W g C decodeName) {ℓ : Nat} :
    ∀ k, (litN P.E (predBindingTable P ν g decodeName C hc.decodeInj) k : Option (Expr P.ζ ℓ 0)) =
      P.ρ.litN k := by
  obtain ⟨hZ, dZ, hrZ, hdZ, hsZ, -⟩ := hN `Nat.zero (by simp)
  obtain ⟨hS, dS, hrS, hdS, hsS, -⟩ := hN `Nat.succ (by simp)
  intro k
  induction k with
  | zero => simp only [litN, Model.Roles.litN, predBindingTable_litC_eq hc (by decide) (by decide) hrZ hdZ hsZ]
  | succ k ih =>
    simp only [litN, Model.Roles.litN, predBindingTable_litC_eq hc (by decide) (by decide) hrS hdS hsS, ih]

theorem litL_B_eq {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C) (hS : StrLitInCone W g C decodeName) {ℓ : Nat} :
    ∀ cs, (litL P.E (predBindingTable P ν g decodeName C hc.decodeInj) cs : Option (Expr P.ζ ℓ 0)) =
      P.ρ.litL cs := by
  have hN : NatLitInCone W g C decodeName := fun sp hsp => hS sp (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsp
    rcases hsp with rfl | rfl | rfl <;> decide)
  obtain ⟨h1, d1, hr1, hd1, hs1, -⟩ := hS `List.nil (by simp)
  obtain ⟨h2, d2, hr2, hd2, hs2, -⟩ := hS `Char (by simp)
  obtain ⟨h3, d3, hr3, hd3, hs3, -⟩ := hS `List.cons (by simp)
  obtain ⟨h4, d4, hr4, hd4, hs4, -⟩ := hS `Char.ofNat (by simp)
  intro cs
  induction cs with
  | nil =>
    simp only [litL, Model.Roles.litL, predBindingTable_litC_eq hc (by decide) (by decide) hr1 hd1 hs1,
      predBindingTable_litC_eq hc (by decide) (by decide) hr2 hd2 hs2]
  | cons c cs ih =>
    simp only [litL, Model.Roles.litL, predBindingTable_litC_eq hc (by decide) (by decide) hr3 hd3 hs3,
      predBindingTable_litC_eq hc (by decide) (by decide) hr2 hd2 hs2,
      predBindingTable_litC_eq hc (by decide) (by decide) hr4 hd4 hs4, litN_B_eq hc hN, ih]

theorem litS_B_eq {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C) (hS : StrLitInCone W g C decodeName) {ℓ : Nat}
    (text : String) :
    (litS P.E (predBindingTable P ν g decodeName C hc.decodeInj) text : Option (Expr P.ζ ℓ 0)) =
      P.ρ.litS text := by
  obtain ⟨h1, d1, hr1, hd1, hs1, -⟩ := hS `String.ofList (by simp)
  simp only [litS, Model.Roles.litS, predBindingTable_litC_eq hc (by decide) (by decide) hr1 hd1 hs1,
    litL_B_eq hc hS]

private theorem litN_of_heads {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {B : BindingTable E pre} {ℓ : Nat} :
    ∀ (k : Nat),
      (∀ sp ∈ natLiteralHeads k, ∀ us : List (Level ℓ), litC E B sp us = ρ.head sp us) →
      (litN E B k : Option (Expr ζ ℓ 0)) = ρ.litN k
  | 0, heads => heads `Nat.zero (by simp [natLiteralHeads]) List.nil
  | k + 1, heads => by
    have hsucc := heads `Nat.succ (by simp [natLiteralHeads]) List.nil
    have hprev : ∀ sp ∈ natLiteralHeads k, ∀ us : List (Level ℓ), litC E B sp us = ρ.head sp us := by
      intro sp mem
      apply heads sp _
      cases k <;> simp_all [natLiteralHeads]
    simp only [litN, Model.Roles.litN, hsucc, litN_of_heads k hprev]

private theorem litL_of_heads {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {B : BindingTable E pre} {ℓ : Nat} :
    ∀ (cs : List Char),
      (∀ sp ∈ stringListHeads cs, ∀ us : List (Level ℓ), litC E B sp us = ρ.head sp us) →
      (litL E B cs : Option (Expr ζ ℓ 0)) = ρ.litL cs
  | [], heads => by
    simp only [litL, Model.Roles.litL, heads `List.nil (by simp [stringListHeads]),
      heads `Char (by simp [stringListHeads])]
  | c :: cs, heads => by
    have hnat := litN_of_heads (ρ := ρ) (B := B) c.toNat (fun sp mem =>
      heads sp (by simp only [stringListHeads, List.mem_append]; exact .inl (.inr mem)))
    have htail := litL_of_heads cs (fun sp mem => heads sp (by simp [stringListHeads, mem]))
    simp only [litL, Model.Roles.litL, hnat, htail, heads `List.cons (by simp [stringListHeads]),
      heads `Char (by simp [stringListHeads]), heads `Char.ofNat (by simp [stringListHeads])]

private theorem litS_of_heads {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Model.Roles E pre} {B : BindingTable E pre} {ℓ : Nat} {text : String}
    (heads : ∀ sp ∈ stringLiteralHeads text, ∀ us : List (Level ℓ), litC E B sp us = ρ.head sp us) :
    (litS E B text : Option (Expr ζ ℓ 0)) = ρ.litS text := by
  have list := litL_of_heads (ρ := ρ) (B := B) text.toList
    (fun sp mem => heads sp (List.mem_cons_of_mem _ mem))
  simp only [litS, Model.Roles.litS, list, heads `String.ofList (List.mem_cons_self ..)]

theorem litS_B_eq_of_heads {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C) {text : String}
    (hS : StrLitHeadsInCone W g C decodeName text) {ℓ : Nat} :
    (litS P.E (predBindingTable P ν g decodeName C hc.decodeInj) text : Option (Expr P.ζ ℓ 0)) =
      P.ρ.litS text := by
  refine litS_of_heads (ρ := P.ρ) (B := predBindingTable P ν g decodeName C hc.decodeInj) ?_
  intro sp hsp us
  obtain ⟨hfix, hmod⟩ := strLit_mem_fixedSpellings (stringLiteralHeads_mem_strLit hsp)
  obtain ⟨h, d, hr, hd, hs, -⟩ := hS sp hsp
  exact predBindingTable_litC_eq hc hfix hmod hr hd hs us

/-! #### Inverting `Reads` across the level-count cast -/

section Inv
variable {ζ : Sigs} {E : Env ζ} {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
  {ρ : Model.Roles E pre} {ps : List Model.Name} {hnd : ps.Nodup}

private theorem reads_inv_bound {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)} {i : Nat}
    {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.bound i) (h ▸ e')) :
    ∃ hi : i < n, e' = .var ⟨n - 1 - i, by omega⟩ := by
  subst h; cases hr with | bound hi => exact ⟨hi, rfl⟩

private theorem reads_inv_free {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)} {i : Nat}
    {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.free i) (h ▸ e')) :
    ∃ v, ψ i = some v ∧ e' = .var v := by
  subst h; cases hr with | free hv => exact ⟨_, hv, rfl⟩

private theorem reads_inv_sort {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {l : Model.ULevel} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.sort l) (h ▸ e')) :
    ∃ u : Level a, e' = .sort u ∧ Model.ULevel.Denotes ps l (h ▸ u) := by
  subst h; cases hr with | sort hd => exact ⟨_, rfl, hd⟩

private theorem reads_inv_const {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {c : Model.Name} {us : List Model.ULevel} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.const c us) (h ▸ e')) :
    ∃ (ls : List (Level a)) (t : Expr ζ a 0), e' = t.wkClosed ∧
      List.Forall₂ (fun u (x : Level a) => Model.ULevel.Denotes ps u (h ▸ x)) us ls ∧
      ρ.head c ls = some t := by
  subst h; cases hr with | const hls hhead => exact ⟨_, _, rfl, hls, hhead⟩

private theorem reads_inv_app {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {f x : Model.Term} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.app f x) (h ▸ e')) :
    ∃ f' x', e' = .app f' x' ∧ Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ f (h ▸ f') ∧
      Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ x (h ▸ x') := by
  subst h; cases hr with | app hf hx => exact ⟨_, _, rfl, hf, hx⟩

private theorem reads_inv_lam {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {d b : Model.Term} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.lam d b) (h ▸ e')) :
    ∃ d' b', e' = .lam d' b' ∧ Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ d (h ▸ d') ∧
      Model.Reads E R ρ ps hnd (h ▸ Ξ.snocVar d') (Model.liftFree ψ) b (h ▸ b') := by
  subst h
  cases hr with
  | lam hd hb => exact ⟨_, _, rfl, hd, hb⟩

private theorem reads_inv_pi {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {d b : Model.Term} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.pi d b) (h ▸ e')) :
    ∃ d' b', e' = .forallE d' b' ∧ Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ d (h ▸ d') ∧
      Model.Reads E R ρ ps hnd (h ▸ Ξ.snocVar d') (Model.liftFree ψ) b (h ▸ b') := by
  subst h
  cases hr with
  | pi hd hb => exact ⟨_, _, rfl, hd, hb⟩

private theorem reads_inv_letE {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {t v b : Model.Term} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.letE t v b) (h ▸ e')) :
    ∃ t' v' b', e' = .letE t' v' b' ∧ Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ t (h ▸ t') ∧
      Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ v (h ▸ v') ∧
      Model.Reads E R ρ ps hnd (h ▸ Ξ.snocLet t' v') (Model.liftFree ψ) b (h ▸ b') := by
  subst h
  cases hr with
  | letE ht hv hb => exact ⟨_, _, _, rfl, ht, hv, hb⟩

private theorem reads_inv_natLit {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {k : Nat} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.natLit k) (h ▸ e')) :
    ∃ t : Expr ζ a 0, e' = t.wkClosed ∧ ρ.litN k = some t := by
  subst h; cases hr with | natLit hl => exact ⟨_, rfl, hl⟩

private theorem reads_inv_strLit {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {text : String} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.strLit text) (h ▸ e')) :
    ∃ t : Expr ζ a 0, e' = t.wkClosed ∧ ρ.litS text = some t := by
  subst h; cases hr with | strLit hl => exact ⟨_, rfl, hl⟩

private theorem reads_inv_proj {a n m : Nat} (h : a = ps.length) {Ξ : Leap.EndStatement.LocalContext ζ a n m} {ψ : Nat → Option (Var n)}
    {owner : Model.Name} {idx : Nat} {s : Model.Term} {e' : Expr ζ a n}
    (hr : Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ (.proj owner idx s) (h ▸ e')) :
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort))
      (hi : IsEmpty (Fin (ι.nindices sSort))) (ls : Fin ι.nlevels → Level a) (v : Level a)
      (ps_raw : Fin ι.nparams → Expr ζ a n)
      (fieldIdx : Fin (ι.ctors sSort c).nfields ⊕ Fin (ι.ctors sSort c).nrecFields) (d : _) (s' : Expr ζ a n)
      (hlt : idx < ι.allCtorArity (.inl sSort) c),
      e' = Metalean.Checker.Value.canonicalProjTerm E η (Head.here.map pre.sigs) sSort c hi ls v
        ps_raw fieldIdx s' ∧
      ρ.coord owner = some (.ind η sSort) ∧ ρ.indDecor η = some d ∧
      (∀ c' : Fin (ι.nctors sSort), c' = c) ∧
      fieldIdx = splitFields ((d.ctorPerm (.inl sSort) c).toMeta ⟨idx, hlt⟩) ∧
      Model.Reads E R ρ ps hnd (h ▸ Ξ) ψ s (h ▸ s') ∧
      (E[Ξ.toCtx] ⊢[R] s'.subst Ξ.letSubst :
        .ind η sSort ls (fun p => (ps_raw p).subst Ξ.letSubst) hi.elim) ∧
      StageOwnerOK R η ∧
      Leap.EndStatement.TelescopeProjOK E η (Head.here.map pre.sigs) sSort c hi ls v
        (d.ctorPerm (.inl sSort) c) (d.srcFields (.inl sSort) c) ⟨idx, hlt⟩ := by
  subst h
  cases hr with
  | proj hco hdec huniq hlt hf hs hty hst htp =>
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, rfl, hco, hdec, huniq, hf, hs, hty, hst, htp⟩

end Inv

/-- A model level reading of a physical level tree is its raw reading. -/
theorem univ_of_ulevel {srcLevels : Nat → Option level_ast.Univ}
    {decodeName : U32 → Option Model.Name} {psH : List U32} {psN : List Model.Name}
    {hndH : psH.Nodup} {hndN : psN.Nodup}
    (hinj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂)
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    {l : U32} {u : Model.ULevel} {lv : Level psH.length}
    (hl : PhysLevelTree srcLevels decodeName l u) (hu : u.ParamsIn psN)
    (hd : Model.ULevel.Denotes psN u (hps.length_eq ▸ lv)) : UnivDenotes srcLevels psH hndH l lv := by
  obtain ⟨r, hr⟩ := raw_of_physLevel (hndH := hndH) hinj hps hl hu
  exact ⟨r, hr, level_cast_inj hps.length_eq
    (Model.ULevel.Denotes.det hndN hd (physLevel_ulevel_denotes hps hl hr))⟩

theorem forall₂_univ_of {srcLevels : Nat → Option level_ast.Univ}
    {decodeName : U32 → Option Model.Name} {psH : List U32} {psN : List Model.Name}
    {hndH : psH.Nodup} {hndN : psN.Nodup}
    (hinj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂)
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN) :
    ∀ {xs : List U32} {us : List Model.ULevel} {ls : List (Level psH.length)},
      List.Forall₂ (PhysLevelTree srcLevels decodeName) xs us → (∀ l ∈ us, l.ParamsIn psN) →
      List.Forall₂ (fun u (x : Level psH.length) => Model.ULevel.Denotes psN u (hps.length_eq ▸ x)) us ls →
      List.Forall₂ (UnivDenotes srcLevels psH hndH) xs ls
  | _, _, _, .nil, _, .nil => .nil
  | _, _, _, .cons h1 t1, hu, .cons h2 t2 =>
    .cons (univ_of_ulevel (hndN := hndN) hinj hps h1 (hu _ (List.mem_cons_self ..)) h2)
      (forall₂_univ_of (hndN := hndN) hinj hps t1 (fun l hl => hu l (List.mem_cons_of_mem _ hl)) t2)

/-- Reverse term reading transfer (`Model.Reads` → `ExprDenotes`): requires every mentioned
constant to lie in `C`, every universe parameter of `t` to be among `psN`, and any
`.natLit`/`.strLit` in `t` to have its literal support resolved in `g` and kept in `C`. -/
theorem reads_to_exprDenotes_open {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C)
    {psH : List U32} {psN : List Model.Name} {hndH : psH.Nodup} {hndN : psN.Nodup}
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    {n m : Nat} (Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m)
    {φ : U32 → Option (Var n)} {ψ : Nat → Option (Var n)}
    (agree : ∀ i, φ i = ψ i.val)
    {e : U32} {t : Model.Term} {e' : Expr P.ζ psH.length n}
    (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t)
    (hmentions : ∀ nm ∈ t.mentions, ∃ r ∈ C, r.name = nm)
    (hlv : t.LevelsIn psN)
    (hnat : TermHasNatTree t → NatLitInCone W g C decodeName)
    (hstr : ∀ text, TermHasString text t → StrLitHeadsInCone W g C decodeName text)
    (hreads : Model.Reads P.E .all P.ρ psN hndN (hps.length_eq ▸ Ξ) ψ (t.rename ν)
      (hps.length_eq ▸ e')) :
    ExprDenotes P.E .all (predBindingTable P ν g decodeName C hc.decodeInj)
      (nodesOfWorld W) (srcLevelsOfWorld W)
      psH hndH Ξ φ e e' := by
  induction ht generalizing n m Ξ e' with
  | bound hn =>
    obtain ⟨hi, rfl⟩ := reads_inv_bound hps.length_eq hreads
    exact .bound hi hn
  | free hn =>
    obtain ⟨v, hv, rfl⟩ := reads_inv_free hps.length_eq hreads
    exact .free hn ((agree _).trans hv)
  | sort hn hl =>
    obtain ⟨u, rfl, hu⟩ := reads_inv_sort hps.length_eq hreads
    exact .sort hn (univ_of_ulevel (hndN := hndN) hc.decodeInj hps hl hlv hu)
  | const hn hdec hls =>
    obtain ⟨ls, t0, rfl, hlsD, hhead⟩ := reads_inv_const hps.length_eq hreads
    obtain ⟨r, hrC, hrn⟩ := hmentions _ (List.mem_singleton_self _)
    have hdr := hrn ▸ hdec
    have hk : keepOfCone C decodeName _ = true := keepOfCone_eq_true_iff.mpr ⟨r, hrC, hdr⟩
    simp only [Model.Roles.head, Option.bind_eq_bind, Option.bind_eq_some_iff] at hhead
    obtain ⟨rc, hco, hden⟩ := hhead
    have hco0 := predBindingTable_coord_eq (P := P) (ν := ν) (g := g) (hdecodeInj := hc.decodeInj) hrC hdr
    rw [hrn] at hco0
    exact .const hn (by simp [predBindingTable, hk]) (hco0.trans hco)
      (forall₂_univ_of (hndN := hndN) hc.decodeInj hps hls hlv hlsD)
      (by rw [predBindingTable_denoteCoord_eq]; exact hden)
  | app hn _ _ ihf iha =>
    obtain ⟨f', x', rfl, hrf, hrx⟩ := reads_inv_app hps.length_eq hreads
    exact .app hn
      (ihf Ξ agree (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.1
        (fun h => hnat (.inl h)) (fun text h => hstr text (.inl h)) hrf)
      (iha Ξ agree (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.2
        (fun h => hnat (.inr h)) (fun text h => hstr text (.inr h)) hrx)
  | lam hn _ _ ihd ihb =>
    obtain ⟨d', b', rfl, hrd, hrb⟩ := reads_inv_lam hps.length_eq hreads
    refine .lam hn
      (ihd Ξ agree (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.1
        (fun h => hnat (.inl h)) (fun text h => hstr text (.inl h)) hrd) ?_
    exact ihb (Ξ.snocVar d') (fun i => by simp [Leap.EndStatement.liftFree, Model.liftFree, agree i])
      (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.2
      (fun h => hnat (.inr h)) (fun text h => hstr text (.inr h)) hrb
  | pi hn _ _ ihd ihb =>
    obtain ⟨d', b', rfl, hrd, hrb⟩ := reads_inv_pi hps.length_eq hreads
    refine .pi hn
      (ihd Ξ agree (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.1
        (fun h => hnat (.inl h)) (fun text h => hstr text (.inl h)) hrd) ?_
    exact ihb (Ξ.snocVar d') (fun i => by simp [Leap.EndStatement.liftFree, Model.liftFree, agree i])
      (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.2
      (fun h => hnat (.inr h)) (fun text h => hstr text (.inr h)) hrb
  | letE hn _ _ _ iht ihv ihb =>
    obtain ⟨t', v', b', rfl, hrt, hrv, hrb⟩ := reads_inv_letE hps.length_eq hreads
    refine .letE hn
      (iht Ξ agree (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.1
        (fun h => hnat (.inl h)) (fun text h => hstr text (.inl h)) hrt)
      (ihv Ξ agree (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.2.1
        (fun h => hnat (.inr (.inl h))) (fun text h => hstr text (.inr (.inl h))) hrv) ?_
    exact ihb (Ξ.snocLet t' v') (fun i => by simp [Leap.EndStatement.liftFree, Model.liftFree, agree i])
      (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv.2.2
      (fun h => hnat (.inr (.inr h))) (fun text h => hstr text (.inr (.inr h))) hrb
  | natLit hn =>
    obtain ⟨t0, rfl, hl⟩ := reads_inv_natLit hps.length_eq hreads
    exact .natLit hn (by rw [litN_B_eq hc (hnat trivial)]; exact hl)
  | strLit hn =>
    obtain ⟨t0, rfl, hl⟩ := reads_inv_strLit hps.length_eq hreads
    exact .strLit hn ((litS_B_eq_of_heads hc (hstr _ rfl)).trans hl)
  | proj hn hdecN _ ihs =>
    rename_i e0 owner nm idx s sT hsT
    obtain ⟨ι, η, sSort, c, hi, ls, v, ps_raw, fieldIdx, d, s', hlt, rfl, hco, hdec, huniq, hf, hrs,
      hty, hst, htp⟩ := reads_inv_proj hps.length_eq hreads
    obtain ⟨r, hrC, hrn⟩ := hmentions nm (by simp [Model.Term.mentions])
    have hdr : decodeName owner = some r.name := hrn ▸ hdecN
    have hk : keepOfCone C decodeName owner = true := keepOfCone_eq_true_iff.mpr ⟨r, hrC, hdr⟩
    have hco0 := predBindingTable_coord_eq (P := P) (ν := ν) (g := g) (hdecodeInj := hc.decodeInj) hrC hdr
    rw [hrn] at hco0
    exact .proj hn (by simp [predBindingTable, hk]) (hco0.trans hco) hdec huniq hlt hf
      (ihs Ξ agree (fun nm hm => hmentions nm (by simp [Model.Term.mentions, hm])) hlv
        (fun h => hnat h) (fun text h => hstr text h) hrs) hty hst htp

/-- Transfer a predecessor reading with no free variables to the physical binding table. -/
theorem reads_to_exprDenotes {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C)
    {psH : List U32} {psN : List Model.Name} {hndH : psH.Nodup} {hndN : psN.Nodup}
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    {n m : Nat} (Ξ : Leap.EndStatement.LocalContext P.ζ psH.length n m)
    {e : U32} {t : Model.Term} {e' : Expr P.ζ psH.length n}
    (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t)
    (hmentions : ∀ nm ∈ t.mentions, ∃ r ∈ C, r.name = nm)
    (hlv : t.LevelsIn psN)
    (hnat : TermHasNatTree t → NatLitInCone W g C decodeName)
    (hstr : ∀ text, TermHasString text t → StrLitHeadsInCone W g C decodeName text)
    (hreads : Model.Reads P.E .all P.ρ psN hndN (hps.length_eq ▸ Ξ) (fun _ => none) (t.rename ν)
      (hps.length_eq ▸ e')) :
    ExprDenotes P.E .all (predBindingTable P ν g decodeName C hc.decodeInj)
      (nodesOfWorld W) (srcLevelsOfWorld W)
      psH hndH Ξ (fun _ => none) e e' := by
  exact reads_to_exprDenotes_open hc hps Ξ (φ := fun _ => none) (ψ := fun _ => none)
    (fun _ => rfl) ht hmentions hlv hnat hstr hreads

/-- Transfer projection witnesses by matching inductive coordinates of the open term’s heads. -/
theorem exprProjTeleOK_iff_projTeleOK_stage {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {ρ : Model.Roles E pre}
    {ν : Model.Renaming} {priv privHost : Nat → Model.Name}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {decodeName : U32 → Option Model.Name}
    (decor : ∀ {ι} (η : Head ζ (.inductive ι)), B.indDecor η = ρ.indDecor η)
    {ℓ n : Nat} {e : U32} {t : Model.OpenTerm} {e' : Expr ζ ℓ n}
    (ht : PhysTermTree nodes levels decodeName e (t.close priv))
    (coord : ∀ hd, t.MentionsHd hd → ∀ h, decodeName h = some (Model.SessionHead.close priv hd) →
      ∀ {ι} (η : Head ζ (.inductive ι)) s,
        (B.resolve h).bind B.coord = some (.ind η s) ↔
          ρ.coord (Model.SessionHead.close privHost (Model.SessionHead.rename ν hd)) = some (.ind η s)) :
    ExprProjTeleOK E B nodes e e' ↔ Model.ProjTeleOK E ρ ((t.rename ν).close privHost) e' := by
  induction t generalizing n e with
  | bound i =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | bound h =>
      constructor
      · intro hp
        cases hp with
        | bound _ => exact .bound
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro hq; cases hq; exact .bound h
  | free i =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | free h =>
      constructor
      · intro hp
        cases hp with
        | free _ => exact .free
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro hq; cases hq; exact .free h
  | sort l =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | sort h _ =>
      constructor
      · intro hp
        cases hp with
        | sort _ => exact .sort
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro hq; cases hq; exact .sort h
  | const hd us =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | const h _ _ =>
      constructor
      · intro hp
        cases hp with
        | const _ => exact .const
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro _; exact .const h
  | natLit k =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | natLit h =>
      constructor
      · intro hp
        cases hp with
        | natLit _ => exact .natLit
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro _; exact .natLit h
  | strLit s =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | strLit h =>
      constructor
      · intro hp
        cases hp with
        | strLit _ => exact .strLit
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro _; exact .strLit h
  | app f x ihf iha =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | app h tf ta =>
      constructor
      · intro hp
        cases hp with
        | app h' hf ha => cases node_eq h h'; exact .app ((ihf tf (fun h m => coord h (.inl m))).mp hf) ((iha ta (fun h m => coord h (.inr m))).mp ha)
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro hq
        cases hq with
        | app hf ha => exact .app h ((ihf tf (fun h m => coord h (.inl m))).mpr hf) ((iha ta (fun h m => coord h (.inr m))).mpr ha)
  | lam d b ihd ihb =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | lam h td tb =>
      constructor
      · intro hp
        cases hp with
        | lam h' hd hb => cases node_eq h h'; exact .lam ((ihd td (fun h m => coord h (.inl m))).mp hd) ((ihb tb (fun h m => coord h (.inr m))).mp hb)
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro hq
        cases hq with
        | lam hd hb => exact .lam h ((ihd td (fun h m => coord h (.inl m))).mpr hd) ((ihb tb (fun h m => coord h (.inr m))).mpr hb)
  | pi d b ihd ihb =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | pi h td tb =>
      constructor
      · intro hp
        cases hp with
        | pi h' hd hb => cases node_eq h h'; exact .pi ((ihd td (fun h m => coord h (.inl m))).mp hd) ((ihb tb (fun h m => coord h (.inr m))).mp hb)
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro hq
        cases hq with
        | pi hd hb => exact .pi h ((ihd td (fun h m => coord h (.inl m))).mpr hd) ((ihb tb (fun h m => coord h (.inr m))).mpr hb)
  | letE ty v b iht ihv ihb =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | letE h tt tv tb =>
      constructor
      · intro hp
        cases hp with
        | letE h' htt hv hb =>
          cases node_eq h h'
          exact .letE ((iht tt (fun h m => coord h (.inl m))).mp htt) ((ihv tv (fun h m => coord h (.inr (.inl m)))).mp hv) ((ihb tb (fun h m => coord h (.inr (.inr m)))).mp hb)
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro hq
        cases hq with
        | letE htt hv hb => exact .letE h ((iht tt (fun h m => coord h (.inl m))).mpr htt) ((ihv tv (fun h m => coord h (.inr (.inl m)))).mpr hv) ((ihb tb (fun h m => coord h (.inr (.inr m)))).mpr hb)
  | proj hd i s ihs =>
    simp only [Model.OpenTerm.close] at ht
    cases ht with
    | proj h hdecN tree =>
      constructor
      · intro hp
        cases hp with
        | proj h' hres hco hdec huniq hlt hf hs hprop =>
          cases node_eq h h'
          rw [decor] at hdec
          exact .proj ((coord hd (.inl rfl) _ hdecN _ _).mp (by rw [hres]; exact hco)) hdec huniq hlt hf
            ((ihs tree (fun h m => coord h (.inr m))).mp hs) hprop
        | _ => exact absurd (node_eq h ‹_›) (by simp)
      · intro hq
        cases hq with
        | proj hco hdec huniq hlt hf hs hprop =>
          obtain ⟨occ, hres, row⟩ := Option.bind_eq_some_iff.mp ((coord hd (.inl rfl) _ hdecN _ _).mpr hco)
          exact .proj h hres row (by rw [decor]; exact hdec) huniq hlt hf
            ((ihs tree (fun h m => coord h (.inr m))).mpr hs) hprop

private theorem toOpen_mentions_name {t : Model.Term} {n : Model.Name}
    (mem : t.toOpen.MentionsHd (.name n)) : n ∈ t.mentions := by
  induction t <;> simp_all [Model.Term.toOpen, Model.OpenTermH.MentionsHd, Model.Term.mentions]
  all_goals grind

/-- Projection-telescope reading equivalence (`ExprProjTeleOK` ↔ `Model.ProjTeleOK`). -/
theorem exprProjTeleOK_iff_projTeleOK {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C)
    {ℓ n : Nat} {e : U32} {t : Model.Term} {e' : Expr P.ζ ℓ n}
    (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t)
    (hmentions : ∀ nm ∈ t.mentions, ∃ r ∈ C, r.name = nm) :
    ExprProjTeleOK P.E (predBindingTable P ν g decodeName C hc.decodeInj)
      (nodesOfWorld W) e e' ↔
    Model.ProjTeleOK P.E P.ρ (t.rename ν) e' := by
  let priv := fun _ : Nat => Lean.Name.anonymous
  have tree : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e
      (t.toOpen.close priv) := by rw [Model.OpenTerm.close_toOpen]; exact ht
  rw [← Model.OpenTerm.close_toOpen priv (t.rename ν), ← Model.openTerm_rename_toOpen]
  apply exprProjTeleOK_iff_projTeleOK_stage (fun _ => rfl) tree
  intro hd mem h dec ι η s
  cases hd with
  | priv a => exact (Model.Term.toOpen_not_mentions_priv a t mem).elim
  | «name» nm =>
    obtain ⟨r, hrC, hrn⟩ := hmentions nm (toOpen_mentions_name mem)
    have hdr : decodeName h = some r.name := hrn.symm ▸ dec
    have hk := keepOfCone_eq_true_iff.mpr ⟨r, hrC, hdr⟩
    have res : (predBindingTable P ν g decodeName C hc.decodeInj).resolve h = some (handleOcc h) := by
      simp [predBindingTable, hk]
    rw [res, Option.bind_some, predBindingTable_coord_eq hrC hdr, hrn]
    rfl

/-! #### Row-clause bridges for `rowReadsT_to_rowReadsAsC`

`RowReadsAsC` and `Model.RowReadsT` have the same clauses. The type and value clauses go through
`reads_to_exprDenotes` and `exprProjTeleOK_iff_projTeleOK`; the role coordinates of the row, its
inductive, constructors and rule constructors through `predBindingTable_ref` (every such name is a
reference of a cone row, so `ConeRefsClosed` puts its row in `C`); the former's result level through
`physLevelTree_rawUnivEval` and `lvlDenotes_of_model`; the constructor telescope through
`writtenCtorTele_of_tree`, which reduces to the syntactic bridges below (`Term.rename` changes only
constant names, so it commutes with `avoids`, `piBodyAt` and `piDomainAt`). The remaining clauses are
the same typing judgments on both sides. -/

theorem _root_.Model.Term.avoids_rename (ν : Model.Renaming) (t : Model.Term) (i : Nat) :
    (t.rename ν).avoids i = t.avoids i := by
  induction t generalizing i <;> simp_all [Model.Term.rename, Model.Term.avoids]

theorem _root_.Model.Term.piBodyAt_rename (ν : Model.Renaming) (t : Model.Term) (k : Nat) :
    (t.rename ν).piBodyAt k = (t.piBodyAt k).map (·.rename ν) := by
  induction t generalizing k <;> cases k <;> simp_all [Model.Term.rename, Model.Term.piBodyAt]

theorem _root_.Model.Term.piDomainAt_rename (ν : Model.Renaming) (t : Model.Term) (k : Nat) :
    (t.rename ν).piDomainAt k = (t.piDomainAt k).map (·.rename ν) := by
  induction t generalizing k <;> cases k <;> simp_all [Model.Term.rename, Model.Term.piDomainAt]

section TreeBridges

variable {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
  {decodeName : U32 → Option Model.Name}

theorem nv_of {e : U32} {n : expr_ast.Node} (h : nodes e.val = some n) :
    Layered.Session.nodesV nodes (Layered.Session.index e) = some (Layered.Session.nodeV n) := by
  simp [Layered.Session.nodesV, Layered.Session.index, h]

theorem nv_eq {e : U32} {n : expr_ast.Node} {v : Leap.SessionTheory.NodeView U32}
    (h : nodes e.val = some n)
    (h' : Layered.Session.nodesV nodes (Layered.Session.index e) = some v) :
    v = Layered.Session.nodeV n := by
  rw [nv_of h] at h'; exact (Option.some.inj h').symm

theorem nodesAvoids_iff {e : U32} {t : Model.Term}
    (ht : PhysTermTree nodes srcLevels decodeName e t) (i : Nat) :
    Leap.SessionTheory.NodesAvoids Layered.Session.index (Layered.Session.nodesV nodes) e i ↔
      t.avoids i = true := by
  induction ht generalizing i with
  | bound h =>
    constructor
    · intro hav
      cases hav with
      | bound h' hj => cases nv_eq h h'; simpa [Model.Term.avoids] using hj
      | _ => cases nv_eq h ‹_›
    · intro hav; exact .bound (nv_of h) (by simpa [Model.Term.avoids] using hav)
  | free h => exact ⟨fun _ => rfl, fun _ => .free (nv_of h)⟩
  | sort h _ => exact ⟨fun _ => rfl, fun _ => .sort (nv_of h)⟩
  | const h _ _ => exact ⟨fun _ => rfl, fun _ => .const (nv_of h)⟩
  | natLit h => exact ⟨fun _ => rfl, fun _ => .nat (nv_of h)⟩
  | strLit h => exact ⟨fun _ => rfl, fun _ => .str (nv_of h)⟩
  | app h _ _ ihf iha =>
    constructor
    · intro hav
      cases hav with
      | app h' hf ha =>
        cases nv_eq h h'
        simp [Model.Term.avoids, (ihf i).mp hf, (iha i).mp ha]
      | _ => cases nv_eq h ‹_›
    · intro hav
      simp only [Model.Term.avoids, Bool.and_eq_true] at hav
      exact .app (nv_of h) ((ihf i).mpr hav.1) ((iha i).mpr hav.2)
  | lam h _ _ ihd ihb =>
    constructor
    · intro hav
      cases hav with
      | lam h' hd hb =>
        cases nv_eq h h'
        simp [Model.Term.avoids, (ihd i).mp hd, (ihb (i + 1)).mp hb]
      | _ => cases nv_eq h ‹_›
    · intro hav
      simp only [Model.Term.avoids, Bool.and_eq_true] at hav
      exact .lam (nv_of h) ((ihd i).mpr hav.1) ((ihb (i + 1)).mpr hav.2)
  | pi h _ _ ihd ihb =>
    constructor
    · intro hav
      cases hav with
      | pi h' hd hb =>
        cases nv_eq h h'
        simp [Model.Term.avoids, (ihd i).mp hd, (ihb (i + 1)).mp hb]
      | _ => cases nv_eq h ‹_›
    · intro hav
      simp only [Model.Term.avoids, Bool.and_eq_true] at hav
      exact .pi (nv_of h) ((ihd i).mpr hav.1) ((ihb (i + 1)).mpr hav.2)
  | letE h _ _ _ iht ihv ihb =>
    constructor
    · intro hav
      cases hav with
      | letE h' ht' hv hb =>
        cases nv_eq h h'
        simp [Model.Term.avoids, (iht i).mp ht', (ihv i).mp hv, (ihb (i + 1)).mp hb]
      | _ => cases nv_eq h ‹_›
    · intro hav
      simp only [Model.Term.avoids, Bool.and_eq_true] at hav
      exact .letE (nv_of h) ((iht i).mpr hav.1.1) ((ihv i).mpr hav.1.2) ((ihb (i + 1)).mpr hav.2)
  | proj h _ _ ihs =>
    constructor
    · intro hav
      cases hav with
      | proj h' hs => cases nv_eq h h'; simpa [Model.Term.avoids] using (ihs i).mp hs
      | _ => cases nv_eq h ‹_›
    · intro hav; exact .proj (nv_of h) ((ihs i).mpr (by simpa [Model.Term.avoids] using hav))

theorem piBodyAt_tree {e : U32} {t : Model.Term} (ht : PhysTermTree nodes srcLevels decodeName e t)
    {k : Nat} {b : U32}
    (hb : Leap.SessionTheory.PiBodyAt Layered.Session.index (Layered.Session.nodesV nodes) e k b) :
    ∃ tb, PhysTermTree nodes srcLevels decodeName b tb ∧ t.piBodyAt k = some tb := by
  induction hb generalizing t with
  | zero hv =>
    cases ht with
    | pi h _ hbt => cases nv_eq h hv; exact ⟨_, hbt, rfl⟩
    | _ => cases nv_eq ‹_› hv
  | succ hv _ ih =>
    cases ht with
    | pi h _ hbt => cases nv_eq h hv; exact ih hbt
    | _ => cases nv_eq ‹_› hv

theorem tree_piBodyAt {e : U32} {t : Model.Term} (ht : PhysTermTree nodes srcLevels decodeName e t)
    {k : Nat} {tb : Model.Term} (hb : t.piBodyAt k = some tb) :
    ∃ b, Leap.SessionTheory.PiBodyAt Layered.Session.index (Layered.Session.nodesV nodes) e k b ∧
      PhysTermTree nodes srcLevels decodeName b tb := by
  induction k generalizing e t with
  | zero =>
    cases ht with
    | pi h _ hbt =>
      simp only [Model.Term.piBodyAt, Option.some.injEq] at hb
      subst hb
      exact ⟨_, .zero (nv_of h), hbt⟩
    | _ => simp [Model.Term.piBodyAt] at hb
  | succ k ih =>
    cases ht with
    | pi h _ hbt =>
      simp only [Model.Term.piBodyAt] at hb
      obtain ⟨r, hr, htr⟩ := ih hbt hb
      exact ⟨r, .succ (nv_of h) hr, htr⟩
    | _ => simp [Model.Term.piBodyAt] at hb

theorem piDomainAt_tree {e : U32} {t : Model.Term} (ht : PhysTermTree nodes srcLevels decodeName e t)
    {k : Nat} {d : U32}
    (hd : Leap.SessionTheory.PiDomainAt Layered.Session.index (Layered.Session.nodesV nodes) e k d) :
    ∃ td, PhysTermTree nodes srcLevels decodeName d td ∧ t.piDomainAt k = some td := by
  induction hd generalizing t with
  | zero hv =>
    cases ht with
    | pi h hdt _ => cases nv_eq h hv; exact ⟨_, hdt, rfl⟩
    | _ => cases nv_eq ‹_› hv
  | succ hv _ ih =>
    cases ht with
    | pi h _ hbt => cases nv_eq h hv; exact ih hbt
    | _ => cases nv_eq ‹_› hv

theorem tree_piDomainAt {e : U32} {t : Model.Term} (ht : PhysTermTree nodes srcLevels decodeName e t)
    {k : Nat} {td : Model.Term} (hd : t.piDomainAt k = some td) :
    ∃ d, Leap.SessionTheory.PiDomainAt Layered.Session.index (Layered.Session.nodesV nodes) e k d ∧
      PhysTermTree nodes srcLevels decodeName d td := by
  induction k generalizing e t with
  | zero =>
    cases ht with
    | pi h hdt _ =>
      simp only [Model.Term.piDomainAt, Option.some.injEq] at hd
      subst hd
      exact ⟨_, .zero (nv_of h), hdt⟩
    | _ => simp [Model.Term.piDomainAt] at hd
  | succ k ih =>
    cases ht with
    | pi h _ hbt =>
      simp only [Model.Term.piDomainAt] at hd
      obtain ⟨r, hr, htr⟩ := ih hbt hd
      exact ⟨r, .succ (nv_of h) hr, htr⟩
    | _ => simp [Model.Term.piDomainAt] at hd

theorem rawUses_iff {e : U32} {t : Model.Term} (ht : PhysTermTree nodes srcLevels decodeName e t)
    (np f : Nat) :
    Leap.SessionTheory.RawUses Layered.Session.index (Layered.Session.nodesV nodes) e np f ↔
      t.rawUses np f := by
  constructor
  · rintro ⟨b, hb, hna⟩
    obtain ⟨tb, htb, hpb⟩ := piBodyAt_tree ht hb
    refine ⟨tb, hpb, ?_⟩
    cases h : tb.avoids 0
    · rfl
    · exact absurd ((nodesAvoids_iff htb 0).mpr h) hna
  · rintro ⟨tb, hpb, hav⟩
    obtain ⟨b, hb, htb⟩ := tree_piBodyAt ht hpb
    exact ⟨b, hb, fun hna => by rw [(nodesAvoids_iff htb 0).mp hna] at hav; cases hav⟩

theorem rawSupport_iff {e : U32} {t : Model.Term} (ht : PhysTermTree nodes srcLevels decodeName e t)
    (np g j : Nat) :
    Leap.SessionTheory.RawSupport Layered.Session.index (Layered.Session.nodesV nodes) e np g j ↔
      t.RawSupport np g j := by
  constructor
  · intro h
    induction h with
    | direct hj hd hna =>
      obtain ⟨td, htd, hpd⟩ := piDomainAt_tree ht hd
      refine .direct hj hpd ?_
      cases h : td.avoids _
      · rfl
      · exact absurd ((nodesAvoids_iff htd _).mpr h) hna
    | trans _ hj hd hna ih =>
      obtain ⟨td, htd, hpd⟩ := piDomainAt_tree ht hd
      refine .trans ih hj hpd ?_
      cases h : td.avoids _
      · rfl
      · exact absurd ((nodesAvoids_iff htd _).mpr h) hna
  · intro h
    induction h with
    | direct hj hpd hav =>
      obtain ⟨d, hd, htd⟩ := tree_piDomainAt ht hpd
      exact .direct hj hd (fun hna => by rw [(nodesAvoids_iff htd _).mp hna] at hav; cases hav)
    | trans _ hj hpd hav ih =>
      obtain ⟨d, hd, htd⟩ := tree_piDomainAt ht hpd
      exact .trans ih hj hd (fun hna => by rw [(nodesAvoids_iff htd _).mp hna] at hav; cases hav)

theorem supportConv_iff {ζ : Sigs} {E : Env ζ} {e : U32} {t : Model.Term}
    (ht : PhysTermTree nodes srcLevels decodeName e t) {nl np k : Nat}
    (PW posCtx : Metalean.Ctx ζ nl 0 (np + k)) (p : Metalean.Checker.Value.Perm k) (nf : Nat) (g : Fin k) :
    Leap.SessionTheory.SupportConv Layered.Session.index E (Layered.Session.nodesV nodes) e PW posCtx p nf g ↔
      Model.SupportConvT E t PW posCtx p nf g := by
  unfold Leap.SessionTheory.SupportConv Model.SupportConvT
  simp only [rawSupport_iff ht, rawUses_iff ht]

/-- A physical level tree evaluates as a raw level, and its value at an assignment of handles is the
model level's value at any assignment of names that agrees through `decodeName`. -/
theorem physLevelTree_rawUnivEval {l : U32} {u : Model.ULevel}
    (h : PhysLevelTree srcLevels decodeName l u) :
    ∃ ur : Lvl, RawUnivEval srcLevels l ur ∧
      ∀ (φ : Assign) (ψ : Model.Name → Nat), (∀ p nm, decodeName p = some nm → φ p = ψ nm) →
        ur φ = u.eval ψ := by
  induction h with
  | zero h => exact ⟨_, .zero h, fun _ _ _ => rfl⟩
  | succ h _ ih =>
    obtain ⟨ua, hra, hl⟩ := ih
    exact ⟨_, .succ h hra, fun φ ψ hφ => by simp [Lvl.succ, Model.ULevel.eval, hl φ ψ hφ]⟩
  | max h _ _ iha ihb =>
    obtain ⟨ua, hra, hla⟩ := iha
    obtain ⟨ub, hrb, hlb⟩ := ihb
    exact ⟨_, .max h hra hrb, fun φ ψ hφ => by simp [Lvl.max, Model.ULevel.eval, hla φ ψ hφ, hlb φ ψ hφ]⟩
  | imax h _ _ iha ihb =>
    obtain ⟨ua, hra, hla⟩ := iha
    obtain ⟨ub, hrb, hlb⟩ := ihb
    exact ⟨_, .imax h hra hrb, fun φ ψ hφ => by simp [Lvl.imax, Model.ULevel.eval, hla φ ψ hφ, hlb φ ψ hφ]⟩
  | param h hdec =>
    exact ⟨_, .param h, fun φ ψ hφ => by simp only [Lvl.param, Model.ULevel.eval]; exact hφ _ _ hdec⟩

end TreeBridges

theorem level_eval_cast {a b : Nat} (h : a = b) (lv : Level a) (ν : Param b → Nat) :
    (h ▸ lv : Level b).eval ν = lv.eval (fun i => ν (Fin.cast h i)) := by
  subst h; rfl

/-- A model level denotation over the decoded parameters is a raw one over the handles. -/
theorem lvlDenotes_of_model {decodeName : U32 → Option Model.Name}
    (hinj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂)
    {psH : List U32} {psN : List Model.Name}
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) psH psN)
    {ur : Lvl} {u : Model.ULevel}
    (hlink : ∀ (φ : Assign) (ψ : Model.Name → Nat), (∀ p nm, decodeName p = some nm → φ p = ψ nm) →
      ur φ = u.eval ψ)
    {lv : Level psN.length} (h : Model.LvlDenotes psN u lv) :
    LvlDenotes psH ur (hps.length_eq.symm ▸ lv) := by
  intro ν φ hφ
  classical
  let ψ : Model.Name → Nat := fun nm => if hx : ∃ p, decodeName p = some nm then φ hx.choose else 0
  have hψ : ∀ p nm, decodeName p = some nm → φ p = ψ nm := by
    intro p nm hd
    have hx : ∃ p, decodeName p = some nm := ⟨p, hd⟩
    simp only [ψ, dite_eq_left hx]
    rw [hinj _ _ _ hx.choose_spec hd]
  rw [hlink φ ψ hψ, level_eval_cast]
  apply h
  intro i
  have hi : i.val < psH.length := by have := i.isLt; have := hps.length_eq; omega
  have hget := List.Forall₂.getElem hps i.val hi i.isLt
  calc ψ psN[i] = φ psH[i.val] := (hψ _ _ hget).symm
    _ = ν ⟨i.val, hi⟩ := hφ ⟨i.val, hi⟩
    _ = ν (Fin.cast hps.length_eq.symm i) := rfl

/-- A name referenced by a cone row resolves in `predBindingTable` to its handle's occurrence, whose
coordinate is the host's coordinate of the renamed name. -/
theorem predBindingTable_ref {P : Model.Pred} {ν : Model.Renaming} {g : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {hdecodeInj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂}
    {h : U32} {nm : Model.Name} (hC : ∃ r ∈ C, r.name = nm) (hd : decodeName h = some nm) :
    (predBindingTable P ν g decodeName C hdecodeInj).resolve h = some (handleOcc h) ∧
      (predBindingTable P ν g decodeName C hdecodeInj).coord (handleOcc h) = P.ρ.coord (ν.f nm) := by
  obtain ⟨r, hrC, hrn⟩ := hC
  have hdr : decodeName h = some r.name := hrn ▸ hd
  have hk : keepOfCone C decodeName h = true := keepOfCone_eq_true_iff.mpr ⟨r, hrC, hdr⟩
  refine ⟨by simp [predBindingTable, hk], ?_⟩
  rw [predBindingTable_coord_eq hrC hdr, hrn]

theorem _root_.Model.Term.rawUses_rename (ν : Model.Renaming) (t : Model.Term) (np f : Nat) :
    (t.rename ν).rawUses np f ↔ t.rawUses np f := by
  unfold Model.Term.rawUses
  rw [Model.Term.piBodyAt_rename]
  constructor
  · rintro ⟨b, hb, hav⟩
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    exact ⟨b0, hb0, by rwa [Model.Term.avoids_rename] at hav⟩
  · rintro ⟨b, hb, hav⟩
    exact ⟨b.rename ν, by simp [hb], by rw [Model.Term.avoids_rename]; exact hav⟩

theorem _root_.Model.Term.rawSupport_rename (ν : Model.Renaming) (t : Model.Term) (np g j : Nat) :
    (t.rename ν).RawSupport np g j ↔ t.RawSupport np g j := by
  constructor
  · intro h
    induction h with
    | direct hj hd hav =>
      rw [Model.Term.piDomainAt_rename, Option.map_eq_some_iff] at hd
      obtain ⟨d0, hd0, rfl⟩ := hd
      exact .direct hj hd0 (by rwa [Model.Term.avoids_rename] at hav)
    | trans _ hj hd hav ih =>
      rw [Model.Term.piDomainAt_rename, Option.map_eq_some_iff] at hd
      obtain ⟨d0, hd0, rfl⟩ := hd
      exact .trans ih hj hd0 (by rwa [Model.Term.avoids_rename] at hav)
  · intro h
    induction h with
    | direct hj hd hav =>
      exact .direct hj (by rw [Model.Term.piDomainAt_rename, hd]; rfl)
        (by rw [Model.Term.avoids_rename]; exact hav)
    | trans _ hj hd hav ih =>
      exact .trans ih hj (by rw [Model.Term.piDomainAt_rename, hd]; rfl)
        (by rw [Model.Term.avoids_rename]; exact hav)

theorem supportConvT_rename {ζ : Sigs} {E : Env ζ} (ν : Model.Renaming) (t : Model.Term) {nl np k : Nat}
    (PW posCtx : Metalean.Ctx ζ nl 0 (np + k)) (p : Metalean.Checker.Value.Perm k) (nf : Nat) (g : Fin k) :
    Model.SupportConvT E (t.rename ν) PW posCtx p nf g ↔ Model.SupportConvT E t PW posCtx p nf g := by
  unfold Model.SupportConvT
  simp only [Model.Term.rawSupport_rename, Model.Term.rawUses_rename]

/-- The written constructor telescope of a cone row's type transfers from the host to the DAG
reading (`supportConv_iff`, `rawUses_iff`, the rename lemmas, and `predBindingTable_denoteCoord_eq`
for the former's head term). -/
theorem writtenCtorTele_of_tree {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C)
    {e : U32} {t : Model.Term} (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t)
    {ι : IndSig} {η : Head P.ζ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {dec : IndBlockDecor P.E η} {ty : Expr P.ζ ι.nlevels 0}
    (h : Model.WrittenCtorTeleT P.E η P.ρ (t.rename ν) sSort c hi dec ty) :
    Leap.SessionTheory.WrittenCtorTele Layered.Session.index P.E η
      (Layered.Session.tableT (predBindingTable P ν g decodeName C hc.decodeInj))
      (Layered.Session.nodesV (nodesOfWorld W)) e sSort c hi dec ty := by
  obtain ⟨Pw, w, hty, hce, hok1, hok2, hconv, ⟨hd, hden, hw⟩, huses, hsupp⟩ := h
  refine ⟨Pw, w, hty, hce, hok1, hok2, hconv, ⟨hd, hden, hw⟩, fun f hf => ?_, fun g => ?_⟩
  · rw [rawUses_iff ht, ← Model.Term.rawUses_rename ν]; exact huses f hf
  · rw [supportConv_iff ht, ← supportConvT_rename ν]; exact hsupp g

section RowCast
variable {ζ : Sigs} {E : Env ζ}

theorem tele_nil_cast {a b : Nat} (h : a = b) :
    (h ▸ (LocalContext.nil : Leap.EndStatement.LocalContext ζ a 0 0) : Leap.EndStatement.LocalContext ζ b 0 0) = .nil := by
  subst h; rfl

theorem expr_cast_cancel {a b n : Nat} (h : a = b) (x : Expr ζ b n) :
    (h ▸ (h.symm ▸ x : Expr ζ a n) : Expr ζ b n) = x := by
  subst h; rfl

theorem typing_cast {a b : Nat} (h : b = a) {x : Expr ζ b 0} {u : Level b}
    (hx : E[.nil] ⊢ x : .sort u) : E[.nil] ⊢ (h ▸ x : Expr ζ a 0) : .sort (h ▸ u) := by
  subst h; exact hx

theorem projTele_cast {pre : punitEnv.as ⟶ E.as} {ρ : Model.Roles E pre} {a b : Nat} (h : b = a)
    {t : Model.Term} {x : Expr ζ b 0} (hx : Model.ProjTeleOK E ρ t x) :
    Model.ProjTeleOK E ρ t (h ▸ x : Expr ζ a 0) := by
  subst h; exact hx

theorem denote_cast {a b : Nat} (h : b = a) {ty₀ : Expr ζ b 0}
    (D : ∀ {ℓ : Nat}, List (Level ℓ) → Option (Expr ζ ℓ 0))
    (hd : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = b),
      let lsFun : Param b → Level ℓ := fun i => ls[i.val]'(by omega)
      ∃ t : Expr ζ ℓ 0, D ls = some t ∧ (E[.nil] ⊢ t : ty₀{lsFun})) :
    ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = a),
      let lsFun : Param a → Level ℓ := fun i => ls[i.val]'(by omega)
      ∃ t : Expr ζ ℓ 0, D ls = some t ∧ (E[.nil] ⊢ t : (h ▸ ty₀ : Expr ζ a 0){lsFun}) := by
  subst h; exact hd

theorem reads_cast_nil {R : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Model.Roles E pre}
    {ps : List Model.Name} {hnd : ps.Nodup} {a : Nat} (h : a = ps.length) {t : Model.Term}
    {x : Expr ζ ps.length 0} (hr : Model.Reads E R ρ ps hnd .nil (fun _ => none) t x) :
    Model.Reads E R ρ ps hnd (h ▸ (LocalContext.nil : Leap.EndStatement.LocalContext ζ a 0 0)) (fun _ => none) t
      (h ▸ (h.symm ▸ x : Expr ζ a 0)) := by
  subst h; exact hr

theorem typing_cast' {a b : Nat} (h : b = a) {x T : Expr ζ b 0}
    (hx : E[.nil] ⊢ x : T) : E[.nil] ⊢ (h ▸ x : Expr ζ a 0) : (h ▸ T : Expr ζ a 0) := by
  subst h; exact hx

theorem conv_cast {a b : Nat} (h : b = a) {v₀ ty₀ : Expr ζ b 0}
    (D : ∀ {ℓ : Nat}, List (Level ℓ) → Option (Expr ζ ℓ 0))
    (hc : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = b) (t : Expr ζ ℓ 0),
      let lsFun : Param b → Level ℓ := fun i => ls[i.val]'(by omega)
      D ls = some t → (E[.nil] ⊢ t ≡ v₀{lsFun} : ty₀{lsFun})) :
    ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = a) (t : Expr ζ ℓ 0),
      let lsFun : Param a → Level ℓ := fun i => ls[i.val]'(by omega)
      D ls = some t →
        (E[.nil] ⊢ t ≡ (h ▸ v₀ : Expr ζ a 0){lsFun} : (h ▸ ty₀ : Expr ζ a 0){lsFun}) := by
  subst h; exact hc

theorem expr_cast_trans {a b c n : Nat} (h₁ : a = b) (h₂ : b = c) (x : Expr ζ a n) :
    (h₂ ▸ (h₁ ▸ x : Expr ζ b n) : Expr ζ c n) = (h₁.trans h₂) ▸ x := by
  subst h₁; subst h₂; rfl

theorem level_cast_trans {a b c : Nat} (h₁ : a = b) (h₂ : b = c) (x : Level a) :
    (h₂ ▸ (h₁ ▸ x : Level b) : Level c) = (h₁.trans h₂) ▸ x := by
  subst h₁; subst h₂; rfl

theorem pred_cast2 {a b c : Nat} (hab : b = a) (hca : c = a) (hcb : c = b) (x : Expr ζ b 0)
    (Q : Expr ζ c 0 → Prop) (h : Q (hcb ▸ x)) : Q (hca ▸ (hab ▸ x : Expr ζ a 0)) := by
  subst hab; subst hcb; exact h

theorem level_pred_cast2 {a b c : Nat} (hcb : c = b) (hba : b = a) (hca : c = a) (x : Level c)
    (Q : Level a → Prop) (h : Q (hba ▸ (hcb ▸ x : Level b))) : Q (hca ▸ x) := by
  subst hcb; subst hba; exact h

theorem rule_typing_cast {a b : Nat} (h : b = a) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {dec : IndBlockDecor E η} {sSort : ι.SortIdx} {c : Fin (ι.allNctors sSort)}
    (hpsLenB : b = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    (hpsLenA : a = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1))
    {rhs₀ : Expr ζ b 0}
    (ht : let ls : Fin ι.nlevels → Level b := fun j =>
          if hop : dec.onlyProp then
            .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLenB; omega⟩
          else
            .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLenB; omega⟩
        let l : Level b :=
          if hop : dec.onlyProp then .zero
          else .param ⟨0, by simp [hop] at hpsLenB; omega⟩
        (E[.nil] ⊢ rhs₀ : Leap.EndStatement.publicRuleRedexPiType E η ls l dec sSort c) ∧
        (E[Leap.EndStatement.publicRuleRedexCtx E η ls l dec sSort c] ⊢
          rhs₀.wkClosed.apps (fun v => .var v) ≡
            Leap.EndStatement.publicRuleSaturatedRedex E η ls l dec sSort c :
          Leap.EndStatement.publicRuleRedexRet E η ls dec sSort c)) :
    let ls : Fin ι.nlevels → Level a := fun j =>
      if hop : dec.onlyProp then
        .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLenA; omega⟩
      else
        .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLenA; omega⟩
    let l : Level a :=
      if hop : dec.onlyProp then .zero
      else .param ⟨0, by simp [hop] at hpsLenA; omega⟩
    (E[.nil] ⊢ (h ▸ rhs₀ : Expr ζ a 0) : Leap.EndStatement.publicRuleRedexPiType E η ls l dec sSort c) ∧
    (E[Leap.EndStatement.publicRuleRedexCtx E η ls l dec sSort c] ⊢
      (h ▸ rhs₀ : Expr ζ a 0).wkClosed.apps (fun v => .var v) ≡
        Leap.EndStatement.publicRuleSaturatedRedex E η ls l dec sSort c :
      Leap.EndStatement.publicRuleRedexRet E η ls dec sSort c) := by
  subst h; exact ht

end RowCast

theorem nodup_of_decode {decodeName : U32 → Option Model.Name} :
    ∀ {psH : List U32} {psN : List Model.Name},
      List.Forall₂ (fun h nm => decodeName h = some nm) psH psN → psN.Nodup → psH.Nodup
  | _, _, .nil, _ => .nil
  | _, _, .cons hab hrest, hnd => by
    rw [List.nodup_cons] at hnd ⊢
    refine ⟨fun hmem => ?_, nodup_of_decode hrest hnd.2⟩
    obtain ⟨b, hb, hdb⟩ := List.Forall₂.mem_left hrest hmem
    rw [hab] at hdb
    cases hdb
    exact hnd.1 hb

/-- Row reading transport: `Model.RowReadsT P.E P.ρ (r.rename ν)` yields `RowReadsAsC` in
`predLogicalWorld` for every row `r ∈ C`. -/
theorem rowReadsT_to_rowReadsAsC {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {ps : List U32} {hnd : ps.Nodup} {u p : Bool}
    (hc : PhysWorldCoupled W g decodeName C)
    (hClosed : ConeRefsClosed C)
    {h : U32} {r : Model.Row} {d : DeclInfo}
    (hrC : r ∈ C) (hdec : decodeName h = some r.name)
    (hrow : PhysRowCoupled (nodesOfWorld W) (srcLevelsOfWorld W) decodeName d r)
    (hreads : Model.RowReadsT P.E P.ρ (r.rename ν)) :
    RowReadsAsC (predLogicalWorld P ν W g decodeName C hc.decodeInj ps hnd u p) d (handleOcc h) := by
  obtain ⟨rc, hndN, ty₀, u0, hco, hrd, hpt, hty, hden, hdef, hfor, hctor, hrec, hquot⟩ := hreads
  have hndD : d.params.Nodup := nodup_of_decode hrow.params hndN
  have hment : ∀ nm ∈ r.type.mentions, ∃ r' ∈ C, r'.name = nm :=
    fun nm hm => hClosed r hrC nm (List.mem_append_left _ hm)
  have hnat : TermHasNatTree r.type → NatLitInCone W g C decodeName :=
    fun hn => hc.natLitInCone ⟨r, hrC, .inl hn⟩
  have hstr : ∀ text, TermHasString text r.type → StrLitHeadsInCone W g C decodeName text :=
    fun text hs => hc.strLitInCone text ⟨r, hrC, .inl hs⟩
  refine ⟨rc, hndD, hrow.params.length_eq.symm ▸ ty₀, hrow.params.length_eq.symm ▸ u0,
    (predBindingTable_ref (P := P) (ν := ν) (g := g) (hdecodeInj := hc.decodeInj)
      ⟨r, hrC, rfl⟩ hdec).2.trans hco, ?_, ?_,
    typing_cast hrow.params.length_eq.symm hty, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine reads_to_exprDenotes (Ξ := .nil) (hndN := hndN) hc hrow.params hrow.ty hment
      (hc.coneLevelsScoped r hrC).1 hnat hstr (reads_cast_nil _ hrd)
  · exact (exprProjTeleOK_iff_projTeleOK hc hrow.ty hment).mpr
      (projTele_cast hrow.params.length_eq.symm hpt)
  · intro ℓ ls hlen
    obtain ⟨t, ht, htt⟩ := denote_cast (E := P.E) hrow.params.length_eq.symm
      (fun ls => P.ρ.denote rc ls) hden ls hlen
    exact ⟨t, (predBindingTable_denoteCoord_eq (P := P) (ν := ν) (g := g) (hdecodeInj := hc.decodeInj)
      rc ls).trans ht, htt⟩
  · -- definition
    intro val hints hk hsafe
    obtain ⟨vT, hT, hrk, hvt⟩ := hrow.kindDef val hints hk
    obtain ⟨hu, hp⟩ := hc.coneSafe r hrC
    obtain ⟨v₀, hrv, hpv, htv, hcv⟩ := hdef (vT.rename ν) hT
      (by simp [Model.Row.rename, Model.Kind.rename, hrk]) hu hp
    have hmv : ∀ nm ∈ vT.mentions, ∃ r' ∈ C, r'.name = nm := fun nm hm =>
      hClosed r hrC nm (List.mem_append_right _ (by rw [hrk]; exact hm))
    refine ⟨hrow.params.length_eq.symm ▸ v₀, ?_, ?_, typing_cast' hrow.params.length_eq.symm htv, ?_⟩
    · exact reads_to_exprDenotes (Ξ := .nil) (hndN := hndN) hc hrow.params hvt hmv
        ((hc.coneLevelsScoped r hrC).2.1 vT hT hrk)
        (fun hn => hc.natLitInCone ⟨r, hrC, .inr (by rw [hrk]; exact hn)⟩)
        (fun text hs => hc.strLitInCone text ⟨r, hrC, .inr (by rw [hrk]; exact hs)⟩) (reads_cast_nil _ hrv)
    · exact (exprProjTeleOK_iff_projTeleOK hc hvt hmv).mpr
        (projTele_cast hrow.params.length_eq.symm hpv)
    · intro ℓ ls hlen t lsF ht
      exact conv_cast (E := P.E) hrow.params.length_eq.symm (fun ls => P.ρ.denote rc ls) hcv ls hlen t
        ((predBindingTable_denoteCoord_eq (P := P) (ν := ν) (g := g) (hdecodeInj := hc.decodeInj)
          rc ls).symm.trans ht)
  · -- former
    intro np ni ctors rec refl nst all res idx hk
    obtain ⟨ctorsN, allN, resU, idxU, hrk, hctors, hall, hres, -⟩ :=
      hrow.kindFormer _ _ _ _ _ _ _ _ _ hk
    obtain ⟨ι, η, sSort, dec, hrc, hdec', hnp, hni, hallL, ⟨hct, hcco⟩, hrecc, hfx, hlvl, ⟨hEq, hLvl⟩⟩ :=
      hfor np.val ni.val (ctorsN.map ν.f) rec refl nst.val (allN.map ν.f) resU idxU
        (by simp [Model.Row.rename, Model.Kind.rename, hrk])
    have hctL : ctors.val.length = ι.nctors sSort := by rw [hctors.length_eq]; simpa using hct
    obtain ⟨ur, hur, hlink⟩ := physLevelTree_rawUnivEval hres
    have hLv := lvlDenotes_of_model hc.decodeInj hrow.params hlink hLvl
    refine ⟨ι, η, sSort, dec, hrc, hdec', hnp, hni, by rw [hall.length_eq]; simpa using hallL,
      ⟨hctL, fun j hj => ?_⟩, hrecc, hfx, hlvl, ⟨ur, hEq.trans hrow.params.length_eq.symm, hur,
        level_pred_cast2 hEq hrow.params.length_eq.symm _ _ (LvlDenotes d.params ur) hLv⟩⟩
    have hjN : j < ctorsN.length := hctors.length_eq ▸ hj
    have hget := List.Forall₂.getElem hctors j hj hjN
    have hC : ∃ r' ∈ C, r'.name = ctorsN[j] := hClosed r hrC _
      (List.mem_append_right _ (by rw [hrk]; exact List.mem_append_left _ (List.getElem_mem _)))
    obtain ⟨hres', hco'⟩ := predBindingTable_ref (P := P) (ν := ν) (g := g)
      (hdecodeInj := hc.decodeInj) hC hget
    refine ⟨_, hres', hco'.trans ?_⟩
    have h2 := hcco j (by simpa using hjN)
    simp only [List.getElem_map] at h2
    exact h2
  · -- constructor
    intro ind np nf hk
    obtain ⟨indN, hrk, hdi⟩ := hrow.kindCtor ind np nf hk
    obtain ⟨ι, η, sSort, c, hrc, hci, hnp, hnf, hw⟩ :=
      hctor (ν.f indN) np.val nf.val (by simp [Model.Row.rename, Model.Kind.rename, hrk])
    have hC : ∃ r' ∈ C, r'.name = indN := hClosed r hrC indN
      (List.mem_append_right _ (by rw [hrk]; simp [Model.Kind.refs]))
    obtain ⟨hres', hco'⟩ := predBindingTable_ref (P := P) (ν := ν) (g := g)
      (hdecodeInj := hc.decodeInj) hC hdi
    refine ⟨ι, η, sSort, c, _, hrc, hres', hco'.trans hci, hnp, hnf, fun hz huniq hi dec hdec => ?_⟩
    obtain ⟨hEq, hwt⟩ := hw hz huniq hi dec hdec
    refine ⟨hEq.trans hrow.params.length_eq.symm, ?_⟩
    exact pred_cast2 (Q := fun x => Leap.SessionTheory.WrittenCtorTele Layered.Session.index P.E η
      (Layered.Session.tableT (predBindingTable P ν g decodeName C hc.decodeInj))
      (Layered.Session.nodesV (nodesOfWorld W)) d.ty sSort c hi dec x)
      hrow.params.length_eq.symm (hEq.trans hrow.params.length_eq.symm) hEq ty₀
      (writtenCtorTele_of_tree hc hrow.ty hwt)
  · -- recursor
    intro np ni nm nmin rules k ind hk
    obtain ⟨rulesM, indN, hrk, hdi, hrules⟩ := hrow.kindRec np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, hpsLen', hrc, hdec', hindc, hnp, hni, hnm, hnmin, hkk, hrr⟩ :=
      hrec np.val ni.val nm.val nmin.val (rulesM.map (·.rename ν)) k (ν.f indN)
        (by simp [Model.Row.rename, Model.Kind.rename, hrk])
    have hrefs : ∀ nm', nm' ∈ r.kind.refs → ∃ r' ∈ C, r'.name = nm' := fun nm' hm =>
      hClosed r hrC nm' (List.mem_append_right _ hm)
    obtain ⟨hresI, hcoI⟩ := predBindingTable_ref (P := P) (ν := ν) (g := g)
      (hdecodeInj := hc.decodeInj) (hrefs indN (by rw [hrk]; simp [Model.Kind.refs])) hdi
    refine ⟨ι, η, sSort, dec, _, hrow.params.length_eq.trans hpsLen', hrc, hdec', hresI,
      hcoI ▸ hindc, hnp, hni, hnm, hnmin, hkk, ?_⟩
    intro ls l rl hrl
    obtain ⟨rm, hrm, hctor, hnf, hrhs⟩ := List.Forall₂.mem_left hrules hrl
    obtain ⟨c, rhs₀, hnfc, hcm, hrd', hpt', htyc⟩ := hrr (rm.rename ν) (List.mem_map_of_mem hrm)
    obtain ⟨hresC, hcoC⟩ := predBindingTable_ref (P := P) (ν := ν) (g := g)
      (hdecodeInj := hc.decodeInj)
      (hrefs rm.ctor (by
        rw [hrk]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨rm, hrm, List.mem_cons_self ..⟩))) hctor
    have hmr : ∀ nm' ∈ rm.rhs.mentions, ∃ r' ∈ C, r'.name = nm' := fun nm' hm =>
      hrefs nm' (by
        rw [hrk]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨rm, hrm, List.mem_cons_of_mem _ hm⟩))
    have hty2 := rule_typing_cast (E := P.E) hrow.params.length_eq.symm hpsLen'
      (hrow.params.length_eq.trans hpsLen') htyc
    refine ⟨c, _, hrow.params.length_eq.symm ▸ rhs₀, hnf.trans hnfc, hresC, hcoC ▸ hcm, ?_, ?_,
      hty2.1, hty2.2⟩
    · exact reads_to_exprDenotes (Ξ := .nil) (hndN := hndN) hc hrow.params hrhs hmr
        ((hc.coneLevelsScoped r hrC).2.2 _ _ _ _ _ _ _ hrk rm hrm)
        (fun hn => hc.natLitInCone ⟨r, hrC, .inr (by rw [hrk]; exact ⟨rm, hrm, hn⟩)⟩)
        (fun text hs => hc.strLitInCone text ⟨r, hrC, .inr (by rw [hrk]; exact ⟨rm, hrm, hs⟩)⟩)
        (reads_cast_nil _ hrd')
    · exact (exprProjTeleOK_iff_projTeleOK hc hrhs hmr).mpr
        (projTele_cast hrow.params.length_eq.symm hpt')
  · -- quotient
    intro q hk
    obtain ⟨qk, fam, eqName, hrk, h1, h2, h3, h4⟩ := hrow.kindQuot q hk
    obtain ⟨η, g1, g2, g3, g4⟩ :=
      hquot qk (ν.f fam) (ν.f eqName) (by simp [Model.Row.rename, Model.Kind.rename, hrk])
    exact ⟨η, fun hq => g1 (h1.mp hq), fun hq => g2 (h2.mp hq), fun hq => g3 (h3.mp hq),
      fun hq => g4 (h4.mp hq)⟩

/-- Every `Nat` / `Bool` authorized native operation in `restrictWorld W (keepOfCone C decodeName)`
has `Model.Native.VerifiedClosed` in `P.E` (discharged by `Layered.Stateful.Native.native_verify_verifiedClosed`
over the packed receipt). -/
def ConeNativeVerified (P : Model.Pred) (ν : Model.Renaming) (W : Layered.Nbe.World)
    (g : GenContextC) (decodeName : U32 → Option Model.Name) (C : List Model.Row)
    (hc : PhysWorldCoupled W g decodeName C) : Prop :=
  let B := predBindingTable P ν g decodeName C hc.decodeInj
  (∃ cname op, (restrictWorld W (keepOfCone C decodeName)).ClassIs cname .Definition ∧
      W.natOp cname = some op ∧ W.authorized cname) →
  ∃ (Pe : Model.Native.Peano P.E) (Bl : Option (Model.Native.Bools P.E)),
    (∀ k : Nat, litN P.E B k = some (Pe.lit k)) ∧
    (∀ b, (restrictWorld W (keepOfCone C decodeName)).ReservedSafe W.known.bool_true b →
      ∃ Bl₀ bocc brc, Bl = some Bl₀ ∧ B.resolve b = some bocc ∧ B.coord bocc = some brc ∧
        denoteCoord (ℓ := 0) P.E B brc List.nil = some Bl₀.tt) ∧
    (∀ b, (restrictWorld W (keepOfCone C decodeName)).ReservedSafe W.known.bool_false b →
      ∃ Bl₀ bocc brc, Bl = some Bl₀ ∧ B.resolve b = some bocc ∧ B.coord bocc = some brc ∧
        denoteCoord (ℓ := 0) P.E B brc List.nil = some Bl₀.ff) ∧
    ∀ cname op occ rc,
      (restrictWorld W (keepOfCone C decodeName)).ClassIs cname .Definition →
      W.natOp cname = some op → W.authorized cname →
      B.resolve cname = some occ → B.coord occ = some rc →
      ∃ hOp : Expr P.ζ 0 0,
        denoteCoord (ℓ := 0) P.E B rc List.nil = some hOp ∧
        Model.Native.VerifiedClosed Pe Bl (opToNatBinOp op) hOp

/-! ### 5. Headline `WorldAgreesC` assembly (`worldAgreesC_of_hosts`) -/

/-- Footprint resolution lemma (0 sorry!): every safe declaration in `CFootprint` of the masked
world `restrictWorld W (keepOfCone C decodeName)` belongs to `C`, hence resolves in `predBindingTable`. -/
theorem resolvesSafeFoot_of_keep {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {K : U32 → Prop}
    (hc : PhysWorldCoupled W g decodeName C) :
    ∀ n d,
      CFootprint (restrictWorld W (keepOfCone C decodeName)) g K n →
      (restrictWorld W (keepOfCone C decodeName)).decl n = some d →
      d.Safe →
      ∃ occ, (predBindingTable P ν g decodeName C hc.decodeInj).resolve n = some occ := by
  intro n d _ hdecl _
  unfold restrictWorld at hdecl
  cases hk : keepOfCone C decodeName n with
  | false => simp [hk] at hdecl
  | true =>
    refine ⟨handleOcc n, ?_⟩
    change (if keepOfCone C decodeName n = true then some (handleOcc n) else none) = some (handleOcc n)
    simp [hk]

/-- **Headline Host Bridge Theorem:** given `(P : Model.Pred, ν : Model.Renaming)` hosting a
`ConeRefsClosed` cone `C` coupled to `W` (with `ConeNativeVerified`), the masked world
`restrictWorld W (keepOfCone C decodeName)` satisfies `WorldAgreesC` with `predLogicalWorld`. -/
theorem worldAgreesC_of_hosts {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {K : U32 → Prop} {ps : List U32} {hnd : ps.Nodup} {u p : Bool}
    (hc : PhysWorldCoupled W g decodeName C)
    (hHosts : Model.Hosts P ν C) (hClosed : ConeRefsClosed C)
    (hNatVer : ConeNativeVerified P ν W g decodeName C hc) :
    WorldAgreesC (restrictWorld W (keepOfCone C decodeName)) g K
      (predLogicalWorld P ν W g decodeName C hc.decodeInj ps hnd u p) := by
  let Wm := restrictWorld W (keepOfCone C decodeName)
  let L := predLogicalWorld P ν W g decodeName C hc.decodeInj ps hnd u p
  refine
    { declSound := ?_
      resolveSafe := ?_
      resolvesSafeFoot := resolvesSafeFoot_of_keep hc
      spellingsAgree := ?_
      knownMatch := ⟨hc.knownMatch.nat, hc.knownMatch.nat_zero, hc.knownMatch.nat_succ,
        hc.knownMatch.string, hc.knownMatch.string_of_list, hc.knownMatch.char_,
        hc.knownMatch.char_of_nat, hc.knownMatch.list, hc.knownMatch.list_nil,
        hc.knownMatch.list_cons, hc.knownMatch.bool_true, hc.knownMatch.bool_false,
        hc.knownMatch.eager_reduce, hc.knownMatch.and_⟩
      nodesAgree := fun e nd hnd => by simpa [L, predLogicalWorld, Wm, restrictWorld, nodesOfWorld_u32] using hnd
      nodesAgreeInv := fun e nd hnd => by simpa [L, predLogicalWorld, Wm, restrictWorld, nodesOfWorld_u32] using hnd
      ctorCoordKind := ?_
      srcLevelsAgree := fun l lv hlv => by simpa [L, predLogicalWorld, Wm, restrictWorld, srcLevelsOfWorld_u32] using hlv
      levelsAgree := hc.levelsAgree
      reservedBuiltins := ?_
      nativeSound := ?_
      propProjMotiveOK := fun η dec hdec => by
        have hst := P.denotes.propProj η dec hdec P.wf P.pre HeadRen.id Layered.Check.EnvMap.id rfl
        have hmap : dec.mapHead (E₂ := P.E) HeadRen.id = dec := by
          cases dec with | mk ctorPerm srcFields onlyProp =>
          simp only [IndBlockDecor.mapHead]
          congr 1
          funext s c
          exact Metalean.Ctx.mapHead_id (srcFields s c)
        exact hmap ▸ hst }
  · -- declSound
    intro n d occ hdecl hres
    change (if keepOfCone C decodeName n = true then some (handleOcc n) else none) = some occ at hres
    cases hk : keepOfCone C decodeName n with
    | false => simp [hk] at hres
    | true =>
      simp only [hk, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
      obtain ⟨d', hd', hrow⟩ := hc.coneRow n r hrC hdec
      have hdEq : d' = d := by
        simp only [restrictWorld, hk, ↓reduceIte] at hdecl
        rw [hd'] at hdecl; exact Option.some.inj hdecl
      subst hdEq
      exact rowReadsT_to_rowReadsAsC hc hClosed hrC hdec hrow
        (P.denotes.reads (r.rename ν) (hHosts r hrC))
  · -- resolveSafe
    intro n occ hres
    change (if keepOfCone C decodeName n = true then some (handleOcc n) else none) = some occ at hres
    cases hk : keepOfCone C decodeName n with
    | false => simp [hk] at hres
    | true =>
      obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
      obtain ⟨d, hd, hrow⟩ := hc.coneRow n r hrC hdec
      obtain ⟨hu, hp⟩ := hc.coneSafe r hrC
      exact ⟨d, by simp [restrictWorld, hk, hd], ⟨hrow.unsafeEq.trans hu, hrow.partialEq.trans hp⟩⟩
  · -- spellingsAgree
    intro sp hsp
    cases hgr : g.resolve sp with
    | none =>
      change (match g.resolve sp with | some h => if keepOfCone C decodeName h = true then some (handleOcc h) else none | none => none) = none
      simp [hgr]
    | some n =>
      cases hk : keepOfCone C decodeName n with
      | false =>
        simp only [restrictWorld, hk, Bool.false_eq_true, ↓reduceIte]
        change (match g.resolve sp with | some h => if keepOfCone C decodeName h = true then some (handleOcc h) else none | none => none) = none
        simp [hgr, hk]
      | true =>
        obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
        obtain ⟨d, hd, hrow⟩ := hc.coneRow n r hrC hdec
        obtain ⟨hu, hp⟩ := hc.coneSafe r hrC
        have hsafe : d.unsafe_ = false ∧ d.partial_ = false :=
          ⟨hrow.unsafeEq.trans hu, hrow.partialEq.trans hp⟩
        simp only [restrictWorld, hk, ↓reduceIte, hd, hsafe, and_self]
        refine ⟨handleOcc n, ?_, ?_⟩
        · change (if keepOfCone C decodeName n = true then some (handleOcc n) else none) = some (handleOcc n)
          simp [hk]
        · change (match g.resolve sp with | some h => if keepOfCone C decodeName h = true then some (handleOcc h) else none | none => none) = some (handleOcc n)
          simp [hgr, hk]
  · -- ctorCoordKind
    intro n d occ ι η sSort c hdecl hres hco
    change (if keepOfCone C decodeName n = true then some (handleOcc n) else none) = some occ at hres
    cases hk : keepOfCone C decodeName n with
    | false => simp [hk] at hres
    | true =>
      simp only [hk, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
      obtain ⟨d', hd', hrow⟩ := hc.coneRow n r hrC hdec
      have hdEq : d' = d := by
        simp only [restrictWorld, hk, ↓reduceIte] at hdecl
        rw [hd'] at hdecl; exact Option.some.inj hdecl
      subst hdEq
      have hco' : P.ρ.coord (ν.f r.name) = some (.ctor η sSort c) := by
        rw [← predBindingTable_coord_eq (P := P) (ν := ν) (g := g) (hdecodeInj := hc.decodeInj) hrC hdec]
        exact hco
      obtain ⟨parent, np, nf, hrk⟩ := P.denotes.ctorKind (r.rename ν) (hHosts r hrC) η sSort c hco'
      have horig : ∃ indN, r.kind = .ctor indN np nf := by
        cases hkk : r.kind <;> simp [Model.Row.rename, Model.Kind.rename, hkk] at hrk
        rcases hrk with ⟨_, rfl, rfl⟩
        exact ⟨_, rfl⟩
      obtain ⟨indN, hrk'⟩ := horig
      obtain ⟨ind, np', nf', hdk, _, _, _⟩ := hrow.kindCtorRev indN np nf hrk'
      exact ⟨ind, np', nf', hdk⟩
  · -- reservedBuiltins (0 sorry!)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n d hgr hdecl hsafe
      simp only [restrictWorld] at hdecl
      cases hk : keepOfCone C decodeName n with
      | false => simp [hk] at hdecl
      | true =>
        simp only [hk, ↓reduceIte] at hdecl
        obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
        have hrn : r.name = `Nat := by
          have h1 := hc.spellingsDecode `Nat (by decide) n hgr
          rw [hdec] at h1; exact Option.some.inj h1
        have hmem : `Nat ∈ P.rows.map (·.name) := List.mem_map.mpr
          ⟨r.rename ν, hHosts r hrC, by simp [Model.Row.rename, hrn, ν.fixed `Nat (by decide)]⟩
        obtain ⟨natT, zeroT, succT, hNat, hZero, hSucc, hZty, hSty⟩ := P.denotes.reserved.nat hmem
        obtain ⟨⟨hZ, dZ, hgrZ, hdZ, hsZ⟩, ⟨hS, dS, hgrS, hdS, hsS⟩⟩ :=
          hc.natCtorsResolved n d hgr hdecl hsafe
        have hLitNat := predBindingTable_litC_eq (P := P) (ν := ν) hc (by decide) (by decide) hgr hdecl hsafe (List.nil : List (Level 0))
        have hLitN := predBindingTable_litN_eq (P := P) (ν := ν) hc hgrZ hdZ hsZ hgrS hdS hsS hZero hSucc
        refine ⟨natT, hLitNat.trans hNat, fun k => ?_⟩
        refine ⟨Nat.rec (motive := fun _ => Expr P.ζ 0 0) zeroT (fun _ acc => .app succT acc) k, hLitN k, ?_⟩
        have ⟨_, hπTy⟩ := hSty.regular
        have ⟨⟨_, hD⟩, ⟨_, hB⟩⟩ := Defeq.forallE_inv hπTy
        induction k with
        | zero => exact hZty
        | succ k ih =>
          have hApp := Defeq.appDF hD hB hSty ih (hB.inst_congr ih)
          rw [Expr.inst_wk] at hApp
          exact hApp
    · intro n d hgr hdecl hsafe
      simp only [restrictWorld] at hdecl
      cases hk : keepOfCone C decodeName n with
      | false => simp [hk] at hdecl
      | true =>
        simp only [hk, ↓reduceIte] at hdecl
        obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
        have hrn : r.name = `Nat.zero := by
          have h1 := hc.spellingsDecode `Nat.zero (by decide) n hgr
          rw [hdec] at h1; exact Option.some.inj h1
        have hmem : `Nat.zero ∈ P.rows.map (·.name) := List.mem_map.mpr
          ⟨r.rename ν, hHosts r hrC, by simp [Model.Row.rename, hrn, ν.fixed `Nat.zero (by decide)]⟩
        obtain ⟨t, ht⟩ := P.denotes.reserved.zero hmem
        exact ⟨t, (predBindingTable_litC_eq (P := P) (ν := ν) hc (by decide) (by decide) hgr hdecl hsafe List.nil).trans ht⟩
    · intro n d hgr hdecl hsafe
      simp only [restrictWorld] at hdecl
      cases hk : keepOfCone C decodeName n with
      | false => simp [hk] at hdecl
      | true =>
        simp only [hk, ↓reduceIte] at hdecl
        obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
        have hrn : r.name = `Nat.succ := by
          have h1 := hc.spellingsDecode `Nat.succ (by decide) n hgr
          rw [hdec] at h1; exact Option.some.inj h1
        have hmem : `Nat.succ ∈ P.rows.map (·.name) := List.mem_map.mpr
          ⟨r.rename ν, hHosts r hrC, by simp [Model.Row.rename, hrn, ν.fixed `Nat.succ (by decide)]⟩
        obtain ⟨t, ht⟩ := P.denotes.reserved.succ hmem
        exact ⟨t, (predBindingTable_litC_eq (P := P) (ν := ν) hc (by decide) (by decide) hgr hdecl hsafe List.nil).trans ht⟩
    · intro n d hgr hdecl hsafe
      simp only [restrictWorld] at hdecl
      cases hk : keepOfCone C decodeName n with
      | false => simp [hk] at hdecl
      | true =>
        simp only [hk, ↓reduceIte] at hdecl
        obtain ⟨r, hrC, hdec⟩ := keepOfCone_eq_true_iff.mp hk
        have hrn : r.name = `Bool := by
          have h1 := hc.spellingsDecode `Bool (by decide) n hgr
          rw [hdec] at h1; exact Option.some.inj h1
        have hmem : `Bool ∈ P.rows.map (·.name) := List.mem_map.mpr
          ⟨r.rename ν, hHosts r hrC, by simp [Model.Row.rename, hrn, ν.fixed `Bool (by decide)]⟩
        obtain ⟨boolT, bt, bf, hBool, hBt, hBf, hBtty, hBfty⟩ := P.denotes.reserved.bool hmem
        obtain ⟨⟨hT, dT, hgrT, hdT, hsT⟩, ⟨hF, dF, hgrF, hdF, hsF⟩⟩ :=
          hc.boolCtorsResolved n d hgr hdecl hsafe
        exact ⟨boolT, bt, bf,
          (predBindingTable_litC_eq (P := P) (ν := ν) hc (by decide) (by decide) hgr hdecl hsafe List.nil).trans hBool,
          (predBindingTable_litC_eq (P := P) (ν := ν) hc (by decide) (by decide) hgrT hdT hsT List.nil).trans hBt,
          (predBindingTable_litC_eq (P := P) (ν := ν) hc (by decide) (by decide) hgrF hdF hsF List.nil).trans hBf,
          hBtty, hBfty⟩
  · -- nativeSound: discharged directly via `Layered.Stateful.Native.worldAgrees_nativeSound_of_verified`!
    intro cname op x y r occ rc hcls hnop hauth
    obtain ⟨Pe, Bl, hLit, hBT, hBF, hVer⟩ := hNatVer ⟨cname, op, hcls, hnop, hauth⟩
    exact worldAgrees_nativeSound_of_verified (W := Wm) (L := L) (P := Pe) (Bl := Bl)
      hLit hBT hBF hVer cname op x y r occ rc hcls hnop hauth

/-! ### 6. Direct end-consumer corollaries (`Flush`, `Declare`, `Inductive`, `Query`) -/

/-- Every name a decoded model term mentions is the decoding of a name its physical term mentions. -/
private theorem tree_mentions_names {W : Layered.Nbe.World} {decodeName : U32 → Option Model.Name}
    {e : U32} {t : Model.Term} (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t) :
    ∀ nm ∈ t.mentions, ∃ c, decodeName c = some nm ∧ CTermNames W.node e c := by
  induction ht with
  | bound _ | free _ | natLit _ | strLit _ => intro nm hm; simp [Model.Term.mentions] at hm
  | sort _ _ => intro nm hm; simp [Model.Term.mentions] at hm
  | const h hd _ =>
    intro nm hm
    simp only [Model.Term.mentions, List.mem_singleton] at hm
    subst hm
    rw [nodesOfWorld_u32] at h
    exact ⟨_, hd, .const h⟩
  | app h _ _ ihf iha =>
    intro nm hm
    rw [nodesOfWorld_u32] at h
    simp only [Model.Term.mentions, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨c, hc, hn⟩ := ihf nm hm; exact ⟨c, hc, .appL h hn⟩
    · obtain ⟨c, hc, hn⟩ := iha nm hm; exact ⟨c, hc, .appR h hn⟩
  | lam h _ _ ihd ihb =>
    intro nm hm
    rw [nodesOfWorld_u32] at h
    simp only [Model.Term.mentions, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨c, hc, hn⟩ := ihd nm hm; exact ⟨c, hc, .lamDom h hn⟩
    · obtain ⟨c, hc, hn⟩ := ihb nm hm; exact ⟨c, hc, .lamBody h hn⟩
  | pi h _ _ ihd ihb =>
    intro nm hm
    rw [nodesOfWorld_u32] at h
    simp only [Model.Term.mentions, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨c, hc, hn⟩ := ihd nm hm; exact ⟨c, hc, .piDom h hn⟩
    · obtain ⟨c, hc, hn⟩ := ihb nm hm; exact ⟨c, hc, .piBody h hn⟩
  | letE h _ _ _ iht ihv ihb =>
    intro nm hm
    rw [nodesOfWorld_u32] at h
    simp only [Model.Term.mentions, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · obtain ⟨c, hc, hn⟩ := iht nm hm; exact ⟨c, hc, .letTy h hn⟩
    · obtain ⟨c, hc, hn⟩ := ihv nm hm; exact ⟨c, hc, .letVal h hn⟩
    · obtain ⟨c, hc, hn⟩ := ihb nm hm; exact ⟨c, hc, .letBody h hn⟩
  | proj h hd _ ihs =>
    intro nm hm
    rw [nodesOfWorld_u32] at h
    simp only [Model.Term.mentions, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨_, hd, .projOwner h⟩
    · obtain ⟨c, hc, hn⟩ := ihs nm hm; exact ⟨c, hc, .projRecv h hn⟩

/-- A decoded model term with a `Nat` literal comes from a physical term with one. -/
theorem tree_hasNat {W : Layered.Nbe.World} {decodeName : U32 → Option Model.Name}
    {e : U32} {t : Model.Term} (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t) :
    TermHasNatTree t → Layered.Check.CTermHasNat W.node e := by
  induction ht with
  | natLit h => intro _; rw [nodesOfWorld_u32] at h; exact .nat h
  | app h _ _ ihf iha =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasNatTree] at hn
    rcases hn with hn | hn
    · exact .appL h (ihf hn)
    · exact .appR h (iha hn)
  | lam h _ _ ihd ihb =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasNatTree] at hn
    rcases hn with hn | hn
    · exact .lamDom h (ihd hn)
    · exact .lamBody h (ihb hn)
  | pi h _ _ ihd ihb =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasNatTree] at hn
    rcases hn with hn | hn
    · exact .piDom h (ihd hn)
    · exact .piBody h (ihb hn)
  | letE h _ _ _ iht ihv ihb =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasNatTree] at hn
    rcases hn with hn | hn | hn
    · exact .letTy h (iht hn)
    · exact .letVal h (ihv hn)
    · exact .letBody h (ihb hn)
  | proj h _ _ ihs =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasNatTree] at hn
    exact .projRecv h (ihs hn)
  | _ => intro hn; simp [TermHasNatTree, Model.TermHasNatTree] at hn

/-- A decoded model term with a `String` literal comes from a physical term with one. -/
theorem tree_hasStr {W : Layered.Nbe.World} {decodeName : U32 → Option Model.Name}
    {e : U32} {t : Model.Term} (ht : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t) :
    TermHasStrTree t → Layered.Check.CTermHasStr W.node e := by
  induction ht with
  | strLit h => intro _; rw [nodesOfWorld_u32] at h; exact .str h
  | app h _ _ ihf iha =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasStrTree] at hn
    rcases hn with hn | hn
    · exact .appL h (ihf hn)
    · exact .appR h (iha hn)
  | lam h _ _ ihd ihb =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasStrTree] at hn
    rcases hn with hn | hn
    · exact .lamDom h (ihd hn)
    · exact .lamBody h (ihb hn)
  | pi h _ _ ihd ihb =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasStrTree] at hn
    rcases hn with hn | hn
    · exact .piDom h (ihd hn)
    · exact .piBody h (ihb hn)
  | letE h _ _ _ iht ihv ihb =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasStrTree] at hn
    rcases hn with hn | hn | hn
    · exact .letTy h (iht hn)
    · exact .letVal h (ihv hn)
    · exact .letBody h (ihb hn)
  | proj h _ _ ihs =>
    intro hn; rw [nodesOfWorld_u32] at h; simp only [TermHasStrTree] at hn
    exact .projRecv h (ihs hn)
  | _ => intro hn; simp [TermHasStrTree, Model.TermHasStrTree] at hn

/-- Decoding along an injective `decodeName` keeps distinct parameters distinct. -/
private theorem nodup_decoded {decodeName : U32 → Option Model.Name}
    (hinj : ∀ h₁ h₂ nm, decodeName h₁ = some nm → decodeName h₂ = some nm → h₁ = h₂) :
    ∀ {psH : List U32} {psN : List Model.Name},
      List.Forall₂ (fun h nm => decodeName h = some nm) psH psN → psH.Nodup → psN.Nodup
  | _, _, .nil, _ => .nil
  | _, _, .cons hab hrest, hnd => by
    rw [List.nodup_cons] at hnd ⊢
    refine ⟨fun hmem => ?_, nodup_decoded hinj hrest hnd.2⟩
    obtain ⟨a, ha, hda⟩ := List.Forall₂.mem_left hrest.flip hmem
    exact hnd.1 (by rw [hinj _ _ _ hab hda]; exact ha)

/-- The `String` literal support kept in the cone keeps the string builtins `W.known` resolves. -/
theorem stringKnownKept_of_cone {W : Layered.Nbe.World} {g : GenContextC}
    {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    (hc : PhysWorldCoupled W g decodeName C) (hS : StrLitInCone W g C decodeName) :
    StringKnownKept W (keepOfCone C decodeName) := by
  have key : ∀ sp ∈ ([`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons,
      `Nat, `Nat.zero, `Nat.succ] : List Model.Name), ∀ n, g.resolve sp = some n →
      keepOfCone C decodeName n = true := fun sp hsp n hn => by
    obtain ⟨h, d, hr, -, -, hk⟩ := hS sp hsp
    rw [hn] at hr; cases hr; exact hk
  exact ⟨fun n hn => key `String (by decide) n (by rw [← hc.knownMatch.string]; exact hn),
    fun n hn => key `String.ofList (by decide) n (by rw [← hc.knownMatch.string_of_list]; exact hn),
    fun n hn => key `Char (by decide) n (by rw [← hc.knownMatch.char_]; exact hn),
    fun n hn => key `Char.ofNat (by decide) n (by rw [← hc.knownMatch.char_of_nat]; exact hn),
    fun n hn => key `List (by decide) n (by rw [← hc.knownMatch.list]; exact hn),
    fun n hn => key `List.nil (by decide) n (by rw [← hc.knownMatch.list_nil]; exact hn),
    fun n hn => key `List.cons (by decide) n (by rw [← hc.knownMatch.list_cons]; exact hn)⟩

private theorem subst_nil_tele {ζ : Sigs} {ℓ : Nat} (e : Expr ζ ℓ 0) :
    e.subst (LocalContext.nil : Leap.EndStatement.LocalContext ζ ℓ 0 0).letSubst = e := by
  have heq : (LocalContext.nil : Leap.EndStatement.LocalContext ζ ℓ 0 0).letSubst = Subst.id := funext fun v => v.elim0
  rw [heq, Expr.subst_id]

private theorem defeq_cast_cancel {ζ : Sigs} {E : Env ζ} {a b : Nat} (h : b = a) {x T : Expr ζ b 0}
    {y : Expr ζ a 0} (hx : E[.nil] ⊢ x ≡ (h.symm ▸ y : Expr ζ b 0) : T) :
    E[.nil] ⊢ (h ▸ x : Expr ζ a 0) ≡ y : (h ▸ T : Expr ζ a 0) := by
  subst h; exact hx

private theorem defeq_cast_sort_cancel {ζ : Sigs} {E : Env ζ} {a b : Nat} (h : b = a) {x : Expr ζ b 0}
    {y : Expr ζ a 0} {u : Level b} (hx : E[.nil] ⊢ x ≡ (h.symm ▸ y : Expr ζ b 0) : .sort u) :
    E[.nil] ⊢ (h ▸ x : Expr ζ a 0) ≡ y : .sort (h ▸ u) := by
  subst h; exact hx

private theorem level_zero_cast {a b : Nat} (h : b = a) : (h ▸ (Level.zero : Level b) : Level a) = .zero := by
  subst h; rfl

/-- End-to-end constant checking bridge (feeds `WorkerSoundP.worker_declDerivesCert_sound` and `Declare.quotient_declare_sim`):
a worker certificate for a safe declaration `d` in `W` gives `Model.ConstCheckEv` in any host
`(P, ν)` of a `ConeRefsClosed` cone `C` that holds every safe name `d` mentions and, when `d` has a
`Nat` or `String` literal, the constants that literal reads through. The route is
`declDerivesCert_restrict` → `DeclDerivesCert.metalean_sound` on `predLogicalWorld` (with
`worldAgreesC_of_hosts`) → `exprDenotes_to_reads`; the uniqueness clause of `TypedReads` uses
`reads_to_exprDenotes`, whose level, literal and mention side conditions come from
`safeTerm_of_infer_full` / `safeTerm_of_checkValue` and `PhysWorldCoupled`. -/
theorem constCheckEv_of_derives {P : Model.Pred} {ν : Model.Renaming} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {C : List Model.Row}
    {d : env.Decl} {valH : Option U32} {sig : Model.Signature} {val : Option Model.Term}
    {isThm : Bool}
    (hc : PhysWorldCoupled W g decodeName C)
    (hHosts : Model.Hosts P ν C) (hClosed : ConeRefsClosed C)
    (hKeepClosed : KeepClosed W (keepOfCone C decodeName))
    (hNatVer : ConeNativeVerified P ν W g decodeName C hc)
    (hcert : Layered.Check.DeclDerivesCert W d valH isThm)
    (hndH : d.params.val.Nodup)
    (hps : List.Forall₂ (fun h nm => decodeName h = some nm) d.params.val sig.params)
    (hty : PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName d.ty sig.type)
    (hnoFreeTy : NoFree W.node d.ty)
    (hmentionsTy : ∀ c dc, CTermNames W.node d.ty c → W.decl c = some dc → dc.Safe →
      ∃ r ∈ C, decodeName c = some r.name)
    (hnatTy : Layered.Check.CTermHasNat W.node d.ty → NatLitInCone W g C decodeName)
    (hstrTy : Layered.Check.CTermHasStr W.node d.ty → StrLitInCone W g C decodeName)
    (hvalMatch : match valH, val with
      | none, none => True
      | some vh, some vt =>
          PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName vh vt ∧
          NoFree W.node vh ∧
          (∀ c dc, CTermNames W.node vh c → W.decl c = some dc → dc.Safe →
            ∃ r ∈ C, decodeName c = some r.name) ∧
          (Layered.Check.CTermHasNat W.node vh → NatLitInCone W g C decodeName) ∧
          (Layered.Check.CTermHasStr W.node vh → StrLitInCone W g C decodeName)
      | _, _ => False) :
    Nonempty (Model.ConstCheckEv P (sig.rename ν) (val.map (·.rename ν)) isThm) := by
  obtain ⟨Δ, τ, u, -, hunsafe, hΔps, hinf, -, -, hvalD⟩ := id hcert
  have hsafeTy : SafeTerm W d.params.val d.ty := by
    rw [← hΔps]; exact safeTerm_of_infer_full hunsafe hinf
  have hsafeV : ∀ v, valH = some v → SafeTerm W d.params.val v := fun v hv => by
    rw [← hΔps]; exact safeTerm_of_checkValue hunsafe hinf (hvalD v hv)
  have hkeepOf : ∀ e, SafeTerm W d.params.val e →
      (∀ c dc, CTermNames W.node e c → W.decl c = some dc → dc.Safe → ∃ r ∈ C, decodeName c = some r.name) →
      ∀ c, CTermNames W.node e c → keepOfCone C decodeName c = true := fun e hs hm c hc' => by
    obtain ⟨dc, hd, hsf⟩ := hs.1 c hc'
    obtain ⟨r, hrC, hdec⟩ := hm c dc hc' hd hsf
    exact keepOfCone_eq_true_iff.mpr ⟨r, hrC, hdec⟩
  have hmentOf : ∀ e t, PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName e t →
      SafeTerm W d.params.val e →
      (∀ c dc, CTermNames W.node e c → W.decl c = some dc → dc.Safe → ∃ r ∈ C, decodeName c = some r.name) →
      ∀ nm ∈ t.mentions, ∃ r ∈ C, r.name = nm := fun e t ht hs hm nm hnm => by
    obtain ⟨c, hdc, hcn⟩ := tree_mentions_names ht nm hnm
    obtain ⟨dc, hd, hsf⟩ := hs.1 c hcn
    obtain ⟨r, hrC, hdr⟩ := hm c dc hcn hd hsf
    exact ⟨r, hrC, Option.some.inj (hdr.symm.trans hdc)⟩
  have hvalFacts : ∀ vh, valH = some vh → ∃ vt, val = some vt ∧
      PhysTermTree (nodesOfWorld W) (srcLevelsOfWorld W) decodeName vh vt ∧
      NoFree W.node vh ∧
      (∀ c dc, CTermNames W.node vh c → W.decl c = some dc → dc.Safe →
        ∃ r ∈ C, decodeName c = some r.name) ∧
      (Layered.Check.CTermHasNat W.node vh → NatLitInCone W g C decodeName) ∧
      (Layered.Check.CTermHasStr W.node vh → StrLitInCone W g C decodeName) := by
    intro vh hv
    subst hv
    cases val with
    | none => cases hvalMatch
    | some vt => exact ⟨vt, rfl, hvalMatch⟩
  have hvalH : ∀ vt, val = some vt → ∃ vh, valH = some vh := by
    intro vt hv
    subst hv
    cases valH with
    | none => cases hvalMatch
    | some vh => exact ⟨vh, rfl⟩
  have hstrKeep : ∀ hstr : StringKnownKept W (keepOfCone C decodeName),
      StringKnownKept W (fun n => keepOfCone C decodeName n || (W.decl n).isNone) := fun hs =>
    ⟨fun n hn => by simp [hs.1 n hn], fun n hn => by simp [hs.2.1 n hn],
     fun n hn => by simp [hs.2.2.1 n hn], fun n hn => by simp [hs.2.2.2.1 n hn],
     fun n hn => by simp [hs.2.2.2.2.1 n hn], fun n hn => by simp [hs.2.2.2.2.2.1 n hn],
     fun n hn => by simp [hs.2.2.2.2.2.2 n hn]⟩
  have hcert' := declDerivesCert_restrict hKeepClosed.or_isNone (knownKept_of_coupled hc) hcert hnoFreeTy
    (fun c hc' => by simp [hkeepOf _ hsafeTy hmentionsTy c hc'])
    (fun hs => hstrKeep (stringKnownKept_of_cone hc (hstrTy hs)))
    (fun v hv => by
      obtain ⟨vt, -, -, hnf, hmn, -, hstr⟩ := hvalFacts v hv
      exact ⟨hnf, fun c hc' => by simp [hkeepOf v (hsafeV v hv) hmn c hc'],
        fun hs => hstrKeep (stringKnownKept_of_cone hc (hstr hs))⟩)
  rw [restrictWorld_keep_or_isNone] at hcert'
  have hsound := Layered.Check.DeclDerivesCert.metalean_sound hcert' (g := g)
    (let k := hc.knownMatch; ⟨k.nat, k.nat_zero, k.nat_succ, k.string, k.string_of_list, k.char_, k.char_of_nat,
      k.list, k.list_nil, k.list_cons, k.bool_true, k.bool_false, k.eager_reduce, k.and_⟩)
  have hndN : sig.params.Nodup := nodup_decoded hc.decodeInj hps hndH
  obtain ⟨lv, ty', hden, -, htyp, hprop, -, huniq, hvals⟩ :=
    hsound (predLogicalWorld P ν W g decodeName C hc.decodeInj d.params.val hndH false false)
      (worldAgreesC_of_hosts hc hHosts hClosed hNatVer) rfl rfl
  have hlen : d.params.val.length = sig.params.length := hps.length_eq
  have hmentT := hmentOf _ _ hty hsafeTy hmentionsTy
  have hlvT : sig.type.LevelsIn sig.params := physTermTree_levelsIn hps hty hsafeTy.2.1
  refine ⟨{ hnd := hndN, A := hlen ▸ ty', u := hlen ▸ lv, tyOk := ⟨?_, ?_, ?_⟩, prop := ?_, valOk := ?_ }⟩
  · have hr := exprDenotes_to_reads (Ξ := .nil) (hndN := hndN) hc hps hty hden
    rw [tele_nil_cast] at hr
    exact hr
  · change P.E[.nil] ⊢ (hlen ▸ ty' : Expr P.ζ sig.params.length 0).subst (LocalContext.nil).letSubst :
      .sort (hlen ▸ lv)
    rw [subst_nil_tele]
    exact typing_cast hlen htyp
  · intro r' hr'
    change P.E[.nil] ⊢ (hlen ▸ ty' : Expr P.ζ sig.params.length 0).subst (LocalContext.nil).letSubst ≡
      r'.subst (LocalContext.nil).letSubst : .sort (hlen ▸ lv)
    rw [subst_nil_tele]; erw [subst_nil_tele]
    have hd2 := reads_to_exprDenotes (Ξ := .nil) (hndH := hndH) (hndN := hndN) hc hps hty hmentT hlvT
      (fun hn => hnatTy (tree_hasNat hty hn))
      (fun text hs => (hstrTy (tree_hasStr hty (termHasString_to_tree hs))).toHeads text)
      (reads_cast_nil hlen hr')
    exact defeq_cast_sort_cancel hlen (huniq _ hd2)
  · intro ht
    rw [hprop ht]
    exact level_zero_cast hlen
  · intro vTree hvT
    cases hv : val with
    | none => rw [hv] at hvT; cases hvT
    | some vt =>
      rw [hv] at hvT
      cases hvT
      obtain ⟨vh, hvh⟩ := hvalH vt hv
      obtain ⟨vt', hvt', hpt, -, hmn, hnat, hstr⟩ := hvalFacts vh hvh
      rw [hv] at hvt'
      cases hvt'
      obtain ⟨v', hdenV, -, htypV, -, -, huniqV⟩ := hvals vh hvh
      have hmentV := hmentOf _ _ hpt (hsafeV vh hvh) hmn
      have hlvV : vt.LevelsIn sig.params := physTermTree_levelsIn hps hpt (hsafeV vh hvh).2.1
      refine ⟨hlen ▸ v', ?_, ?_, ?_⟩
      · have hr := exprDenotes_to_reads (Ξ := .nil) (hndN := hndN) hc hps hpt hdenV
        rw [tele_nil_cast] at hr
        exact hr
      · change P.E[.nil] ⊢ (hlen ▸ v' : Expr P.ζ sig.params.length 0).subst (LocalContext.nil).letSubst :
          (hlen ▸ ty' : Expr P.ζ sig.params.length 0)
        rw [subst_nil_tele]
        exact typing_cast' hlen htypV
      · intro r' hr'
        change P.E[.nil] ⊢ (hlen ▸ v' : Expr P.ζ sig.params.length 0).subst (LocalContext.nil).letSubst ≡
          r'.subst (LocalContext.nil).letSubst : (hlen ▸ ty' : Expr P.ζ sig.params.length 0)
        rw [subst_nil_tele]; erw [subst_nil_tele]
        have hd2 := reads_to_exprDenotes (Ξ := .nil) (hndH := hndH) (hndN := hndN) hc hps hpt hmentV hlvV
          (fun hn => hnat (tree_hasNat hpt hn))
          (fun text hs => (hstr (tree_hasStr hpt (termHasString_to_tree hs))).toHeads text)
          (reads_cast_nil hlen hr')
        exact defeq_cast_cancel hlen (huniqV _ hd2)

/-- End-to-end query bridge helper (feeds `Query.query_answer_{whnf,infer,defEq}_sound`):
given `P : Model.Pred` with `P.rows = Model.logical es` and `ConeRefsClosed (Model.logical es)`,
establishes `WorldAgreesC` at `C = Model.logical es` and `ν = .id` for any query parameter list `ps`. -/
theorem query_worldAgreesC_of_pred {P : Model.Pred} {W : Layered.Nbe.World}
    {g : GenContextC} {decodeName : U32 → Option Model.Name} {es : List Model.Entry}
    {K : U32 → Prop} {ps : List U32} {hnd : ps.Nodup}
    (hP : P.rows = Model.logical es)
    (hc : PhysWorldCoupled W g decodeName (Model.logical es))
    (hClosed : ConeRefsClosed (Model.logical es))
    (hNatVer : ConeNativeVerified P .id W g decodeName (Model.logical es) hc) :
    WorldAgreesC (restrictWorld W (keepOfCone (Model.logical es) decodeName)) g K
      (predLogicalWorld P .id W g decodeName (Model.logical es) hc.decodeInj ps hnd false false) :=
  worldAgreesC_of_hosts hc
    (fun r hr => by rw [Model.Row.rename_id, hP]; exact hr)
    hClosed hNatVer

end Layered.Stateful.HostBridge
