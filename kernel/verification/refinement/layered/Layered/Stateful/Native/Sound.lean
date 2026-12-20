import Model.ProofParts
import Layered.Check.VerifierEngineP
import Layered.Check.VerifierSchemaP
import Layered.Check.StrengthenCore
import Layered.Stateful.Native.FixOps
import Layered.Check.VerdictProvenance
import Layered.Check.VerifierCalls
import Layered.Check.VerifierOpFrameP
import Layered.Check.VerifierLevelP
import Layered.Check.VerifierNatRows
import Layered.Check.RowClausesMapHead
import Layered.Check.RowNodesCongr
import Layered.Check.InductiveBridge
import Layered.Session.DeclsCut
import LeapRefinement.Transfer.Twin.ProjectionReplay

/-!
# Native Arithmetic Verifier Bridge — End-to-End `NativeMatch → WorldAgreesC.nativeSound`

Assembles the 14 per-operation verifiers (`PrimRec`, `DecideFuel`, `FixOps`) into the
end-to-end discharge of `WorldAgreesC.nativeSound`:

1. `opToNatBinOp`: exact bijection between `Kernel.native.Op` and `Model.Native.NatBinOp`,
   with `tableFn_table_eq_bitsTable`.
2. `verifier_op_soundP`: dispatches Twin `native.Verifier.op` across all 14 operations
   and constructs `Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp` from dependency
   `VerifiedClosed` witnesses (using `v.next.val + 338 < 2 ^ 32`, discharged from `next = 0`
   inside `native_verify_verifiedClosed`).
3. Twin-to-source transfers (`native_spelling_srcP`, `native_boolean_srcP`,
   `native_Closure_of_srcP`) and `closure_of_in_footprint`: every handle returned by
   `native.Closure.get` on `Closure.of` lies in `DefWalk`, hence in `CFootprint` and retained
   safe rows of the masked world.
4. `verifier_init_state_world`: initializes `VState` (with `next = 0`) and `VWorld` from
   Twin `Engine.without_native`, `Terms.succ 0`, and `native.boolean`.
5. `native_verify_verifiedClosed` and `nativeMatch_verifiedClosed`: strong induction on
   `NatBinOp.rank` and structural induction over `NativeMatch` (`.run` / `.grow` / `.shrink`)
   producing `Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp` at the consumer head.
6. `worldAgrees_nativeSound_of_verified`: turns `VerifiedClosed` into the exact
   `WorldAgreesC.nativeSound` obligation via `Model.Native.verified_of_closed` and
   `Model.Native.verified_eq`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Leap.Host Leap.Host.Occurrence Leap.Host.PureRun Leap.Statement
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

open scoped Model.ProofParts

/-! ### 1. Exact bijection `native.Op ↔ Model.Native.NatBinOp` -/

/-- Exact bijection from extracted `Kernel.native.Op` to `Model.Native.NatBinOp`. -/
def opToNatBinOp : native.Op → NatBinOp
  | .Add        => .add
  | .Sub        => .sub
  | .Mul        => .mul
  | .Pow        => .pow
  | .Div        => .div
  | .Mod        => .mod
  | .Gcd        => .gcd
  | .Beq        => .beq
  | .Ble        => .ble
  | .Land       => .land
  | .Lor        => .lor
  | .Xor        => .xor
  | .ShiftLeft  => .shiftLeft
  | .ShiftRight => .shiftRight

theorem tableFn_table_eq_bitsTable {op : native.Op} {arr : Array Bool 4#usize}
    (hop : op = .Land ∨ op = .Lor ∨ op = .Xor)
    (htab : native.table op = Result.ok arr) :
    tableFn arr = (opToNatBinOp op).bitsTable := by
  funext u v
  rcases hop with rfl | rfl | rfl <;>
    simp only [native.table, Result.ok.injEq] at htab <;>
    subst htab <;>
    cases u <;> cases v <;>
    rfl

private theorem op_of_prefix_val {suffix : String}
    (short : suffix.length ≤ 990)
    (ascii : suffix.toList.all (fun c => decide (c.toNat < 128)) = true) :
    (toStr ("Nat." ++ suffix)).val =
      [78#u8, 97#u8, 116#u8, 46#u8] ++ (toStr suffix).val := by
  have fit : ("Nat." ++ suffix).length ≤ 1000 := by
    rw [String.length_append]
    change 4 + suffix.length ≤ 1000
    omega
  have asciiTail c (hc : c ∈ suffix.toList) : c.toNat < 128 :=
    of_decide_eq_true (List.all_eq_true.mp ascii c hc)
  have asciiFull c (hc : c ∈ ("Nat." ++ suffix).toList) : c.toNat < 128 := by
    rw [String.toList_append] at hc
    rcases List.mem_append.mp hc with left | right
    · exact of_decide_eq_true (List.all_eq_true.mp
        (by decide : "Nat.".toList.all (fun c => decide (c.toNat < 128)) = true) c left)
    · exact asciiTail c right
  apply List.map_injective_iff.mpr (fun (a b : U8) h => UScalar.eq_of_val_eq h)
  rw [List.map_append, Layered.Check.toStr_ascii (Layered.Check.lit_fits _ fit) asciiFull,
    Layered.Check.toStr_ascii (Layered.Check.lit_fits _ (by omega)) asciiTail,
    String.toList_append, List.map_append]
  rfl

theorem op_of_tail {suffix : String}
    (short : suffix.length ≤ 990)
    (ascii : suffix.toList.all (fun c => decide (c.toNat < 128)) = true) :
    Str.Insts.CoreOpsIndexIndex.index core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexStrStr
      (toStr ("Nat." ++ suffix)) { start := 4#usize } = .ok (toStr suffix) := by
  let full := toStr ("Nat." ++ suffix)
  have printed : full.val = [78#u8, 97#u8, 116#u8, 46#u8] ++ (toStr suffix).val :=
    op_of_prefix_val short ascii
  change (do
    let tail ← StdModel.strGet { start := 4#usize, «end» := full.len } full
    match tail with | none => Result.fail .panic | some value => Result.ok value) = .ok (toStr suffix)
  have endVal : full.len.val = full.val.length := rfl
  have startAt : (4#usize : Usize).val = 4 := by decide
  have charAt : StdModel.charBoundary full 4 = true := by
    unfold StdModel.charBoundary
    rw [printed]
    by_cases empty : (toStr suffix).val = []
    · simp [empty]
    · have hlen : 4 ≠ ([78#u8, 97#u8, 116#u8, 46#u8] ++ (toStr suffix).val).length := by simp [empty]
      rw [ite_eq_right hlen, List.getElem?_append_right (by decide : [78#u8, 97#u8, 116#u8, 46#u8].length ≤ 4)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self]
      cases atByte : (toStr suffix).val[0]? with
      | none =>
        have outside := List.getElem?_eq_none_iff.mp atByte
        exact (empty (List.length_eq_zero_iff.mp (by omega))).elim
      | some b =>
        have mem : b ∈ (toStr suffix).val := List.mem_of_getElem? atByte
        have natMem : b.val ∈ ((toStr suffix).val.map (·.val)) := List.mem_map_of_mem mem
        rw [Layered.Check.toStr_ascii (Layered.Check.lit_fits _ (by omega))
          (fun c hc => of_decide_eq_true (List.all_eq_true.mp ascii c hc))] at natMem
        obtain ⟨c, hc, eq⟩ := List.mem_map.mp natMem
        exact decide_eq_true (Or.inl (eq ▸ of_decide_eq_true (List.all_eq_true.mp ascii c hc)))
  have after : StdModel.charBoundary full full.val.length = true := by
    simp [StdModel.charBoundary]
  have startLe : 4 ≤ full.val.length := by simp [printed]
  let extracted : Str :=
    .from ((full.val.take full.len.val).drop (4#usize : Usize).val) (by
      have bounded := full.property
      simp only [List.length_drop, List.length_take]
      omega)
  have read : StdModel.strGet { start := 4#usize, «end» := full.len } full = .ok (some extracted) := by
    unfold StdModel.strGet
    split
    · rfl
    · rename_i invalid
      exact (invalid (by simp [endVal, startAt, startLe, charAt, after])).elim
  have hstep : (do
    let tail ← StdModel.strGet { start := 4#usize, «end» := full.len } full
    match tail with | none => Result.fail .panic | some value => Result.ok value) = .ok extracted := by
    rw [read]
    exact Leap.Host.Accessors.bind_ok_of (x := Result.ok (some extracted)) rfl
  rw [hstep]
  apply congrArg Result.ok
  apply Slice.ext
  simp [extracted, Slice.from_val, endVal, startAt, printed]

theorem op_of_starts {suffix : String}
    (short : suffix.length ≤ 990)
    (ascii : suffix.toList.all (fun c => decide (c.toNat < 128)) = true) :
    core.slice.Slice.starts_with core.cmp.PartialEqU8 (toStr ("Nat." ++ suffix))
      (Array.to_slice (Array.make 4#usize ([78#u8, 97#u8, 116#u8, 46#u8]))) = .ok true := by
  simp only [core.slice.Slice.starts_with, Layered.Check.to_slice_make_val,
    op_of_prefix_val short ascii, List.length_append, Nat.le_add_right, ↓reduceIte]
  simp [List.zip_cons_cons, List.allM, pure, liftFun2, core.cmp.impls.PartialEqU8.eq]

theorem op_of_prefix_len : core.str.Str.len (toStr "Nat.") = .ok 4#usize := by
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  have bytes := Layered.Check.toStr_ascii (s := "Nat.") (Layered.Check.lit_fits _ (by decide)) (by simp)
  simpa [Slice.len] using congrArg List.length bytes

theorem op_of_str_eq {a b : String}
    (ha : a.toByteArray.size ≤ U32.max) (hb : b.toByteArray.size ≤ U32.max) :
    Str.Insts.CoreCmpPartialEqStr.eq (toStr a) (toStr b) = .ok (decide (a = b)) := by
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, Layered.Check.toStr_eq_iff ha hb]

private theorem op_of_spelling (dep : native.Op) {text : Str}
    (h : dep.spelling = Result.ok text) : native.Op.of text = Result.ok (some dep) := by
  have step : ∀ (suffix : String) (op : native.Op),
      suffix.length ≤ 990 →
      suffix.toList.all (fun c => decide (c.toNat < 128)) = true →
      (if decide (suffix = "add") = true then Result.ok (some native.Op.Add)
       else if decide (suffix = "sub") = true then Result.ok (some native.Op.Sub)
       else if decide (suffix = "mul") = true then Result.ok (some native.Op.Mul)
       else if decide (suffix = "pow") = true then Result.ok (some native.Op.Pow)
       else if decide (suffix = "div") = true then Result.ok (some native.Op.Div)
       else if decide (suffix = "mod") = true then Result.ok (some native.Op.Mod)
       else if decide (suffix = "gcd") = true then Result.ok (some native.Op.Gcd)
       else if decide (suffix = "beq") = true then Result.ok (some native.Op.Beq)
       else if decide (suffix = "ble") = true then Result.ok (some native.Op.Ble)
       else if decide (suffix = "land") = true then Result.ok (some native.Op.Land)
       else if decide (suffix = "lor") = true then Result.ok (some native.Op.Lor)
       else if decide (suffix = "xor") = true then Result.ok (some native.Op.Xor)
       else if decide (suffix = "shiftLeft") = true then Result.ok (some native.Op.ShiftLeft)
       else if decide (suffix = "shiftRight") = true then Result.ok (some native.Op.ShiftRight)
       else Result.ok none) = Result.ok (some op) →
      native.Op.of (toStr ("Nat." ++ suffix)) = Result.ok (some op) := by
    intro suffix op hlen hascii hres
    unfold native.Op.of
    rw [core.str.Str.as_bytes]
    erw [bind_ok]
    simp only [lift, bind_ok, op_of_starts hlen hascii, op_of_prefix_len, op_of_tail hlen hascii,
      ↓reduceIte]
    have hsf : suffix.toByteArray.size ≤ U32.max := Layered.Check.lit_fits _ (by omega)
    have hEq : ∀ (lit : String), lit.length ≤ 16 →
        Str.Insts.CoreCmpPartialEqStr.eq (toStr suffix) (toStr lit) =
          Result.ok (decide (suffix = lit)) :=
      fun lit hl => op_of_str_eq hsf (Layered.Check.lit_fits lit (by omega))
    rw [hEq "add" (by decide), bind_ok, hEq "sub" (by decide), bind_ok,
        hEq "mul" (by decide), bind_ok, hEq "pow" (by decide), bind_ok,
        hEq "div" (by decide), bind_ok, hEq "mod" (by decide), bind_ok,
        hEq "gcd" (by decide), bind_ok, hEq "beq" (by decide), bind_ok,
        hEq "ble" (by decide), bind_ok, hEq "land" (by decide), bind_ok,
        hEq "lor" (by decide), bind_ok, hEq "xor" (by decide), bind_ok,
        hEq "shiftLeft" (by decide), bind_ok, hEq "shiftRight" (by decide), bind_ok]
    exact hres
  cases dep <;> simp only [native.Op.spelling, Result.ok.injEq] at h <;> subst h
  · exact step "add" .Add (by decide) (by decide) (by simp)
  · exact step "sub" .Sub (by decide) (by decide) (by simp)
  · exact step "mul" .Mul (by decide) (by decide) (by simp)
  · exact step "pow" .Pow (by decide) (by decide) (by simp)
  · exact step "div" .Div (by decide) (by decide) (by simp)
  · exact step "mod" .Mod (by decide) (by decide) (by simp)
  · exact step "gcd" .Gcd (by decide) (by decide) (by simp)
  · exact step "beq" .Beq (by decide) (by decide) (by simp)
  · exact step "ble" .Ble (by decide) (by decide) (by simp)
  · exact step "land" .Land (by decide) (by decide) (by simp)
  · exact step "lor" .Lor (by decide) (by decide) (by simp)
  · exact step "xor" .Xor (by decide) (by decide) (by simp)
  · exact step "shiftLeft" .ShiftLeft (by decide) (by decide) (by simp)
  · exact step "shiftRight" .ShiftRight (by decide) (by decide) (by simp)

private theorem op_of_strOfString_eq_toStr {s : String} {text : Str} {op : native.Op}
    (hderef : StdModel.strOfString s = Result.ok text)
    (hop : native.Op.of text = Result.ok (some op)) : text = toStr s := by
  have hlen : text.val.length ≤ 14 := by
    unfold native.Op.of at hop
    obtain ⟨bytes, hbytes, hop1⟩ := bind_eq_ok hop
    obtain ⟨_, _, hop2⟩ := bind_eq_ok hop1
    obtain ⟨started, _, hop3⟩ := bind_eq_ok hop2
    by_cases hst : started = true
    · simp only [hst, ↓reduceIte] at hop3
      obtain ⟨i, hi, hop4⟩ := bind_eq_ok hop3
      obtain ⟨tail, hslice, hop5⟩ := bind_eq_ok hop4
      have hiEq : i = 4#usize := Result.ok_injective (hi.symm.trans op_of_prefix_len)
      subst hiEq
      have hdrop : text.val.length = 4 + tail.val.length := by
        change (do
          let res ← StdModel.strGet { start := 4#usize, «end» := text.len } text
          match res with | none => Result.fail .panic | some sub => Result.ok sub) = Result.ok tail at hslice
        unfold StdModel.strGet at hslice
        split at hslice
        · rename_i hcond
          simp only [bind_ok] at hslice
          cases Result.ok_injective hslice
          have hle4 : 4 ≤ text.val.length := by
            simp only [Slice.len] at hcond
            have : (4#usize : Usize).val ≤ text.val.length := by omega
            simpa using this
          have h4val : (4#usize : Usize).val = 4 := by decide
          have hlenVal : text.len.val = text.val.length := rfl
          simp only [Slice.from_val, hlenVal, h4val, List.take_length, List.length_drop]
          omega
        · simp at hslice
      have htailLe : tail.val.length ≤ 10 := by
        have hlitLe : ∀ (lit : String), lit.length ≤ 10 →
            lit.toList.all (fun c => decide (c.toNat < 128)) = true →
            (toStr lit).val.length ≤ 10 := by
          intro lit hl hasc
          have hb := Layered.Check.toStr_ascii (Layered.Check.lit_fits _ (by omega))
            (fun c hc => of_decide_eq_true (List.all_eq_true.mp hasc c hc))
          have := congrArg List.length hb
          simp only [List.length_map] at this
          simpa [String.length_toList] using this.le.trans hl
        have hstrEq : ∀ (a b : Str) (r : Bool), Str.Insts.CoreCmpPartialEqStr.eq a b = Result.ok r →
            r = true → a = b := by
          intro a b r h hr
          subst hr
          simp only [Str.Insts.CoreCmpPartialEqStr.eq, Result.ok.injEq, decide_eq_true_eq] at h
          exact h
        have hstep : ∀ (lit : String) (op0 : native.Op) (rest : Result (Option native.Op)),
            lit.length ≤ 10 →
            lit.toList.all (fun c => decide (c.toNat < 128)) = true →
            (do let b ← Str.Insts.CoreCmpPartialEqStr.eq tail (toStr lit)
                if b = true then Result.ok (some op0) else rest) = Result.ok (some op) →
            (rest = Result.ok (some op) → tail.val.length ≤ 10) →
            tail.val.length ≤ 10 := by
          intro lit op0 rest hl hasc h hrest
          obtain ⟨b, hb, h⟩ := bind_eq_ok h
          by_cases hbt : b = true
          · rw [hstrEq _ _ _ hb hbt]; exact hlitLe lit hl hasc
          · simp only [hbt] at h; exact hrest h
        refine hstep "add" .Add _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "sub" .Sub _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "mul" .Mul _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "pow" .Pow _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "div" .Div _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "mod" .Mod _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "gcd" .Gcd _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "beq" .Beq _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "ble" .Ble _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "land" .Land _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "lor" .Lor _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "xor" .Xor _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "shiftLeft" .ShiftLeft _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        refine hstep "shiftRight" .ShiftRight _ (by decide) (by decide) hop5 (fun hop5 => ?_)
        cases Result.ok_injective hop5
      omega
    · simp only [hst] at hop3
      cases Result.ok_injective hop3
  have hsFits : s.toByteArray.size ≤ U32.max := by
    unfold StdModel.strOfString at hderef
    dsimp only at hderef
    split at hderef
    · cases Result.ok_injective hderef
      have hsz : s.toByteArray.size = s.toByteArray.toList.length := by
        rw [ByteArray.size, ← Array.length_toList]
        exact (congrArg List.length (Leap.Refinement.Terms.byteArray_toList_eq_data_toList s.toByteArray)).symm
      simp only [Slice.from_val, List.length_map] at hlen
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      omega
    · simp at hderef
  exact (Layered.Check.strOfString_eq_toStr hderef hsFits).mpr rfl

private theorem op_deps_mem {op : native.Op} {deps : Slice native.Op}
    (hdeps : op.dependencies = Result.ok deps) :
    ∀ dep, (dep ∈ deps.val ↔ opToNatBinOp dep ∈ (opToNatBinOp op).deps) := by
  cases op <;>
    simp only [native.Op.dependencies, Result.ok.injEq] at hdeps <;>
    subst hdeps <;>
    intro dep <;> cases dep <;>
    simp [opToNatBinOp, NatBinOp.deps, Std.Array.to_slice, Std.Array.empty, Array.make]

/-! ### 2. Twin `native.Verifier.op` → `Model.Native.VerifiedClosed` -/

/-- Dependency map for `verifier_op_soundP`: every dependency operation `dep` whose spelling
resolves to `d` in closure `c` is already verified (with zero universe parameters, established
by its recursive `native.verify` run), yielding both `DenotesHead L d 0 hD` and `VerifiedClosed`. -/
def DepsVerified (L : LogicalWorld) (P : Peano L.E) (Bl : Option (Bools L.E))
    (c : native.Closure) (op : native.Op) : Prop :=
  ∀ (dep : native.Op) (text : Str) (d : U32),
    opToNatBinOp dep ∈ (opToNatBinOp op).deps →
    native.Op.spelling dep = Result.ok text →
    native.Closure.get c text = Result.ok (some d) →
    ∃ hD : Expr L.ζ 0 0, DenotesHead L d 0 hD ∧ VerifiedClosed P Bl (opToNatBinOp dep) hD

/-- Helper: `DenotesHead` is functional on `n` and `k`. -/
theorem DenotesHead.unique {L : LogicalWorld} {n : U32} {k : Nat} {h₁ h₂ : Expr L.ζ 0 0}
    (h1 : DenotesHead L n k h₁) (h2 : DenotesHead L n k h₂) : h₁ = h₂ := by
  obtain ⟨o₁, rc₁, hr₁, hc₁, hd₁⟩ := h1
  obtain ⟨o₂, rc₂, hr₂, hc₂, hd₂⟩ := h2
  rw [hr₁] at hr₂; cases hr₂
  rw [hc₁] at hc₂; cases hc₂
  rw [hd₁] at hd₂; exact Option.some.inj hd₂

/-- Complete 14-op Twin dispatch: given `VState`, `VWorld`, `ClosureInFootprint`, and `DepsVerified`,
any returning Twin `native.Verifier.op v op n v.en.env c` producing `(some (), w)` yields
`Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp`. -/
theorem verifier_op_soundP {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : native.Op} {n : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hst : VState G Δ v) (hW : VWorld v S_drop g K₀ L P Bl)
    (hfoot : CFootprint (maskedNatFree v S_drop) g K₀ n) (hkept : S_drop n = false)
    (hsafeOp : ∀ d, (maskedNatFree v S_drop).decl n = some d → d.Safe)
    (hparamsOp : ∀ d, (maskedNatFree v S_drop).decl n = some d → d.params = [])
    (hhead : DenotesHead L n 0 hOp)
    (hclos : ClosureInFootprint v S_drop g K₀ c)
    (hSafeClos : ∀ text d row, native.Closure.get c text = .ok (some d) →
      (maskedNatFree v S_drop).decl d = some row → row.Safe)
    (hdeps : DepsVerified L P Bl c op)
    (hnext : v.next.val + 338 < 2 ^ 32)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (hcall : (Twin.Body.Kernel.native.Verifier.op v op n v.en.env c).eval
      (Twin.Body.Kernel.native.Verifier.op v op n v.en.env c).entry q = .ok ((some (), w), rest)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ VerifiedClosed P Bl (opToNatBinOp op) hOp := by
  rw [Twin.Body.Kernel.native.Verifier.op.eq_body] at hcall
  cases op with
  | Add =>
    obtain ⟨G', hst', hext, -, hsch⟩ :=
      verifier_add_soundP hst hW hfoot hkept hhead (by omega) legal hcall
    exact ⟨G', hst', hext, .add hsch⟩
  | Sub =>
    obtain ⟨G', hPred, hst', hext, -, hsch⟩ :=
      verifier_sub_soundP hst hW hfoot hkept hhead hclos (by omega) legal hcall
    exact ⟨G', hst', hext, .sub hsch⟩
  | Mul =>
    obtain ⟨opt, hget, hcall⟩ := body_bind_lift_ok hcall
    cases opt with
    | none =>
      have hok := (body_lift_ok hcall).1
      cases (Prod.mk.inj (Result.ok_injective hok)).1
    | some val =>
      have hsp : native.Op.spelling .Add = Result.ok (toStr "Nat.add") := rfl
      have hmem : opToNatBinOp .Add ∈ (opToNatBinOp .Mul).deps := by simp [opToNatBinOp, NatBinOp.deps]
      obtain ⟨hAdd, hhAdd, hvAdd⟩ := hdeps .Add _ val hmem hsp hget
      obtain ⟨hfVal, hkVal⟩ := hclos _ _ hget
      obtain ⟨G', hst', hext, -, hsch⟩ :=
        verifier_power_soundP hst hW hfoot hkept hfVal hkVal hhead hhAdd (by omega) legal hcall
      exact ⟨G', hst', hext, .mul hvAdd hsch⟩
  | Pow =>
    obtain ⟨opt, hget, hcall⟩ := body_bind_lift_ok hcall
    cases opt with
    | none =>
      have hok := (body_lift_ok hcall).1
      cases (Prod.mk.inj (Result.ok_injective hok)).1
    | some val =>
      have hsp : native.Op.spelling .Mul = Result.ok (toStr "Nat.mul") := rfl
      have hmem : opToNatBinOp .Mul ∈ (opToNatBinOp .Pow).deps := by simp [opToNatBinOp, NatBinOp.deps]
      obtain ⟨hMul, hhMul, hvMul⟩ := hdeps .Mul _ val hmem hsp hget
      obtain ⟨hfVal, hkVal⟩ := hclos _ _ hget
      obtain ⟨G', hst', hext, -, hsch⟩ :=
        verifier_power_soundP hst hW hfoot hkept hfVal hkVal hhead hhMul (by omega) legal hcall
      exact ⟨G', hst', hext, .pow hvMul hsch⟩
  | ShiftLeft =>
    obtain ⟨opt, hget, hcall⟩ := body_bind_lift_ok hcall
    cases opt with
    | none =>
      have hok := (body_lift_ok hcall).1
      cases (Prod.mk.inj (Result.ok_injective hok)).1
    | some val =>
      have hsp : native.Op.spelling .Mul = Result.ok (toStr "Nat.mul") := rfl
      have hmem : opToNatBinOp .Mul ∈ (opToNatBinOp .ShiftLeft).deps := by simp [opToNatBinOp, NatBinOp.deps]
      obtain ⟨hMul, hhMul, hvMul⟩ := hdeps .Mul _ val hmem hsp hget
      obtain ⟨hfVal, hkVal⟩ := hclos _ _ hget
      obtain ⟨G', hst', hext, -, hsch⟩ :=
        verifier_shift_left_soundP hst hW hfoot hkept hfVal hkVal hhead hhMul (by omega) legal hcall
      exact ⟨G', hst', hext, .shl hvMul hsch⟩
  | ShiftRight =>
    obtain ⟨opt, hget, hcall⟩ := body_bind_lift_ok hcall
    cases opt with
    | none =>
      have hok := (body_lift_ok hcall).1
      cases (Prod.mk.inj (Result.ok_injective hok)).1
    | some val =>
      have hsp : native.Op.spelling .Div = Result.ok (toStr "Nat.div") := rfl
      have hmem : opToNatBinOp .Div ∈ (opToNatBinOp .ShiftRight).deps := by simp [opToNatBinOp, NatBinOp.deps]
      obtain ⟨hDiv, hhDiv, hvDiv⟩ := hdeps .Div _ val hmem hsp hget
      obtain ⟨hfVal, hkVal⟩ := hclos _ _ hget
      obtain ⟨G', hst', hext, -, hsch⟩ :=
        verifier_shift_right_soundP hst hW hfoot hkept hfVal hkVal hhead hhDiv (by omega) legal hcall
      exact ⟨G', hst', hext, .shr hvDiv hsch⟩
  | Beq =>
    obtain ⟨G', B, hB, hst', hext, -, hsch⟩ :=
      verifier_beq_soundP hst hW hfoot hkept hhead (by omega) legal hcall
    exact ⟨G', hst', hext, .beq hB hsch⟩
  | Ble =>
    obtain ⟨G', B, hB, hst', hext, -, hsch⟩ :=
      verifier_ble_soundP hst hW hfoot hkept hhead (by omega) legal hcall
    exact ⟨G', hst', hext, .ble hB hsch⟩
  | Div =>
    obtain ⟨opt, hget, hcall⟩ := body_bind_lift_ok hcall
    cases opt with
    | none =>
      have hok := (body_lift_ok hcall).1
      cases (Prod.mk.inj (Result.ok_injective hok)).1
    | some goId =>
      obtain ⟨hfGo, hkGo⟩ := hclos _ _ hget
      obtain ⟨G', B, Lh, Fh, hGo, hEntry, f, l, ble, bleH, hB, hst', hext, -,
        -, -, -, -, -, -, -, hEntH, hsubGet, hsubH, hbleGet, hbleH, hFuel, hDite, hDec, hRec⟩ :=
        verifier_fuel_recursion_soundP hst hW hclos hfGo hkGo hfoot hkept (by omega) legal hcall
      obtain ⟨hSub', hhSub', hvSub⟩ :=
        hdeps .Sub _ f.sub (by simp [opToNatBinOp, NatBinOp.deps]) rfl hsubGet
      obtain ⟨hBle', hhBle', hvBle⟩ :=
        hdeps .Ble _ ble (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbleGet
      rw [DenotesHead.unique hhSub' hsubH] at hvSub
      rw [DenotesHead.unique hhBle' hbleH] at hvBle
      rw [DenotesHead.unique hEntH hhead] at hRec
      exact ⟨G', hst', hext, .div hB hvSub hvBle hFuel hDite hDec hRec⟩
  | Mod =>
    obtain ⟨G', B, Lh, Fh, hGo, hCore, sub, ble, bleH, hB, hst', hext, -,
      hsubGet, hsubH, hbleGet, hbleH, hFuel, hDite, hDec, hRec, hMod⟩ :=
      verifier_modulo_soundP hst hW hfoot hkept hhead hclos (by omega) legal hcall
    obtain ⟨hSub', hhSub', hvSub⟩ :=
      hdeps .Sub _ sub (by simp [opToNatBinOp, NatBinOp.deps]) rfl hsubGet
    obtain ⟨hBle', hhBle', hvBle⟩ :=
      hdeps .Ble _ ble (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbleGet
    rw [DenotesHead.unique hhSub' hsubH] at hvSub
    rw [DenotesHead.unique hhBle' hbleH] at hvBle
    exact ⟨G', hst', hext, .mod hB hvSub hvBle hFuel hDite hDec hRec hMod⟩
  | Gcd =>
    obtain ⟨G', B, Lh, Fh, Xh, modId, beqId, hMod, hPrf, hG, hB, hst', hext, -,
      hmodGet, hmodH, hbeqGet, hbeqH, hFuel, hFix, hDec, hDite, hDB, hUnf, hEuc⟩ :=
      verifier_gcd_soundP hst hW hfoot hkept hhead hclos hSafeClos (by omega) legal hcall
    obtain ⟨hMod', hhMod', hvMod⟩ :=
      hdeps .Mod _ modId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hmodGet
    obtain ⟨hBeq', hhBeq', hvBeq⟩ :=
      hdeps .Beq _ beqId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbeqGet
    rw [DenotesHead.unique hhMod' hmodH] at hvMod
    rw [DenotesHead.unique hhBeq' hbeqH] at hvBeq
    exact ⟨G', hst', hext, .gcd hB hvMod hvBeq hFuel hFix hDec hDite hDB hUnf hEuc⟩
  | Land =>
    obtain ⟨arr, htab, hcall⟩ := body_bind_lift_ok hcall
    obtain ⟨G', B, Lh, Fh, Xh, Bh, beqId, modId, divId, addId, fnE, hG, hB, hst', hext, -,
      hbeqGet, hbeqH, hmodGet, hmodH, hdivGet, hdivH, haddGet, haddH,
      hFuel, hFix, hDec, hDite, hDB, hUnf, hBits⟩ :=
      verifier_bitwise_soundP hst hW hfoot hkept hsafeOp hparamsOp hhead hclos hSafeClos
        (by omega) legal hcall
    rw [tableFn_table_eq_bitsTable (.inl rfl) htab] at hBits
    obtain ⟨hBeq', hhBeq', hvBeq⟩ :=
      hdeps .Beq _ beqId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbeqGet
    obtain ⟨hMod', hhMod', hvMod⟩ :=
      hdeps .Mod _ modId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hmodGet
    obtain ⟨hDiv', hhDiv', hvDiv⟩ :=
      hdeps .Div _ divId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hdivGet
    obtain ⟨hAdd', hhAdd', hvAdd⟩ :=
      hdeps .Add _ addId (by simp [opToNatBinOp, NatBinOp.deps]) rfl haddGet
    rw [DenotesHead.unique hhBeq' hbeqH] at hvBeq
    rw [DenotesHead.unique hhMod' hmodH] at hvMod
    rw [DenotesHead.unique hhDiv' hdivH] at hvDiv
    rw [DenotesHead.unique hhAdd' haddH] at hvAdd
    exact ⟨G', hst', hext, .bits (.inl rfl) hB hvBeq hvMod hvDiv hvAdd hFuel hFix hDec hDite hDB hUnf hBits⟩
  | Lor =>
    obtain ⟨arr, htab, hcall⟩ := body_bind_lift_ok hcall
    obtain ⟨G', B, Lh, Fh, Xh, Bh, beqId, modId, divId, addId, fnE, hG, hB, hst', hext, -,
      hbeqGet, hbeqH, hmodGet, hmodH, hdivGet, hdivH, haddGet, haddH,
      hFuel, hFix, hDec, hDite, hDB, hUnf, hBits⟩ :=
      verifier_bitwise_soundP hst hW hfoot hkept hsafeOp hparamsOp hhead hclos hSafeClos
        (by omega) legal hcall
    rw [tableFn_table_eq_bitsTable (.inr (.inl rfl)) htab] at hBits
    obtain ⟨hBeq', hhBeq', hvBeq⟩ :=
      hdeps .Beq _ beqId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbeqGet
    obtain ⟨hMod', hhMod', hvMod⟩ :=
      hdeps .Mod _ modId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hmodGet
    obtain ⟨hDiv', hhDiv', hvDiv⟩ :=
      hdeps .Div _ divId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hdivGet
    obtain ⟨hAdd', hhAdd', hvAdd⟩ :=
      hdeps .Add _ addId (by simp [opToNatBinOp, NatBinOp.deps]) rfl haddGet
    rw [DenotesHead.unique hhBeq' hbeqH] at hvBeq
    rw [DenotesHead.unique hhMod' hmodH] at hvMod
    rw [DenotesHead.unique hhDiv' hdivH] at hvDiv
    rw [DenotesHead.unique hhAdd' haddH] at hvAdd
    exact ⟨G', hst', hext, .bits (.inr (.inl rfl)) hB hvBeq hvMod hvDiv hvAdd hFuel hFix hDec hDite hDB hUnf hBits⟩
  | Xor =>
    obtain ⟨arr, htab, hcall⟩ := body_bind_lift_ok hcall
    obtain ⟨G', B, Lh, Fh, Xh, Bh, beqId, modId, divId, addId, fnE, hG, hB, hst', hext, -,
      hbeqGet, hbeqH, hmodGet, hmodH, hdivGet, hdivH, haddGet, haddH,
      hFuel, hFix, hDec, hDite, hDB, hUnf, hBits⟩ :=
      verifier_bitwise_soundP hst hW hfoot hkept hsafeOp hparamsOp hhead hclos hSafeClos
        (by omega) legal hcall
    rw [tableFn_table_eq_bitsTable (.inr (.inr rfl)) htab] at hBits
    obtain ⟨hBeq', hhBeq', hvBeq⟩ :=
      hdeps .Beq _ beqId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbeqGet
    obtain ⟨hMod', hhMod', hvMod⟩ :=
      hdeps .Mod _ modId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hmodGet
    obtain ⟨hDiv', hhDiv', hvDiv⟩ :=
      hdeps .Div _ divId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hdivGet
    obtain ⟨hAdd', hhAdd', hvAdd⟩ :=
      hdeps .Add _ addId (by simp [opToNatBinOp, NatBinOp.deps]) rfl haddGet
    rw [DenotesHead.unique hhBeq' hbeqH] at hvBeq
    rw [DenotesHead.unique hhMod' hmodH] at hvMod
    rw [DenotesHead.unique hhDiv' hdivH] at hvDiv
    rw [DenotesHead.unique hhAdd' haddH] at hvAdd
    exact ⟨G', hst', hext, .bits (.inr (.inr rfl)) hB hvBeq hvMod hvDiv hvAdd hFuel hFix hDec hDite hDB hUnf hBits⟩

/-! ### 3. Twin transfers (`spelling`, `boolean`, `Closure.of`) and closure footprint -/

/-- Operation recognized by `native.verify` from `native.spelling ev n` (`native.rs:168`).
Covers copied (`._leap_copy.k`) and private (`_private.M.0.`) dependency names in addition to
plain `Nat.<op>` spellings. -/
def opOfSpelling (ev : env.Environment) (n : U32) (op : native.Op) : Prop :=
  ∃ s : String, native.spelling ev n = Result.ok s ∧ native.Op.of (toStr s) = Result.ok (some op)

/-- Physical preconditions on `(t, ev, ctx, kn)` for `native.verify` and `Engine.without_native`:
the physical invariants carried by `NativeMatch.run` (`StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, `FlatBaseOK` on `ev.name_keys.base`, `KnownResolutions`, `DeclsMapAgree`). -/
structure VerifyPhysOK (t : term.Terms) (ev : env.Environment)
    (ctx : synthetic.Context) (kn : nbe.Known) : Prop where
  storeOK : Layered.Terms.StoreOK t.u.levels t.scope
  levelsWF : LevelArenaWF t.u.levels
  instOK : Layered.Check.InstOK t
  envOK : ∃ rows, Layered.Check.EnvOK t ev ctx rows
  nameKeysFlat : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base
  knownRes : Layered.Check.KnownResolutions ev ctx kn
  declsMap : DeclsMapAgree ev

private theorem native_spelling_srcP {ev : env.Environment} {n : U32} {out : String}
    {o : Option InputId} {q rest : Cursor pureSignature}
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.native.spelling ev n).eval
      (Twin.Body.Kernel.native.spelling ev n).entry q = .ok (out, rest)) :
    native.spelling ev n = .ok out := by
  rw [Twin.Body.Kernel.native.spelling.eq_body] at run
  unfold native.spelling
  obtain ⟨keys, hkeysGet, run⟩ := body_bind_lift_ok run
  rw [hkeysGet, bind_ok]
  simp only [env.Environment.impl.name_keys] at hkeysGet
  cases Result.ok_injective hkeysGet
  obtain ⟨⟨n1, parts⟩, mid, hloop0, run⟩ := body_bind_ok run
  have hloop0Src := Leap.Host.Transfer.native.spelling_loop0_src hkeys legal hloop0
  rw [hloop0Src, bind_ok]
  exact (body_lift_ok run).1

private theorem native_spelling_loop0_mono {k₁ k₂ : verified_arena.Arena env.NameKey}
    (hExt : Layered.Check.IndexExtends k₁ k₂) :
    ∀ (n : U32) (parts : alloc.vec.Vec (Bool × String))
      (res : U32 × alloc.vec.Vec (Bool × String)),
      native.spelling_loop0 n k₁ parts = .ok res →
      native.spelling_loop0 n k₂ parts = .ok res := by
  suffices ∀ (rhs : U32 → alloc.vec.Vec (Bool × String) → Result (U32 × alloc.vec.Vec (Bool × String))),
      rhs = (fun n parts => native.spelling_loop0 n k₂ parts) →
      ∀ (n : U32) (parts : alloc.vec.Vec (Bool × String))
        (res : U32 × alloc.vec.Vec (Bool × String)),
        native.spelling_loop0 n k₁ parts = .ok res →
        rhs n parts = .ok res from this _ rfl
  intro rhs hrhs
  partial_induct native.spelling_loop0
  intro loop ih n parts res h
  subst hrhs
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨nk, hnk, h⟩ := bind_eq_ok h
  have hnk2 := hExt i nk hnk
  dsimp only
  rw [native.spelling_loop0]
  erw [hi, bind_ok, hnk2, bind_ok]
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  have bind_ok_of_eq : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : β},
      x = Result.ok a → f a = Result.ok r → Std.bind x f = Result.ok r := by
    intro α β x a f r hx hf; rw [hx, bind_ok]; exact hf
  refine bind_ok_of_eq (a := s) ?_ ?_
  · cases nk with
    | Root => exact hs
    | Str p s1 => exact hs
    | Num p k =>
      dsimp only at hs ⊢
      obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
      obtain ⟨nk1, hnk1, hs⟩ := bind_eq_ok hs
      erw [hi1, bind_ok, hExt i1 nk1 hnk1, bind_ok]
      exact hs
  · cases s with
    | inl p =>
      rcases p with ⟨n1, parts1⟩
      exact ih n1 parts1 res h
    | inr p => exact h

private theorem native_spelling_loop1_irrel
    (ev₁ ev₂ : env.Environment) (n₁ n₂ : U32) (k₁ k₂ : verified_arena.Arena env.NameKey)
    (parts : alloc.vec.Vec (Bool × String)) (s : Str) :
    ∀ (e res : Usize),
      native.spelling_loop1 ev₁ n₁ k₁ parts e s = .ok res →
      native.spelling_loop1 ev₂ n₂ k₂ parts e s = .ok res := by
  suffices ∀ (rhs : Usize → Result Usize),
      rhs = (fun e => native.spelling_loop1 ev₂ n₂ k₂ parts e s) →
      ∀ (e res : Usize),
        native.spelling_loop1 ev₁ n₁ k₁ parts e s = .ok res →
        rhs e = .ok res from this _ rfl
  intro rhs hrhs
  partial_induct native.spelling_loop1
  intro loop ih e res h
  subst hrhs
  dsimp only
  rw [native.spelling_loop1]
  by_cases hgt : e > 0#usize
  · simp only [hgt, ↓reduceIte] at h ⊢
    obtain ⟨i, hi, h1⟩ := bind_eq_ok h
    obtain ⟨⟨b, str⟩, hidx, h2⟩ := bind_eq_ok h1
    rw [hi, bind_ok, hidx, bind_ok]
    change (if b = true then Result.ok e else do
      let end1 ← lift (e.wrapping_sub 1#usize)
      loop end1) = .ok res at h2
    change (if b = true then Result.ok e else do
      let end1 ← Result.ok i
      native.spelling_loop1 ev₂ n₂ k₂ parts end1 s) = .ok res
    by_cases hb : b = true
    · simp only [hb, ↓reduceIte] at h2 ⊢; exact h2
    · simp only [hb] at h2 ⊢
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      have he1Eq : e1 = i := Result.ok_injective (he1.symm.trans hi)
      subst he1Eq
      rw [bind_ok]
      exact ih e1 res h3
  · simp only [hgt] at h ⊢; exact h

private theorem native_spelling_mono {ev₁ ev₂ : env.Environment}
    (hExt : Layered.Check.IndexExtends ev₁.name_keys ev₂.name_keys) {n : U32} {s : String}
    (h : native.spelling ev₁ n = .ok s) : native.spelling ev₂ n = .ok s := by
  unfold native.spelling at h ⊢
  obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
  simp only [env.Environment.impl.name_keys] at hk1 ⊢
  cases Result.ok_injective hk1
  rw [bind_ok]
  obtain ⟨⟨n1, parts⟩, hloop0, h⟩ := bind_eq_ok h
  rw [native_spelling_loop0_mono hExt n _ _ hloop0, bind_ok]
  change Std.bind (if alloc.vec.Vec.len parts > 0#usize then do
      let i ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
      let (b, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts i
      if b then Result.ok (alloc.vec.Vec.len parts) else do
        let i1 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
        let (_, st) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts i1
        let b1 ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq st (toStr "_private")
        if b1 then do
          let end2 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
          let end3 ← native.spelling_loop1 ev₁ n1 ev₁.name_keys parts end2 (toStr "_private")
          Result.ok (core.num.Usize.saturating_sub end3 1#usize)
        else Result.ok (alloc.vec.Vec.len parts)
    else Result.ok (alloc.vec.Vec.len parts))
    (fun end1 => do
      let text ← alloc.string.String.new
      native.spelling_loop2 parts end1 text) = .ok s at h
  change Std.bind (if alloc.vec.Vec.len parts > 0#usize then do
      let i ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
      let (b, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts i
      if b then Result.ok (alloc.vec.Vec.len parts) else do
        let i1 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
        let (_, st) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts i1
        let b1 ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq st (toStr "_private")
        if b1 then do
          let end2 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
          let end3 ← native.spelling_loop1 ev₂ n1 ev₂.name_keys parts end2 (toStr "_private")
          Result.ok (core.num.Usize.saturating_sub end3 1#usize)
        else Result.ok (alloc.vec.Vec.len parts)
    else Result.ok (alloc.vec.Vec.len parts))
    (fun end1 => do
      let text ← alloc.string.String.new
      native.spelling_loop2 parts end1 text) = .ok s
  obtain ⟨end1, hend1, h⟩ := bind_eq_ok h
  have hend2 : (if alloc.vec.Vec.len parts > 0#usize then do
      let i ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
      let (b, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts i
      if b then Result.ok (alloc.vec.Vec.len parts) else do
        let i1 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
        let (_, st) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts i1
        let b1 ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq st (toStr "_private")
        if b1 then do
          let end2 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
          let end3 ← native.spelling_loop1 ev₂ n1 ev₂.name_keys parts end2 (toStr "_private")
          Result.ok (core.num.Usize.saturating_sub end3 1#usize)
        else Result.ok (alloc.vec.Vec.len parts)
    else Result.ok (alloc.vec.Vec.len parts)) = .ok end1 := by
    by_cases hgt : alloc.vec.Vec.len parts > 0#usize
    · simp only [hgt, ↓reduceIte] at hend1 ⊢
      obtain ⟨i, hi, hend1⟩ := bind_eq_ok hend1
      obtain ⟨⟨b, _⟩, hidx, hend1⟩ := bind_eq_ok hend1
      rw [hi, bind_ok, hidx, bind_ok]
      change (if b = true then Result.ok (alloc.vec.Vec.len parts) else do
        let i1 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
        let (_, st) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts i1
        let b1 ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq st (toStr "_private")
        if b1 then do
          let end2 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
          let end3 ← native.spelling_loop1 ev₁ n1 ev₁.name_keys parts end2 (toStr "_private")
          Result.ok (core.num.Usize.saturating_sub end3 1#usize)
        else Result.ok (alloc.vec.Vec.len parts)) = .ok end1 at hend1
      change (if b = true then Result.ok (alloc.vec.Vec.len parts) else do
        let i1 ← Result.ok i
        let (_, st) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Bool × String)) parts i1
        let b1 ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq st (toStr "_private")
        if b1 then do
          let end2 ← Result.ok i
          let end3 ← native.spelling_loop1 ev₂ n1 ev₂.name_keys parts end2 (toStr "_private")
          Result.ok (core.num.Usize.saturating_sub end3 1#usize)
        else Result.ok (alloc.vec.Vec.len parts)) = .ok end1
      by_cases hb : b = true
      · simp only [hb, ↓reduceIte] at hend1 ⊢; exact hend1
      · simp only [hb] at hend1 ⊢
        obtain ⟨i1, hi1, hend2a⟩ := bind_eq_ok hend1
        have hi1Eq : i1 = i := Result.ok_injective (hi1.symm.trans hi)
        subst hi1Eq
        obtain ⟨⟨_, st⟩, hidx1, hend2b⟩ := bind_eq_ok hend2a
        change (do
          let b1 ← alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq st (toStr "_private")
          if b1 = true then do
            let end2 ← lift (Usize.wrapping_sub (alloc.vec.Vec.len parts) 1#usize)
            let end3 ← native.spelling_loop1 ev₁ n1 ev₁.name_keys parts end2 (toStr "_private")
            Result.ok (core.num.Usize.saturating_sub end3 1#usize)
          else Result.ok (alloc.vec.Vec.len parts)) = .ok end1 at hend2b
        obtain ⟨b1, hb1, hend2c⟩ := bind_eq_ok hend2b
        rw [bind_ok, hidx1, bind_ok]
        change Std.bind (alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq st (toStr "_private"))
          (fun b1 =>
            if b1 = true then do
              let end2 ← Result.ok i1
              let end3 ← native.spelling_loop1 ev₂ n1 ev₂.name_keys parts end2 (toStr "_private")
              Result.ok (core.num.Usize.saturating_sub end3 1#usize)
            else Result.ok (alloc.vec.Vec.len parts)) = .ok end1
        rw [hb1, bind_ok]
        by_cases hb1t : b1 = true
        · simp only [hb1t, ↓reduceIte] at hend2c ⊢
          obtain ⟨end2, he2, hend2d⟩ := bind_eq_ok hend2c
          have he2Eq : end2 = i1 := Result.ok_injective (he2.symm.trans hi)
          subst he2Eq
          obtain ⟨end3, hloop1, hend2e⟩ := bind_eq_ok hend2d
          rw [bind_ok,
            native_spelling_loop1_irrel ev₁ ev₂ n1 n1 ev₁.name_keys ev₂.name_keys parts (toStr "_private")
              end2 end3 hloop1,
            bind_ok]
          exact hend2e
        · simp only [hb1t] at hend2c ⊢; exact hend2c
    · simp only [hgt] at hend1 ⊢; exact hend1
  rw [hend2, bind_ok]
  exact h

private theorem native_boolean_srcP {ev : env.Environment} {kn : nbe.Known}
    {out : Option (U32 × U32 × U32)} {o : Option InputId} {q rest : Cursor pureSignature}
    (hflat : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.native.boolean ev kn).eval
      (Twin.Body.Kernel.native.boolean ev kn).entry q = .ok (out, rest)) :
    native.boolean ev kn = .ok out := by
  rw [Twin.Body.Kernel.native.boolean.eq_body] at run
  unfold native.boolean
  cases hff : kn.bool_false with
  | none =>
    rw [hff] at run; simp only at run
    exact (body_lift_ok run).1
  | some val =>
    rw [hff] at run; simp only at run
    cases htt : kn.bool_true with
    | none =>
      rw [htt] at run; simp only at run
      exact (body_lift_ok run).1
    | some val1 =>
      rw [htt] at run; simp only at run
      dsimp only
      obtain ⟨m, hm, run⟩ := body_bind_lift_ok run
      rw [hm, bind_ok]
      simp only [env.Environment.impl.decls] at hm
      cases Result.ok_injective hm
      obtain ⟨o1, mid1, hget1, run⟩ := body_bind_ok run
      rw [Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hflat legal hget1,
        bind_ok]
      obtain ⟨_, cut1⟩ := body_prefix _ _ hget1
      replace legal := allReplies_suffix (cut1 ▸ legal)
      cases o1 with
      | none =>
        simp only at run
        exact (body_lift_ok run).1
      | some val2 =>
        simp only at run
        dsimp only
        obtain ⟨d, hd, run⟩ := body_bind_lift_ok run
        rw [hd, bind_ok]
        generalize d.kind = dk at run ⊢
        cases dk with
        | Constructor induct _ _ =>
          simp only at run
          dsimp only
          obtain ⟨m1, hm1, run⟩ := body_bind_lift_ok run
          simp only [env.Environment.impl.decls] at hm1
          cases Result.ok_injective hm1
          rw [bind_ok]
          obtain ⟨o2, mid2, hget2, run⟩ := body_bind_ok run
          rw [Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hflat legal hget2,
            bind_ok]
          cases o2 with
          | none => exact (body_lift_ok run).1
          | some val3 => exact (body_lift_ok run).1
        | _ =>
          simp only at run
          exact (body_lift_ok run).1

private abbrev ClosureLoop0Args :=
  alloc.vec.Vec U32 × term.Terms × env.Environment × U32 ×
  std.collections.hash.map.HashMap String (Option U32) rustc_hash.FxBuildHasher alloc.alloc.Global ×
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
  std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
  alloc.vec.Vec U32

private theorem native_Closure_of_loop0_srcP
    {todo : alloc.vec.Vec U32} {t : term.Terms} {ev : env.Environment} {root : U32}
    {constants : std.collections.hash.map.HashMap String (Option U32)
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {names : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {exprs : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {terms : alloc.vec.Vec U32}
    {out : Option native.Closure} {o : Option InputId} {q rest : Cursor pureSignature}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord t.scope.extra.base)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.native.Closure.of_loop0 todo t ev root constants names exprs terms).eval
      (Twin.Body.Kernel.native.Closure.of_loop0 todo t ev root constants names exprs terms).entry q =
      .ok (out, rest)) :
    native.Closure.of_loop0 todo t ev root constants names exprs terms = .ok out := by
  rw [Twin.Body.Kernel.native.Closure.of_loop0.eq_body] at run
  refine Body.mutual_spec
    (spec := fun (_ : Unit) (p : ClosureLoop0Args) qc res _ =>
      let (todo, t, ev, root, constants, names, exprs, terms) := p
      FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord t.scope.packed.base →
      FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord t.scope.extra.base →
      (∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries) →
      FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base →
      AllReplies (LegalReply pureClosures o) qc →
      native.Closure.of_loop0 todo t ev root constants names exprs terms = .ok res)
    _
    (fun _ p calls ih qc res rest' run' => by
      rcases p with ⟨todo, t, ev, root, constants, names, exprs, terms⟩
      intro hp he hd hk hleg
      dsimp only at run'
      rw [native.Closure.of_loop0]
      obtain ⟨⟨opt, todo1⟩, _, hpop, run1⟩ := MBody.evalWith_bind_ok run'
      obtain ⟨hpopEq, rfl⟩ := MBody.evalWith_lift_ok hpop
      rw [hpopEq, bind_ok]
      cases opt with
      | none =>
        simp only at run1
        exact (MBody.evalWith_lift_ok run1).1
      | some n =>
        simp only at run1
        change Std.bind (std.collections.hash.set.HashSet.insert core.cmp.EqU32 U32.Insts.CoreHashHash
            rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher names n)
          (fun p =>
            let (b, names1) := p
            Std.bind (if b = true then do
                let i ← std.collections.hash.set.HashSet.len names1
                if i > native.CLOSURE then Result.ok (Sum.inr (Sum.inr none))
                else do
                  let text ← native.spelling ev n
                  let b1 ← std.collections.hash.map.HashMap.contains_key
                    alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                    (core.borrow.Borrow.Blanket String)
                    alloc.string.String.Insts.CoreHashHash alloc.string.String.Insts.CoreCmpEq
                    constants text
                  Std.bind (if b1 = true then do
                      let (_, constants2) ← std.collections.hash.map.HashMap.insert
                        alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                        constants text none
                      Result.ok constants2
                    else do
                      let (_, constants2) ← std.collections.hash.map.HashMap.insert
                        alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                        constants text (some n)
                      Result.ok constants2)
                    (fun constants1 => do
                      let m ← env.Environment.impl.decls ev
                      let o1 ← storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
                        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
                        PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m n
                      match o1 with
                      | none => Result.ok (Sum.inl (constants1, names1, todo1))
                      | some decl => do
                        let d ← lift (alloc.sync.Arc.deref decl)
                        match d.kind with
                        | env.Kind.Definition value _ => do
                          let terms1 ← alloc.vec.Vec.push terms value
                          let (exprs1, todo2, terms2) ←
                            native.Closure.of_loop0_loop0 terms1 t ev root constants1 names1 exprs
                              todo1 n n decl value native.CLOSURE m
                          Result.ok (Sum.inr (Sum.inl (t, ev, root, constants1, names1, exprs1, todo2, terms2)))
                        | _ => Result.ok (Sum.inl (constants1, names1, todo1)))
              else Result.ok (Sum.inl (constants, names1, todo1)))
            (fun s => match s with
            | Sum.inl t1 =>
              let (constants1, names2, todo2) := t1
              native.Closure.of_loop0 todo2 t ev root constants1 names2 exprs terms
            | Sum.inr s1 =>
              match s1 with
              | Sum.inl t1 =>
                let (t2, e, i, hm, hs, hs1, v, v1) := t1
                native.Closure.of_loop0 v t2 e i hm hs hs1 v1
              | Sum.inr o1 => Result.ok o1)) = .ok res
        obtain ⟨⟨b, names1⟩, _, hins, run2⟩ := MBody.evalWith_bind_ok run1
        obtain ⟨hinsEq, rfl⟩ := MBody.evalWith_lift_ok hins
        rw [hinsEq, bind_ok]
        change Std.bind (if b = true then do
            let i ← std.collections.hash.set.HashSet.len names1
            if i > native.CLOSURE then Result.ok (Sum.inr (Sum.inr none))
            else do
              let text ← native.spelling ev n
              let b1 ← std.collections.hash.map.HashMap.contains_key
                alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                (core.borrow.Borrow.Blanket String)
                alloc.string.String.Insts.CoreHashHash alloc.string.String.Insts.CoreCmpEq
                constants text
              Std.bind (if b1 = true then do
                  let (_, constants2) ← std.collections.hash.map.HashMap.insert
                    alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                    constants text none
                  Result.ok constants2
                else do
                  let (_, constants2) ← std.collections.hash.map.HashMap.insert
                    alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                    constants text (some n)
                  Result.ok constants2)
                (fun constants1 => do
                  let m ← env.Environment.impl.decls ev
                  let o1 ← storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
                    PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m n
                  match o1 with
                  | none => Result.ok (Sum.inl (constants1, names1, todo1))
                  | some decl => do
                    let d ← lift (alloc.sync.Arc.deref decl)
                    match d.kind with
                    | env.Kind.Definition value _ => do
                      let terms1 ← alloc.vec.Vec.push terms value
                      let (exprs1, todo2, terms2) ←
                        native.Closure.of_loop0_loop0 terms1 t ev root constants1 names1 exprs
                          todo1 n n decl value native.CLOSURE m
                      Result.ok (Sum.inr (Sum.inl (t, ev, root, constants1, names1, exprs1, todo2, terms2)))
                    | _ => Result.ok (Sum.inl (constants1, names1, todo1)))
          else Result.ok (Sum.inl (constants, names1, todo1)))
          (fun s => match s with
          | Sum.inl t1 =>
            let (constants1, names2, todo2) := t1
            native.Closure.of_loop0 todo2 t ev root constants1 names2 exprs terms
          | Sum.inr s1 =>
            match s1 with
            | Sum.inl t1 =>
              let (t2, e, i, hm, hs, hs1, v, v1) := t1
              native.Closure.of_loop0 v t2 e i hm hs hs1 v1
            | Sum.inr o1 => Result.ok o1) = .ok res
        obtain ⟨s, qS, hS, run3⟩ := MBody.evalWith_bind_ok run2
        have hSsrc : (if b = true then do
            let i ← std.collections.hash.set.HashSet.len names1
            if i > native.CLOSURE then Result.ok (Sum.inr (Sum.inr none))
            else do
              let text ← native.spelling ev n
              let b1 ← std.collections.hash.map.HashMap.contains_key
                alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                (core.borrow.Borrow.Blanket String)
                alloc.string.String.Insts.CoreHashHash alloc.string.String.Insts.CoreCmpEq
                constants text
              Std.bind (if b1 = true then do
                  let (_, constants2) ← std.collections.hash.map.HashMap.insert
                    alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                    constants text none
                  Result.ok constants2
                else do
                  let (_, constants2) ← std.collections.hash.map.HashMap.insert
                    alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
                    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
                    constants text (some n)
                  Result.ok constants2)
                (fun constants1 => do
                  let m ← env.Environment.impl.decls ev
                  let o1 ← storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                    U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket U32)
                    PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m n
                  match o1 with
                  | none => Result.ok (Sum.inl (constants1, names1, todo1))
                  | some decl => do
                    let d ← lift (alloc.sync.Arc.deref decl)
                    match d.kind with
                    | env.Kind.Definition value _ => do
                      let terms1 ← alloc.vec.Vec.push terms value
                      let (exprs1, todo2, terms2) ←
                        native.Closure.of_loop0_loop0 terms1 t ev root constants1 names1 exprs
                          todo1 n n decl value native.CLOSURE m
                      Result.ok (Sum.inr (Sum.inl (t, ev, root, constants1, names1, exprs1, todo2, terms2)))
                    | _ => Result.ok (Sum.inl (constants1, names1, todo1)))
          else Result.ok (Sum.inl (constants, names1, todo1))) = .ok s ∧
            AllReplies (LegalReply pureClosures o) qS := by
          by_cases hb : b = true
          · simp only [hb, ↓reduceIte]
            have hS0 := (evalWith_dite_pos hb).symm.trans hS
            obtain ⟨i, _, hi, hS1⟩ := MBody.evalWith_bind_ok hS0
            obtain ⟨hiEq, rfl⟩ := MBody.evalWith_lift_ok hi
            rw [hiEq, bind_ok]
            by_cases hgt : i > native.CLOSURE
            · simp only [hgt, ↓reduceIte]
              have hS2 := (evalWith_dite_pos hgt).symm.trans hS1
              obtain ⟨hEq, rfl⟩ := MBody.evalWith_lift_ok hS2
              exact ⟨hEq, hleg⟩
            · simp only [hgt, ↓reduceIte]
              have hS2 := (evalWith_dite_neg hgt).symm.trans hS1
              obtain ⟨text, q1, hsp, hS3⟩ := MBody.evalWith_bind_ok hS2
              have hspBody := MBody.evalWith_ofBody_ok hsp
              rw [native_spelling_srcP hk hleg hspBody, bind_ok]
              obtain ⟨_, cut1⟩ := body_prefix _ _ hspBody
              have hleg1 := allReplies_suffix (cut1 ▸ hleg)
              obtain ⟨b1, _, hb1, hS4⟩ := MBody.evalWith_bind_ok hS3
              obtain ⟨hb1Eq, rfl⟩ := MBody.evalWith_lift_ok hb1
              rw [hb1Eq, bind_ok]
              obtain ⟨constants1, _, hc1, hS5⟩ := MBody.evalWith_bind_ok hS4
              obtain ⟨hc1Eq, rfl⟩ := MBody.evalWith_lift_ok hc1
              rw [hc1Eq, bind_ok]
              obtain ⟨m, _, hm, hS6⟩ := MBody.evalWith_bind_ok hS5
              obtain ⟨hmEq, rfl⟩ := MBody.evalWith_lift_ok hm
              rw [hmEq, bind_ok]
              simp only [env.Environment.impl.decls] at hmEq
              cases Result.ok_injective hmEq
              obtain ⟨o1, q2, hget, hS7⟩ := MBody.evalWith_bind_ok hS6
              have hgetBody := MBody.evalWith_ofBody_ok hget
              rw [Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hd hleg1 hgetBody,
                bind_ok]
              obtain ⟨_, cut2⟩ := body_prefix _ _ hgetBody
              have hleg2 := allReplies_suffix (cut2 ▸ hleg1)
              cases o1 with
              | none =>
                dsimp only
                simp only at hS7
                obtain ⟨hEq, rfl⟩ := MBody.evalWith_lift_ok hS7
                exact ⟨hEq, hleg2⟩
              | some decl =>
                dsimp only
                simp only at hS7
                obtain ⟨d, _, hd', hS8⟩ := MBody.evalWith_bind_ok hS7
                obtain ⟨hdEq, rfl⟩ := MBody.evalWith_lift_ok hd'
                rw [hdEq, bind_ok]
                generalize d.kind = dk at hS8 ⊢
                cases dk with
                | Definition value hints =>
                  dsimp only
                  simp only at hS8
                  obtain ⟨terms1, _, hpush, hS9⟩ := MBody.evalWith_bind_ok hS8
                  obtain ⟨hpushEq, rfl⟩ := MBody.evalWith_lift_ok hpush
                  rw [hpushEq, bind_ok]
                  obtain ⟨⟨exprs1, todo2, terms2⟩, q3, hinner, hS10⟩ := MBody.evalWith_bind_ok hS9
                  have hinnerBody := MBody.evalWith_ofBody_ok hinner
                  rw [Leap.Host.Transfer.native.Closure.of_loop0_loop0_src hp he hleg2 hinnerBody,
                    bind_ok]
                  obtain ⟨_, cut3⟩ := body_prefix _ _ hinnerBody
                  have hleg3 := allReplies_suffix (cut3 ▸ hleg2)
                  obtain ⟨hEq, rfl⟩ := MBody.evalWith_lift_ok hS10
                  exact ⟨hEq, hleg3⟩
                | _ =>
                  dsimp only
                  simp only at hS8
                  obtain ⟨hEq, rfl⟩ := MBody.evalWith_lift_ok hS8
                  exact ⟨hEq, hleg2⟩
          · simp only [hb]
            have hS0 := (evalWith_dite_neg hb).symm.trans hS
            obtain ⟨hEq, rfl⟩ := MBody.evalWith_lift_ok hS0
            exact ⟨hEq, hleg⟩
        rw [hSsrc.1, bind_ok]
        cases s with
        | inl t1 =>
          simp only at run3
          rcases t1 with ⟨constants1, names2, todo2⟩
          change native.Closure.of_loop0 todo2 t ev root constants1 names2 exprs terms = .ok res
          exact ih () _ _ _ _ (MBody.evalWith_call_ok run3) hp he hd hk hSsrc.2
        | inr s1 =>
          simp only at run3
          cases s1 with
          | inl t1 =>
            simp only at run3
            rcases t1 with ⟨t2, e2, i2, hm2, hs2, hs12, v2, v12⟩
            change native.Closure.of_loop0 v2 t2 e2 i2 hm2 hs2 hs12 v12 = .ok res
            -- Notice `t2 = t` and `e2 = ev` from `hSsrc.1`; recover them from the branch:
            by_cases hb : b = true
            · simp only [hb, ↓reduceIte] at hSsrc
              obtain ⟨i, _, hS1⟩ := bind_eq_ok hSsrc.1
              by_cases hgt : i > native.CLOSURE
              · simp only [hgt, ↓reduceIte] at hS1; cases Result.ok_injective hS1
              · simp only [hgt, ↓reduceIte] at hS1
                obtain ⟨_, _, hS1⟩ := bind_eq_ok hS1
                obtain ⟨_, _, hS1⟩ := bind_eq_ok hS1
                obtain ⟨_, _, hS1⟩ := bind_eq_ok hS1
                obtain ⟨_, _, hS1⟩ := bind_eq_ok hS1
                obtain ⟨o1, _, hS1⟩ := bind_eq_ok hS1
                cases o1 with
                | none => cases Result.ok_injective hS1
                | some decl =>
                  obtain ⟨d, _, hS1⟩ := bind_eq_ok hS1
                  cases hdk : d.kind with
                  | Definition value hints =>
                    simp only [hdk] at hS1
                    obtain ⟨_, _, hS1⟩ := bind_eq_ok hS1
                    obtain ⟨⟨_, _, _⟩, _, hS1⟩ := bind_eq_ok hS1
                    have heq := Sum.inl.inj (Sum.inr.inj (Result.ok_injective hS1))
                    have htEq : t2 = t := (Prod.mk.inj heq).1.symm
                    have heEq : e2 = ev := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
                    subst htEq heEq
                    exact ih () _ _ _ _ (MBody.evalWith_call_ok run3) hp he hd hk hSsrc.2
                  | _ => simp only [hdk] at hS1; cases Result.ok_injective hS1
            · simp only [hb] at hSsrc; cases Result.ok_injective hSsrc.1
          | inr o1 =>
            simp only at run3
            exact (MBody.evalWith_lift_ok run3).1)
    () (todo, t, ev, root, constants, names, exprs, terms) q out rest run
    hpacked hextra hdecls hkeys legal

private theorem native_Closure_of_srcP {t : term.Terms} {ev : env.Environment} {root : U32}
    {out : Option native.Closure} {o : Option InputId} {q rest : Cursor pureSignature}
    (hpacked : FlatBaseOK scope_backend.PackedNode.Insts.Leap_kernelStoragePageRecord t.scope.packed.base)
    (hextra : FlatBaseOK ArrayU322.Insts.Leap_kernelStoragePageRecord t.scope.extra.base)
    (hdecls : ∀ fm, (alloc.sync.Arc.deref ev.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord ev.name_keys.base)
    (legal : AllReplies (LegalReply pureClosures o) q)
    (run : (Twin.Body.Kernel.native.Closure.of t ev root).eval
      (Twin.Body.Kernel.native.Closure.of t ev root).entry q = .ok (out, rest)) :
    native.Closure.of t ev root = .ok out := by
  rw [Twin.Body.Kernel.native.Closure.of.eq_body] at run
  unfold native.Closure.of
  obtain ⟨w1, h1, run⟩ := body_bind_lift_ok run
  obtain ⟨w2, h2, run⟩ := body_bind_lift_ok run
  obtain ⟨w3, h3, run⟩ := body_bind_lift_ok run
  obtain ⟨w4, h4, run⟩ := body_bind_lift_ok run
  have h23 : w2 = w3 := Result.ok_injective (h2.symm.trans h3)
  subst h23
  rw [h1, bind_ok, h2, bind_ok, bind_ok, h4, bind_ok]
  exact native_Closure_of_loop0_srcP hpacked hextra hdecls hkeys legal run

private theorem vec_pop_mem {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (some x, v')) :
    x ∈ v.val ∧ ∀ y ∈ v'.val, y ∈ v.val := by
  unfold alloc.vec.Vec.pop at h
  obtain ⟨hx, hv⟩ := Prod.mk.inj (Result.ok_injective h)
  subst hv
  refine ⟨List.mem_of_getLast? hx, fun y hy => List.mem_of_mem_take (by simpa using hy)⟩

private theorem vec_pop_none {α : Type} {v v' : alloc.vec.Vec α}
    (h : alloc.vec.Vec.pop alloc.alloc.Global v = .ok (none, v')) :
    v.val = [] ∧ v'.val = [] := by
  unfold alloc.vec.Vec.pop at h
  obtain ⟨hx, hv⟩ := Prod.mk.inj (Result.ok_injective h)
  subst hv
  have hnil : v.val = [] := List.getLast?_eq_none_iff.mp hx
  exact ⟨hnil, by simp [hnil]⟩

private theorem vec_push_mem {α : Type} {v v' : alloc.vec.Vec α} {x : α}
    (h : alloc.vec.Vec.push v x = .ok v') :
    ∀ y ∈ v'.val, y = x ∨ y ∈ v.val := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · have hv : v'.val = v.val ++ [x] := by
      have := congrArg alloc.vec.Vec.val (Result.ok_injective h)
      simpa using this.symm
    intro y hy
    rw [hv, List.mem_append, List.mem_singleton] at hy
    exact hy.symm
  · simp at h

private theorem string_eq_spec : KernelModel.EqSpec alloc.string.String.Insts.CoreCmpEq := by
  intro k q
  simp only [alloc.string.String.Insts.CoreCmpPartialEqString.eq]
  by_cases h : k = q <;> simp [h]

private theorem hashmap_get_string_str_mem {V : Type}
    {m : std.collections.hash.map.HashMap String V rustc_hash.FxBuildHasher alloc.alloc.Global}
    {text : Str} {v : V}
    (h : std.collections.hash.map.HashMap.get
      alloc.string.String.Insts.CoreCmpEq alloc.string.String.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreHashHash Str.Insts.CoreCmpEq
      m text = .ok (some v)) :
    ∃ s : String, StdModel.strOfString s = .ok text ∧ (s, v) ∈ m.contents.entries := by
  unfold std.collections.hash.map.HashMap.get at h
  obtain ⟨found, hsearch, hmap⟩ := bind_eq_ok h
  cases found with
  | none => cases Result.ok_injective hmap
  | some p =>
    have hvEq : p.2 = v := Option.some.inj (Result.ok_injective hmap)
    subst hvEq
    have aux : ∀ (l : List (String × V)) (p : String × V),
        KernelModel.FiniteMap.search alloc.string.String.Insts.CoreBorrowBorrowStr
          Str.Insts.CoreCmpEq text l = .ok (some p) →
        StdModel.strOfString p.1 = .ok text ∧ p ∈ l := by
      intro l
      induction l with
      | nil => intro p hs; simp [KernelModel.FiniteMap.search] at hs
      | cons hd tl ih =>
        intro p hs
        unfold KernelModel.FiniteMap.search at hs
        obtain ⟨k, hk, hs⟩ := bind_eq_ok hs
        obtain ⟨yes, hyes, hs⟩ := bind_eq_ok hs
        by_cases hy : yes = true
        · simp only [hy, ↓reduceIte] at hs
          cases Option.some.inj (Result.ok_injective hs)
          have hkt : k = text := by
            simp only [Str.Insts.CoreCmpPartialEqStr.eq] at hyes
            exact of_decide_eq_true (hy ▸ Result.ok_injective hyes)
          subst hkt
          exact ⟨hk, List.mem_cons_self ..⟩
        · simp only [hy] at hs
          obtain ⟨hstr, hmem⟩ := ih p hs
          exact ⟨hstr, List.mem_cons_of_mem hd hmem⟩
    obtain ⟨hstr, hmem⟩ := aux m.contents.entries p hsearch
    exact ⟨p.1, hstr, hmem⟩

private theorem closure_of_loop0_loop0_defWalk {t : term.Terms} {ev : env.Environment}
    {kn : nbe.Known} {root : U32}
    (hstore : Layered.Terms.StoreOK t.u.levels t.scope)
    (ev0 : env.Environment) (r0 : U32)
    (constants : std.collections.hash.map.HashMap String (Option U32)
      rustc_hash.FxBuildHasher alloc.alloc.Global)
    (names : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (n n1 : U32) (decl : alloc.sync.Arc env.Decl)
    (value : U32) (i : Usize) (m : storage.Map U32 (alloc.sync.Arc env.Decl)) :
    ∀ (terms : alloc.vec.Vec U32)
      (exprs : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (todo : alloc.vec.Vec U32)
      (res : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global ×
        alloc.vec.Vec U32 × alloc.vec.Vec U32),
      native.Closure.of_loop0_loop0 terms t ev0 r0 constants names exprs todo n n1 decl value i m = .ok res →
      (∀ e ∈ terms.val, e.val < termLen t.scope ∧
        ∀ c, CTermNames (fun x => termCell t.scope x.val) e c →
          DefWalk (natFreeWorld t ev kn) root c) →
      (∀ k ∈ todo.val, DefWalk (natFreeWorld t ev kn) root k) →
      (∀ k ∈ res.2.1.val, DefWalk (natFreeWorld t ev kn) root k) ∧ res.2.2.val = [] := by
  partial_induct native.Closure.of_loop0_loop0
  intro loop ih terms exprs todo res hcall hterms htodo
  obtain ⟨⟨opt, terms1⟩, hpop, hcall⟩ := bind_eq_ok hcall
  cases opt with
  | none =>
    obtain ⟨_, hnil⟩ := vec_pop_none hpop
    cases Result.ok_injective hcall
    exact ⟨htodo, hnil⟩
  | some e =>
    obtain ⟨heMem, hterms1Sub⟩ := vec_pop_mem hpop
    obtain ⟨heLt, heWalk⟩ := hterms e heMem
    have hterms1 : ∀ x ∈ terms1.val, x.val < termLen t.scope ∧
        ∀ c, CTermNames (fun y => termCell t.scope y.val) x c →
          DefWalk (natFreeWorld t ev kn) root c :=
      fun x hx => hterms x (hterms1Sub x hx)
    obtain ⟨⟨b, exprs1⟩, -, hcall⟩ := bind_eq_ok hcall
    by_cases hb : b = true
    · simp only [hb] at hcall
      obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
      change Result.ok t.scope = Result.ok s at hs
      cases Result.ok_injective hs
      obtain ⟨nv, hview, hcall⟩ := bind_eq_ok hcall
      obtain ⟨rawE, hrawE⟩ := hstore.terms.decodes e heLt
      have hcellE : ∃ nd, termCell t.scope e.val = some nd := by
        cases hrawE <;> exact ⟨_, ‹_›⟩
      obtain ⟨nd, hnd⟩ := hcellE
      have hvc := Layered.Check.view_node_cell hstore.terms.store.packed hstore.terms.store.extra hview hnd
      have childLt : ∀ {x : U32}, x ∈ Layered.Check.nodeChildren nd → x.val < termLen t.scope := by
        intro x hx
        obtain ⟨nd', hnd', hch⟩ := Layered.Check.rawDenotes_children hrawE
        rw [hnd] at hnd'; cases hnd'
        obtain ⟨rx, hrx⟩ := hch x hx
        exact Layered.Check.rawTermDenotes_lt hstore.terms.store hrx
      obtain ⟨s1, hs1, hcall⟩ := bind_eq_ok hcall
      obtain ⟨⟨exprs2, todo1, terms2⟩, hs2, hcall⟩ := bind_eq_ok hcall
      have hstep : (∀ x ∈ terms2.val, x.val < termLen t.scope ∧
          ∀ c, CTermNames (fun y => termCell t.scope y.val) x c →
            DefWalk (natFreeWorld t ev kn) root c) ∧
          (∀ k ∈ todo1.val, DefWalk (natFreeWorld t ev kn) root k) := by
        cases nv with
        | Const c _ =>
          obtain ⟨p, ls, us, _, _, _, rfl, _⟩ := hvc
          obtain ⟨todo1', hpush, hok⟩ := bind_eq_ok hs1
          cases Result.ok_injective hok
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
          refine ⟨hterms1, fun k hk => ?_⟩
          rcases vec_push_mem hpush k hk with hkEq | hk0
          · subst k; exact heWalk c (.const hnd)
          · exact htodo k hk0
        | App a b1 =>
          subst hvc
          cases Result.ok_injective hs1
          obtain ⟨t4, hp1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t5, hp2, hok⟩ := bind_eq_ok hs2
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
          refine ⟨fun x hx => ?_, htodo⟩
          rcases vec_push_mem hp2 x hx with rfl | hx4
          · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.appR hnd hc)⟩
          · rcases vec_push_mem hp1 x hx4 with rfl | hx1
            · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.appL hnd hc)⟩
            · exact hterms1 x hx1
        | Lam a b1 =>
          subst hvc
          cases Result.ok_injective hs1
          obtain ⟨t4, hp1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t5, hp2, hok⟩ := bind_eq_ok hs2
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
          refine ⟨fun x hx => ?_, htodo⟩
          rcases vec_push_mem hp2 x hx with rfl | hx4
          · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.lamBody hnd hc)⟩
          · rcases vec_push_mem hp1 x hx4 with rfl | hx1
            · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.lamDom hnd hc)⟩
            · exact hterms1 x hx1
        | Pi a b1 =>
          subst hvc
          cases Result.ok_injective hs1
          obtain ⟨t4, hp1, hs2⟩ := bind_eq_ok hs2
          obtain ⟨t5, hp2, hok⟩ := bind_eq_ok hs2
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
          refine ⟨fun x hx => ?_, htodo⟩
          rcases vec_push_mem hp2 x hx with rfl | hx4
          · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.piBody hnd hc)⟩
          · rcases vec_push_mem hp1 x hx4 with rfl | hx1
            · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.piDom hnd hc)⟩
            · exact hterms1 x hx1
        | Let a b1 c1 =>
          subst hvc
          obtain ⟨t2', hp1, hs1⟩ := bind_eq_ok hs1
          obtain ⟨t3', hp2, hs1⟩ := bind_eq_ok hs1
          obtain ⟨t4', hp3, hok⟩ := bind_eq_ok hs1
          cases Result.ok_injective hok
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
          refine ⟨fun x hx => ?_, htodo⟩
          rcases vec_push_mem hp3 x hx with rfl | hx3
          · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.letBody hnd hc)⟩
          · rcases vec_push_mem hp2 x hx3 with rfl | hx2
            · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.letVal hnd hc)⟩
            · rcases vec_push_mem hp1 x hx2 with rfl | hx1
              · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.letTy hnd hc)⟩
              · exact hterms1 x hx1
        | Proj s2 idx a =>
          subst hvc
          obtain ⟨todo1', hpT, hs1⟩ := bind_eq_ok hs1
          obtain ⟨terms2', hpE, hok⟩ := bind_eq_ok hs1
          cases Result.ok_injective hok
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
          refine ⟨fun x hx => ?_, fun k hk => ?_⟩
          · rcases vec_push_mem hpE x hx with rfl | hx1
            · exact ⟨childLt (by simp [Layered.Check.nodeChildren]), fun c hc => heWalk c (.projRecv hnd hc)⟩
            · exact hterms1 x hx1
          · rcases vec_push_mem hpT k hk with hkEq | hk0
            · subst k; exact heWalk s2 (.projOwner hnd)
            · exact htodo k hk0
        | Bound _ | Free _ | «Sort» _ | Nat | Str =>
          cases Result.ok_injective hs1
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs2)
          exact ⟨hterms1, htodo⟩
      exact ih terms2 exprs2 todo1 res hcall hstep.1 hstep.2
    · simp only [hb] at hcall
      exact ih terms1 exprs1 todo res hcall hterms1 htodo

private theorem closure_of_loop0_defWalk {t : term.Terms} {ev : env.Environment}
    {kn : nbe.Known} {root : U32}
    (hstore : Layered.Terms.StoreOK t.u.levels t.scope)
    (hmap : DeclsMapAgree ev)
    (hvalLt : ∀ m d val hints, (natFreeWorld t ev kn).decl m = some d →
      d.kind = .Definition val hints → val.val < termLen t.scope) :
    ∀ (todo : alloc.vec.Vec U32) (t0 : term.Terms) (ev0 : env.Environment) (r0 : U32)
      (constants : std.collections.hash.map.HashMap String (Option U32)
        rustc_hash.FxBuildHasher alloc.alloc.Global)
      (names : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (exprs : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global)
      (terms : alloc.vec.Vec U32) (c : native.Closure),
      native.Closure.of_loop0 todo t0 ev0 r0 constants names exprs terms = .ok (some c) →
      t0 = t → ev0 = ev → terms.val = [] →
      (∀ k ∈ todo.val, DefWalk (natFreeWorld t ev kn) root k) →
      (∀ s d, (s, some d) ∈ constants.contents.entries →
        DefWalk (natFreeWorld t ev kn) root d ∧ native.spelling ev d = .ok s) →
      ∀ s d, (s, some d) ∈ c.constants.contents.entries →
        DefWalk (natFreeWorld t ev kn) root d ∧ native.spelling ev d = .ok s := by
  partial_induct native.Closure.of_loop0
  intro loop ih todo t0 ev0 r0 constants names exprs terms c hcall ht0 hev0 htermsNil htodo hconst
  subst t0 ev0
  obtain ⟨⟨opt, todo1⟩, hpop, hcall⟩ := bind_eq_ok hcall
  cases opt with
  | none =>
    cases Option.some.inj (Result.ok_injective hcall)
    exact hconst
  | some n =>
    obtain ⟨hnMem, htodo1Sub⟩ := vec_pop_mem hpop
    have hnWalk : DefWalk (natFreeWorld t ev kn) root n := htodo n hnMem
    have htodo1 : ∀ k ∈ todo1.val, DefWalk (natFreeWorld t ev kn) root k :=
      fun k hk => htodo k (htodo1Sub k hk)
    obtain ⟨⟨b, names1⟩, -, hcall⟩ := bind_eq_ok hcall
    obtain ⟨s, hs, hcall⟩ := bind_eq_ok hcall
    by_cases hb : b = true
    · simp only [hb, ↓reduceIte] at hs
      obtain ⟨i, -, hs⟩ := bind_eq_ok hs
      by_cases hgt : i > native.CLOSURE
      · simp only [hgt, ↓reduceIte] at hs
        cases Result.ok_injective hs
        cases Result.ok_injective hcall
      · simp only [hgt, ↓reduceIte] at hs
        obtain ⟨text, hsp, hs⟩ := bind_eq_ok hs
        obtain ⟨b1, -, hs⟩ := bind_eq_ok hs
        obtain ⟨constants1, hc1, hs⟩ := bind_eq_ok hs
        have hconst1 : ∀ s d, (s, some d) ∈ constants1.contents.entries →
            DefWalk (natFreeWorld t ev kn) root d ∧ native.spelling ev d = .ok s := by
          intro s' d' hmem
          by_cases hb1 : b1 = true
          · simp only [hb1, ↓reduceIte] at hc1
            obtain ⟨⟨_, c2⟩, hins, hok⟩ := bind_eq_ok hc1
            cases Result.ok_injective hok
            rcases Physical.hashmap_insert_entries_mem string_eq_spec hins s' (some d') hmem with ⟨_, hno⟩ | hold
            · cases hno
            · exact hconst s' d' hold
          · simp only [hb1] at hc1
            obtain ⟨⟨_, c2⟩, hins, hok⟩ := bind_eq_ok hc1
            cases Result.ok_injective hok
            rcases Physical.hashmap_insert_entries_mem string_eq_spec hins s' (some d') hmem with ⟨rfl, hsome⟩ | hold
            · cases Option.some.inj hsome; exact ⟨hnWalk, hsp⟩
            · exact hconst s' d' hold
        obtain ⟨m, hm, hs⟩ := bind_eq_ok hs
        obtain ⟨o1, hget, hs⟩ := bind_eq_ok hs
        cases o1 with
        | none =>
          cases Result.ok_injective hs
          exact ih todo1 t ev r0 constants1 names1 exprs terms c hcall rfl rfl htermsNil htodo1 hconst1
        | some decl =>
          obtain ⟨d, hd, hs⟩ := bind_eq_ok hs
          have hgetEnv : env.Environment.get ev n = .ok (.Ok d) := by
            have hdEq : d = decl := by
              simp only [lift, alloc.sync.Arc.deref] at hd
              exact (Result.ok_injective hd).symm
            rw [hdEq]
            exact (hmap n decl).mp (by rw [hm, bind_ok]; exact hget)
          have hdeclW : (natFreeWorld t ev kn).decl n = some (declInfoOf d) := by
            unfold natFreeWorld
            dsimp only
            rw [dite_eq_left ⟨d, hgetEnv⟩]
            have hch : (⟨d, hgetEnv⟩ : ∃ d, env.Environment.get ev n = .ok (.Ok d)).choose = d :=
              core.result.Result.Ok.inj (Result.ok_injective
                ((Exists.choose_spec (⟨d, hgetEnv⟩ : ∃ d, env.Environment.get ev n = .ok (.Ok d))).symm.trans hgetEnv))
            rw [hch]
          cases hdk : d.kind with
          | Definition value hints =>
            simp only [hdk] at hs
            obtain ⟨terms1, hpush, hs⟩ := bind_eq_ok hs
            obtain ⟨⟨exprs1, todo2, terms2⟩, hinner, hok⟩ := bind_eq_ok hs
            cases Result.ok_injective hok
            have hterms1 : ∀ e ∈ terms1.val, e.val < termLen t.scope ∧
                ∀ k, CTermNames (fun x => termCell t.scope x.val) e k →
                  DefWalk (natFreeWorld t ev kn) root k := by
              intro e he
              rcases vec_push_mem hpush e he with heEq | he0
              · subst e
                exact ⟨hvalLt n (declInfoOf d) value hints hdeclW hdk,
                  fun k hk => .step hnWalk hdeclW hdk hk⟩
              · rw [htermsNil] at he0; cases he0
            obtain ⟨htodo2, hterms2Nil⟩ :=
              closure_of_loop0_loop0_defWalk (kn := kn) (root := root) hstore
                ev r0 constants1 names1 n n decl value native.CLOSURE m
                terms1 exprs todo1 (exprs1, todo2, terms2) hinner hterms1 htodo1
            exact ih todo2 t ev r0 constants1 names1 exprs1 terms2 c hcall rfl rfl hterms2Nil htodo2 hconst1
          | _ =>
            simp only [hdk] at hs
            cases Result.ok_injective hs
            exact ih todo1 t ev r0 constants1 names1 exprs terms c hcall rfl rfl htermsNil htodo1 hconst1
    · simp only [hb] at hs
      cases Result.ok_injective hs
      exact ih todo1 t ev r0 constants names1 exprs terms c hcall rfl rfl htermsNil htodo1 hconst

private theorem exprDenotes_cTermNames_resolved {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {e c : U32}
    (hc : CTermNames (fun x => nodes x.val) e c) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)} {t : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnd Ξ φ e t → ∃ occ, B.resolve c = some occ := by
  induction hc with
  | const hcell =>
    intro _ _ _ _ _ hd
    cases hd with
    | const h1 hres _ _ _ => rw [hcell] at h1; cases h1; exact ⟨_, hres⟩
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | projOwner hcell =>
    intro _ _ _ _ _ hd
    cases hd with
    | proj h1 hres _ _ _ _ _ _ _ _ _ => rw [hcell] at h1; cases h1; exact ⟨_, hres⟩
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | projRecv hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | proj h1 _ _ _ _ _ _ hr _ _ _ => rw [hcell] at h1; cases h1; exact ih hr
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | appL hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | app h1 hf _ => rw [hcell] at h1; cases h1; exact ih hf
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | appR hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | app h1 _ ha => rw [hcell] at h1; cases h1; exact ih ha
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | lamDom hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | lam h1 ht _ => rw [hcell] at h1; cases h1; exact ih ht
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | lamBody hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | lam h1 _ hb => rw [hcell] at h1; cases h1; exact ih hb
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | piDom hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | pi h1 ht _ => rw [hcell] at h1; cases h1; exact ih ht
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | piBody hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | pi h1 _ hb => rw [hcell] at h1; cases h1; exact ih hb
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | letTy hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | letE h1 ht _ _ => rw [hcell] at h1; cases h1; exact ih ht
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | letVal hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | letE h1 _ hv _ => rw [hcell] at h1; cases h1; exact ih hv
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *
  | letBody hcell _ ih =>
    intro _ _ _ _ _ hd
    cases hd with
    | letE h1 _ _ hb => rw [hcell] at h1; cases h1; exact ih hb
    | _ => simp only [hcell, Option.some.injEq, reduceCtorEq] at *

private theorem defWalk_safe_footprint {t : term.Terms} {ev : env.Environment} {kn : nbe.Known}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {root d : U32}
    (hsub : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) (natFreeWorld t ev kn) S_drop)
    (hkept : S_drop root = false)
    (hfoot : CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ root)
    (hrootSafe : ∀ row, (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl root = some row → row.Safe)
    (hLagrees : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ (withTerms L t))
    (hw : DefWalk (natFreeWorld t ev kn) root d) :
    S_drop d = false ∧
    CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ d ∧
    ∀ row, (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl d = some row → row.Safe := by
  induction hw with
  | root => exact ⟨hkept, hfoot, hrootSafe⟩
  | @step m k dm val hints _ hdecl hkind hct ih =>
    obtain ⟨hkM, hfM, hsM⟩ := ih
    have hdeclM : (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl m = some dm := by
      rw [hsub.decl_clean m hkM]; exact hdecl
    have hdmSafe : dm.Safe := hsM dm hdeclM
    have hedge : CRowEdge (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) m k :=
      .defVal hdeclM hdmSafe hkind hct
    refine ⟨hsub.row_closed m dm k hdeclM hedge, .step hfM hedge, fun row hrow => ?_⟩
    obtain ⟨occM, hresM⟩ := hLagrees.resolvesSafeFoot m dm hfM hdeclM hdmSafe
    obtain ⟨_, _, _, _, _, _, _, _, _, hdef, _, _, _, _⟩ := hLagrees.declSound m dm occM hdeclM hresM
    obtain ⟨v₀, hvDen, _, _, _⟩ := hdef val hints hkind hdmSafe
    obtain ⟨occK, hresK⟩ := exprDenotes_cTermNames_resolved hct hvDen
    obtain ⟨dk, hdk, hdkSafe⟩ := hLagrees.resolveSafe k occK hresK
    rw [hrow] at hdk; cases hdk; exact hdkSafe

/-- Every handle returned by `native.Closure.get` on `native.Closure.of t ev root` lies in
`DefWalk` of `root` (hence in `CFootprint`, retained by `S_drop`, and safe under `WorldAgreesC`)
and has `native.spelling ev d` equal to the looked-up key (`native.rs:275-334`). -/
theorem closure_of_in_footprint {t : term.Terms} {ev : env.Environment} {kn : nbe.Known}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {root : U32} {c : native.Closure}
    (hstore : Layered.Terms.StoreOK t.u.levels t.scope)
    (hmap : DeclsMapAgree ev)
    (hvalLt : ∀ m d val hints, (natFreeWorld t ev kn).decl m = some d →
      d.kind = .Definition val hints → val.val < termLen t.scope)
    (hsub : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) (natFreeWorld t ev kn) S_drop)
    (hkept : S_drop root = false)
    (hfoot : CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ root)
    (hrootSafe : ∀ row, (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl root = some row → row.Safe)
    (hLagrees : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ (withTerms L t))
    (hcall : native.Closure.of t ev root = Result.ok (some c)) :
    ∀ text d, native.Closure.get c text = Result.ok (some d) →
      DefWalk (natFreeWorld t ev kn) root d ∧
      S_drop d = false ∧
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ d ∧
      (∀ row, (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl d = some row → row.Safe) ∧
      ∃ s : String, native.spelling ev d = Result.ok s ∧ StdModel.strOfString s = Result.ok text := by
  unfold native.Closure.of at hcall
  obtain ⟨constants, hcDef, hcall⟩ := bind_eq_ok hcall
  obtain ⟨names, -, hcall⟩ := bind_eq_ok hcall
  obtain ⟨exprs, -, hcall⟩ := bind_eq_ok hcall
  obtain ⟨y, hy, hcall⟩ := bind_eq_ok hcall
  simp only [lift] at hy
  cases Result.ok_injective hy
  have hcEmpty : constants.contents.entries = [] := by
    simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] at hcDef
    obtain ⟨_, _, hcDef⟩ := bind_eq_ok hcDef
    cases Result.ok_injective hcDef; rfl
  have htodo0 : ∀ k ∈ (alloc.slice.Slice.into_vec
      (Std.Array.to_slice (Array.make 1#usize ([root]) : Array U32 1#usize))).val,
      DefWalk (natFreeWorld t ev kn) root k := by
    intro k hk
    have : k = root := by
      simp only [alloc.slice.Slice.into_vec, Layered.Check.to_slice_make_val,
        alloc.vec.Vec.val, List.mem_singleton] at hk
      exact hk
    subst this; exact .root
  have hloop := closure_of_loop0_defWalk (kn := kn) (root := root) hstore hmap hvalLt
    _ t ev root constants names exprs (alloc.vec.Vec.new U32) c hcall rfl rfl rfl htodo0
    (fun s d hmem => by rw [hcEmpty] at hmem; cases hmem)
  intro text d hget
  unfold native.Closure.get at hget
  obtain ⟨opt, hmapGet, hget⟩ := bind_eq_ok hget
  cases opt with
  | none => cases Result.ok_injective hget
  | some o1 =>
    cases o1 with
    | none => cases Result.ok_injective hget
    | some d' =>
      have hdEq : d' = d := Option.some.inj (Result.ok_injective hget)
      subst hdEq
      obtain ⟨s, htoStr, hmem⟩ := hashmap_get_string_str_mem hmapGet
      obtain ⟨hw, hsp⟩ := hloop s d' hmem
      obtain ⟨hkD, hfD, hsD⟩ := defWalk_safe_footprint hsub hkept hfoot hrootSafe hLagrees hw
      exact ⟨hw, hkD, hfD, hsD, s, hsp, htoStr⟩

/-! ### 4. Masked verifier initialization (`verifier_init_state_world`) -/

private theorem rawUnivDenotes_mono {src₀ src₁ : Nat → Option level_ast.Univ}
    (hExt : ∀ i u, src₀ i = some u → src₁ i = some u)
    {ps : List U32} {hnd : ps.Nodup} {l : U32} {u : RawLevel ps.length}
    (h : RawUnivDenotes src₀ ps hnd l u) : RawUnivDenotes src₁ ps hnd l u := by
  induction h with
  | zero h1 => exact .zero (hExt _ _ h1)
  | param h1 hp => exact .param (hExt _ _ h1) hp
  | succ h1 _ ih => exact .succ (hExt _ _ h1) ih
  | max h1 _ _ ih1 ih2 => exact .max (hExt _ _ h1) ih1 ih2
  | imax h1 _ _ ih1 ih2 => exact .imax (hExt _ _ h1) ih1 ih2

private theorem rawUnivEval_mono {src₀ src₁ : Nat → Option level_ast.Univ}
    (hExt : ∀ i u, src₀ i = some u → src₁ i = some u) {l : U32} {u : Lvl}
    (h : RawUnivEval src₀ l u) : RawUnivEval src₁ l u := by
  induction h with
  | zero h1 => exact .zero (hExt _ _ h1)
  | param h1 => exact .param (hExt _ _ h1)
  | succ h1 _ ih => exact .succ (hExt _ _ h1) ih
  | max h1 _ _ ih1 ih2 => exact .max (hExt _ _ h1) ih1 ih2
  | imax h1 _ _ ih1 ih2 => exact .imax (hExt _ _ h1) ih1 ih2

private theorem univDenotes_mono_levels {src₀ src₁ : Nat → Option level_ast.Univ}
    (hExt : ∀ i u, src₀ i = some u → src₁ i = some u) {ps : List U32} {hnd : ps.Nodup}
    {l : U32} {u : Level ps.length} (h : UnivDenotes src₀ ps hnd l u) :
    UnivDenotes src₁ ps hnd l u := by
  obtain ⟨r, hr, heq⟩ := h
  exact ⟨r, rawUnivDenotes_mono hExt hr, heq⟩

private theorem exprDenotes_mono_levels {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {src₀ src₁ : Nat → Option level_ast.Univ}
    (hExt : ∀ i u, src₀ i = some u → src₁ i = some u)
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes src₀ ps hnd Ξ φ e t) :
    ExprDenotes E K B nodes src₁ ps hnd Ξ φ e t := by
  induction h with
  | bound hlt hc => exact .bound hlt hc
  | free hc hf => exact .free hc hf
  | sort hc hu => exact .sort hc (univDenotes_mono_levels hExt hu)
  | const hc hr hco hus hd =>
    exact .const hc hr hco (hus.imp fun _ _ h => univDenotes_mono_levels hExt h) hd
  | app hc _ _ ih1 ih2 => exact .app hc ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam hc ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi hc ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE hc ih1 ih2 ih3
  | proj hc h1 h2 h3 h4 h5 h6 _ h8 h9 h10 ih =>
    exact .proj hc h1 h2 h3 h4 h5 h6 ih h8 h9 h10
  | natLit hc h1 => exact .natLit hc h1
  | strLit hc h1 => exact .strLit hc h1

private theorem rowReadsAsC_mono_levels {L : LogicalWorld} {src₁ : Nat → Option level_ast.Univ}
    (hExt : ∀ i u, L.srcLevels i = some u → src₁ i = some u)
    {d : DeclInfo} {occ : Occurrence} (h : RowReadsAsC L d occ) :
    RowReadsAsC { L with srcLevels := src₁ } d occ := by
  obtain ⟨rc, hnd, ty₀, u, hco, hden, hpt, htyp, hcoord, hdef, hind, hctor, hrec, hquot⟩ := h
  refine ⟨rc, hnd, ty₀, u, hco, exprDenotes_mono_levels hExt hden, hpt, htyp, hcoord,
    fun val hints hk hsafe => ?_, fun np ni ctors rec refl nst all res idx hk => ?_,
    hctor, fun np ni nm nmin rules k ind hk => ?_, hquot⟩
  · obtain ⟨v₀, hv, hp, ht, hc⟩ := hdef val hints hk hsafe
    exact ⟨v₀, exprDenotes_mono_levels hExt hv, hp, ht, hc⟩
  · obtain ⟨ι, η, sSort, dec, e1, e2, e3, e4, e5, e6, e7, e8, e9, u_res, hEq, hresEv, hresDen⟩ :=
      hind np ni ctors rec refl nst all res idx hk
    exact ⟨ι, η, sSort, dec, e1, e2, e3, e4, e5, e6, e7, e8, e9,
      u_res, hEq, rawUnivEval_mono hExt hresEv, hresDen⟩
  · obtain ⟨ι, η, sSort, dec, occInd, hpsLen, e1, e2, e3, e4, e5, e6, e7, e8, e9, f⟩ :=
      hrec np ni nm nmin rules k ind hk
    refine ⟨ι, η, sSort, dec, occInd, hpsLen, e1, e2, e3, e4, e5, e6, e7, e8, e9, ?_⟩
    dsimp only
    intro r hr
    obtain ⟨c, occC, rhs₀, a1, a2, a3, a4, a5, a6, a7⟩ := f r hr
    exact ⟨c, occC, rhs₀, a1, a2, a3, exprDenotes_mono_levels hExt a4, a5, a6, a7⟩

private theorem crowEdge_of_node_decl_eq {W₁ W₂ : Layered.Nbe.World}
    (hNode : W₂.node = W₁.node) (hDecl : W₂.decl = W₁.decl) {m k : U32}
    (he : CRowEdge W₁ m k) : CRowEdge W₂ m k := by
  cases he with
  | ty h1 h2 => exact .ty (hDecl.symm ▸ h1) (hNode.symm ▸ h2)
  | defVal h1 h2 h3 h4 => exact .defVal (hDecl.symm ▸ h1) h2 h3 (hNode.symm ▸ h4)
  | recRuleCtor h1 h2 h3 => exact .recRuleCtor (hDecl.symm ▸ h1) h2 h3
  | recRuleRhs h1 h2 h3 h4 => exact .recRuleRhs (hDecl.symm ▸ h1) h2 h3 (hNode.symm ▸ h4)
  | ctorInduct h1 h2 => exact .ctorInduct (hDecl.symm ▸ h1) h2
  | recInduct h1 h2 => exact .recInduct (hDecl.symm ▸ h1) h2
  | indCtor h1 h2 h3 => exact .indCtor (hDecl.symm ▸ h1) h2 h3
  | indAll h1 h2 h3 => exact .indAll (hDecl.symm ▸ h1) h2 h3

private theorem cfootprint_of_node_decl_eq {W₁ W₂ : Layered.Nbe.World}
    {g : GenContextC} {K₀ : U32 → Prop}
    (hNode : W₂.node = W₁.node) (hDecl : W₂.decl = W₁.decl) {m : U32}
    (hf : CFootprint W₁ g K₀ m) : CFootprint W₂ g K₀ m := by
  induction hf with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ he ih => exact .step ih (crowEdge_of_node_decl_eq hNode hDecl he)

private theorem worldAgreesC_of_level_update {W₁ W₂ : Layered.Nbe.World}
    {g : GenContextC} {K₀ : U32 → Prop}
    {L₁ L₂ : LogicalWorld} {src₂ : Nat → Option level_ast.Univ}
    (hL : L₂ = { L₁ with srcLevels := src₂ })
    (hNode : W₂.node = W₁.node)
    (hDecl : W₂.decl = W₁.decl)
    (hKnown : W₂.known = W₁.known)
    (hNatOp : W₂.natOp = W₁.natOp)
    (hAuth : W₂.authorized = W₁.authorized)
    (hSrcExt : ∀ i u, L₁.srcLevels i = some u → src₂ i = some u)
    (hSrcAg : ∀ i u, W₂.srcLevel i = some u → src₂ i = some u)
    (hLevAg : ∀ l u, W₂.level l = some u → RawUnivEval src₂ l u)
    (hAg : WorldAgreesC W₁ g K₀ L₁) :
    WorldAgreesC W₂ g K₀ L₂ := by
  subst hL
  have hFoot : ∀ {n}, CFootprint W₂ g K₀ n → CFootprint W₁ g K₀ n :=
    cfootprint_of_node_decl_eq hNode.symm hDecl.symm
  cases W₁; cases W₂
  dsimp only at hNode hDecl hKnown hNatOp hAuth hSrcAg hLevAg hFoot
  subst hNode hDecl hKnown hNatOp hAuth
  exact
    { declSound := fun n d occ hdn hocc =>
        rowReadsAsC_mono_levels hSrcExt (hAg.declSound n d occ hdn hocc)
      resolveSafe := hAg.resolveSafe
      resolvesSafeFoot := fun n d hf hdn hs => hAg.resolvesSafeFoot n d (hFoot hf) hdn hs
      spellingsAgree := hAg.spellingsAgree
      knownMatch :=
        { nat := hAg.knownMatch.nat
          nat_zero := hAg.knownMatch.nat_zero
          nat_succ := hAg.knownMatch.nat_succ
          string := hAg.knownMatch.string
          string_of_list := hAg.knownMatch.string_of_list
          char_ := hAg.knownMatch.char_
          char_of_nat := hAg.knownMatch.char_of_nat
          list := hAg.knownMatch.list
          list_nil := hAg.knownMatch.list_nil
          list_cons := hAg.knownMatch.list_cons
          bool_true := hAg.knownMatch.bool_true
          bool_false := hAg.knownMatch.bool_false
          eager_reduce := hAg.knownMatch.eager_reduce
          and_ := hAg.knownMatch.and_ }
      nodesAgree := hAg.nodesAgree
      nodesAgreeInv := hAg.nodesAgreeInv
      ctorCoordKind := hAg.ctorCoordKind
      srcLevelsAgree := hSrcAg
      levelsAgree := hLevAg
      reservedBuiltins := hAg.reservedBuiltins
      nativeSound := hAg.nativeSound
      propProjMotiveOK := hAg.propProjMotiveOK }

private theorem worldSubClosed_of_level_update {W₁ W₂ : Layered.Nbe.World} {S_drop : U32 → Bool}
    (hNode : W₂.node = W₁.node)
    (hDecl : W₂.decl = W₁.decl)
    (hKnown : W₂.known = W₁.known)
    (hNatOp : W₂.natOp = W₁.natOp)
    (hAuth : W₂.authorized = W₁.authorized)
    (hsub : Layered.Check.WorldSubClosed (Layered.Check.maskWorld W₁ S_drop) W₁ S_drop) :
    Layered.Check.WorldSubClosed (Layered.Check.maskWorld W₂ S_drop) W₂ S_drop := by
  have hEdge : ∀ {n m}, CRowEdge (Layered.Check.maskWorld W₂ S_drop) n m →
      CRowEdge (Layered.Check.maskWorld W₁ S_drop) n m :=
    crowEdge_of_node_decl_eq
      (by simp only [Layered.Check.maskWorld, hNode.symm])
      (by funext m; simp only [Layered.Check.maskWorld, hDecl.symm])
  cases W₁; cases W₂
  dsimp only at hNode hDecl hKnown hNatOp hAuth hEdge
  subst hNode hDecl hKnown hNatOp hAuth
  exact
    { node_eq := rfl
      srcLevel_eq := rfl
      level_eq := rfl
      known_eq := rfl
      natOp_eq := rfl
      authorized_clean := hsub.authorized_clean
      decl_clean := hsub.decl_clean
      decl_new := hsub.decl_new
      row_closed := fun n d m hdn he => hsub.row_closed n d m hdn (hEdge he)
      decl_ty_clean := hsub.decl_ty_clean
      decl_def_clean := hsub.decl_def_clean
      decl_rec_clean := hsub.decl_rec_clean }

private theorem maskWorld_natFreeWorld_decl (t : term.Terms) (ev : env.Environment)
    (kn : nbe.Known) (S_drop : U32 → Bool) :
    (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl =
      fun n => if S_drop n then none else
        @dite (Option DeclInfo) (∃ d : env.Decl, env.Environment.get ev n = Result.ok (.Ok d))
          (Classical.propDecidable _)
          (fun h => some (declInfoOf h.choose)) (fun _ => none) := rfl

private theorem maskWorld_natFreeWorld_known (t : term.Terms) (ev : env.Environment)
    (kn : nbe.Known) (S_drop : U32 → Bool) :
    (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).known = kn := rfl

private theorem maskWorld_natFreeWorld_natOp (t : term.Terms) (ev : env.Environment)
    (kn : nbe.Known) (S_drop : U32 → Bool) :
    (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).natOp =
      fun n =>
        @dite (Option native.Op)
          (∃ op s, arenaCell ev.names n.val = some s ∧ native.Op.of s = Result.ok (some op))
          (Classical.propDecidable _)
          (fun h => some h.choose) (fun _ => none) := rfl

private theorem maskWorld_natFreeWorld_authorized (t : term.Terms) (ev : env.Environment)
    (kn : nbe.Known) (S_drop : U32 → Bool) :
    (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).authorized = fun _ => False := rfl

private theorem maskWorld_natFreeWorld_fields_eq {t₁ t₂ : term.Terms} {ev : env.Environment}
    {kn : nbe.Known} {S_drop : U32 → Bool} (hscope : t₂.scope = t₁.scope) :
    (Layered.Check.maskWorld (natFreeWorld t₂ ev kn) S_drop).node =
      (Layered.Check.maskWorld (natFreeWorld t₁ ev kn) S_drop).node ∧
    (Layered.Check.maskWorld (natFreeWorld t₂ ev kn) S_drop).decl =
      (Layered.Check.maskWorld (natFreeWorld t₁ ev kn) S_drop).decl ∧
    (Layered.Check.maskWorld (natFreeWorld t₂ ev kn) S_drop).known =
      (Layered.Check.maskWorld (natFreeWorld t₁ ev kn) S_drop).known ∧
    (Layered.Check.maskWorld (natFreeWorld t₂ ev kn) S_drop).natOp =
      (Layered.Check.maskWorld (natFreeWorld t₁ ev kn) S_drop).natOp ∧
    (Layered.Check.maskWorld (natFreeWorld t₂ ev kn) S_drop).authorized =
      (Layered.Check.maskWorld (natFreeWorld t₁ ev kn) S_drop).authorized ∧
    (∀ i u, (Layered.Check.maskWorld (natFreeWorld t₂ ev kn) S_drop).srcLevel i = some u →
      arenaCell t₂.u.levels i = some u) ∧
    (∀ l u, (Layered.Check.maskWorld (natFreeWorld t₂ ev kn) S_drop).level l = some u →
      RawUnivEval (arenaCell t₂.u.levels) l u) := by
  refine ⟨by funext e; simp only [Layered.Check.maskWorld, natFreeWorld, hscope],
    (maskWorld_natFreeWorld_decl t₂ ev kn S_drop).trans (maskWorld_natFreeWorld_decl t₁ ev kn S_drop).symm,
    (maskWorld_natFreeWorld_known t₂ ev kn S_drop).trans (maskWorld_natFreeWorld_known t₁ ev kn S_drop).symm,
    (maskWorld_natFreeWorld_natOp t₂ ev kn S_drop).trans (maskWorld_natFreeWorld_natOp t₁ ev kn S_drop).symm,
    (maskWorld_natFreeWorld_authorized t₂ ev kn S_drop).trans (maskWorld_natFreeWorld_authorized t₁ ev kn S_drop).symm,
    fun _ _ h => h, fun l u hl => ?_⟩
  unfold Layered.Check.maskWorld natFreeWorld at hl
  dsimp only at hl
  split at hl
  · rename_i hex
    cases Option.some.inj hl
    exact Layered.Check.rawUnivEval_of_lvlEval_eq (fun _ => rfl) hex.choose_spec
  · cases hl

private theorem worldAgreesC_mono_levels {t built : term.Terms} {ev : env.Environment}
    {knW : nbe.Known} {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    (hscope : built.scope = t.scope)
    (hlevExt : ArenaExtends t.u.levels built.u.levels)
    (hLsrc : L.srcLevels = arenaCell t.u.levels)
    (hAg : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ (withTerms L t)) :
    WorldAgreesC (Layered.Check.maskWorld (natFreeWorld built ev knW) S_drop) g K₀
      (withTerms (withTermsLevels L built) built) := by
  have hExt : ∀ i u, (withTerms L t).srcLevels i = some u → arenaCell built.u.levels i = some u := by
    intro i u h
    simp only [withTerms, hLsrc] at h
    exact hlevExt i u h
  have hL : withTerms (withTermsLevels L built) built =
      { withTerms L t with srcLevels := arenaCell built.u.levels } := by
    simp only [withTerms, withTermsLevels, hscope]
  obtain ⟨hN, hD, hK, hOp, hA, hS, hLev⟩ := maskWorld_natFreeWorld_fields_eq (ev := ev) (kn := knW) (S_drop := S_drop) hscope
  exact worldAgreesC_of_level_update hL hN hD hK hOp hA hExt hS hLev hAg

private theorem declsTermsIn_of_envOK {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (hstore : Layered.Terms.StoreOK t.u.levels t.scope)
    (henvOK : Layered.Check.EnvOK t ev ctx rows) :
    DeclsTermsIn t ev kn := by
  intro n d hdecl
  unfold natFreeWorld at hdecl
  dsimp only at hdecl
  split at hdecl
  · rename_i hex
    cases Option.some.inj hdecl
    have hrow : rows n = some hex.choose :=
      (Layered.Check.env_get_rows henvOK.table n hex.choose).mp hex.choose_spec
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨r, hr, -⟩ := henvOK.tyClosed n _ hrow
      exact Layered.Check.rawTermDenotes_lt hstore.terms.store hr
    · intro val hints hk
      obtain ⟨r, hr, -⟩ := henvOK.valueClosed n _ val hints hrow hk
      exact Layered.Check.rawTermDenotes_lt hstore.terms.store hr
    · intro np ni nm nmin rules k ind r hk hmem
      obtain ⟨rr, hrr, -⟩ := henvOK.rhsClosed n _ np ni nm nmin rules k ind r hrow hk hmem
      exact Layered.Check.rawTermDenotes_lt hstore.terms.store hrr
  · cases hdecl

/-- Starting a `native.Verifier` from Twin `Engine.without_native` + `Terms.succ 0` + `native.boolean`
establishes `VState` (with `next = 0`) and masked `VWorld` at `withTermsLevels L built`. -/
theorem verifier_init_state_world {t built : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn knW : nbe.Known} {S_drop : U32 → Bool}
    {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {hb : U64} {en : nbe.Engine} {one nat zero succ : U32}
    {boolean : Option (U32 × U32 × U32)}
    {owner : Option InputId} {q1 q2 q3 rest1 rest2 rest3 : Cursor pureSignature}
    (hphys : VerifyPhysOK t ev ctx kn)
    (hkn : nbe.Known.new ev ctx = Result.ok kn)
    (hknExt : KnownExtends kn knW)
    (hnat : kn.nat = some nat) (hzero : kn.nat_zero = some zero) (hsucc : kn.nat_succ = some succ)
    (legal1 : AllReplies (LegalReply pureClosures owner) q1)
    (hen : let body := Twin.Body.Kernel.nbe.Engine.without_native t ev { ctx with «opaque» := none } hb native.DEPTH
      body.eval body.entry q1 = .ok (en, rest1))
    (legal2 : AllReplies (LegalReply pureClosures owner) q2)
    (hone : let body := Twin.Body.Kernel.term.Terms.succ en.t 0#u32
      body.eval body.entry q2 = .ok ((one, built), rest2))
    (legal3 : AllReplies (LegalReply pureClosures owner) q3)
    (hbool : let body := Twin.Body.Kernel.native.boolean ev kn
      body.eval body.entry q3 = .ok (boolean, rest3))
    (hLps : L.ps = List.nil) (hLsafe : L.unsafe_ = false)
    (hLsrc : L.srcLevels = arenaCell t.u.levels)
    (hsub : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) (natFreeWorld t ev knW) S_drop)
    (hclean : Layered.Check.KnownClean (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) S_drop)
    (hLagrees : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ (withTerms L t))
    (hPeano : CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ nat ∧
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ zero ∧
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ succ ∧
      DenotesHead L nat 0 P.nat ∧ DenotesHead L zero 0 P.zero ∧
      DenotesHead L succ 0 P.succ ∧ ∀ k, litN L.E L.B k = some (P.lit k))
    (hBools : ∀ b ff tt, native.boolean ev kn = Result.ok (some (b, ff, tt)) →
      ∃ B, Bl = some B ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ b ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ ff ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ tt ∧
        S_drop b = false ∧ S_drop ff = false ∧ S_drop tt = false ∧
        DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt) :
    ∃ G Δ,
      let v : native.Verifier := ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩
      VState G Δ v ∧ VWorld v S_drop g K₀ (withTermsLevels L built) P Bl := by
  obtain ⟨rows, envOK⟩ := hphys.envOK
  obtain ⟨G, Δ, st0, hp, hu, hpa, hdep, hctx0, het, heenv, hect, hekn⟩ :=
    Layered.Check.verifier_state_newP hphys.storeOK hphys.levelsWF hphys.instOK
      envOK hkn hphys.knownRes legal1 hen
  obtain ⟨st1, ext1, hscope1, hzero1, hone1, -, -⟩ :=
    Layered.Check.verifier_oneP st0 legal2 hone
  have hscopeEq : built.scope = t.scope := hscope1.trans (congrArg term.Terms.scope het)
  have hlevExt : ArenaExtends t.u.levels built.u.levels := by
    have := ext1.levelsExt
    rwa [het] at this
  have hboolSrc : native.boolean ev kn = .ok boolean :=
    native_boolean_srcP envOK.declsFlat legal3 hbool
  let v : native.Verifier := ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩
  have hstV : VState G Δ v :=
    { vs := ⟨rows, st1⟩
      declsIn := declsTermsIn_of_envOK st1.store st1.envOK
      closed := ⟨hp, hu, hpa, hdep, hctx0⟩
      levelZero := hzero1
      levelOne := hone1 }
  have hFootMove : ∀ {m}, CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ m →
      CFootprint (maskedNatFree v S_drop) g K₀ m :=
    cfootprint_of_node_decl_eq
      (by funext e; simp [maskedNatFree, Layered.Check.maskWorld, natFreeWorld, v, hscopeEq])
      (by funext m; dsimp only [maskedNatFree, Layered.Check.maskWorld, natFreeWorld, v]; rw [heenv])
  have hsubBuilt : Layered.Check.WorldSubClosed (maskedNatFreeAt v S_drop knW)
      (natFreeWorld v.en.t v.en.env knW) S_drop := by
    have hEq1 : maskedNatFreeAt v S_drop knW =
        Layered.Check.maskWorld (natFreeWorld built ev knW) S_drop := by
      dsimp only [maskedNatFreeAt, v]; rw [heenv]
    have hEq2 : natFreeWorld v.en.t v.en.env knW = natFreeWorld built ev knW := by
      dsimp only [v]; rw [heenv]
    rw [hEq1, hEq2]
    exact worldSubClosed_of_level_update
      (W₁ := natFreeWorld t ev knW)
      (by funext e; simp [natFreeWorld, hscopeEq]) rfl rfl rfl rfl hsub
  have hAgBuilt : WorldAgreesC (maskedNatFreeAt v S_drop knW) g K₀ (withTerms (withTermsLevels L built) v.en.t) := by
    have hEq1 : maskedNatFreeAt v S_drop knW =
        Layered.Check.maskWorld (natFreeWorld built ev knW) S_drop := by
      dsimp only [maskedNatFreeAt, v]; rw [heenv]
    have hvt : v.en.t = built := rfl
    rw [hEq1, hvt]
    exact worldAgreesC_mono_levels hscopeEq hlevExt hLsrc hLagrees
  have hcleanBuilt : Layered.Check.KnownClean (maskedNatFreeAt v S_drop knW) S_drop :=
    knownClean_of_known_eq (by simp only [maskedNatFreeAt, Layered.Check.maskWorld, natFreeWorld]) hclean
  have hPeanoV : PeanoMatch v S_drop g K₀ (withTermsLevels L built) P :=
    { footNat := hFootMove hPeano.1
      footZero := hFootMove hPeano.2.1
      footSucc := hFootMove hPeano.2.2.1
      keptNat := hclean.1 nat (hknExt.nat nat hnat)
      keptZero := hclean.2.1 zero (hknExt.nat_zero zero hzero)
      keptSucc := hclean.2.2.1 succ (hknExt.nat_succ.trans hsucc)
      nat := hPeano.2.2.2.1
      zero := hPeano.2.2.2.2.1
      succ := hPeano.2.2.2.2.2.1
      litEq := hPeano.2.2.2.2.2.2 }
  refine ⟨G, Δ, hstV,
    { psEmpty := hLps
      safe := hLsafe
      srcLevels := rfl
      world := ⟨knW, by simp only [hekn]; exact hknExt, hsubBuilt, hcleanBuilt, hAgBuilt⟩
      peano := hPeanoV
      bools := fun b ff tt hopt => by
        have hbt : native.boolean ev kn = .ok (some (b, ff, tt)) := by
          rw [hboolSrc]; exact congrArg Result.ok hopt
        obtain ⟨B, hB, hfB, hfF, hfT, hkB, hkF, hkT, hdB, hdF, hdT⟩ := hBools b ff tt hbt
        exact ⟨B, hB, ⟨hFootMove hfB, hFootMove hfF, hFootMove hfT, hkB, hkF, hkT, hdB, hdF, hdT⟩⟩ }⟩


/-! ### 5. Single-run strong induction (`native_verify_verifiedClosed`) -/

private theorem natFreeWorld_of_cells {t t' : term.Terms} {ev : env.Environment} {kn : nbe.Known}
    (hn : termCell t'.scope = termCell t.scope) (hl : arenaCell t'.u.levels = arenaCell t.u.levels) :
    natFreeWorld t' ev kn = natFreeWorld t ev kn := by
  unfold natFreeWorld
  rw [hn, hl]

private theorem opOfSpelling_unique {ev : env.Environment} {n : U32} {op₁ op₂ : native.Op}
    (h1 : opOfSpelling ev n op₁) (h2 : opOfSpelling ev n op₂) : op₁ = op₂ := by
  obtain ⟨s₁, hs₁, ho₁⟩ := h1
  obtain ⟨s₂, hs₂, ho₂⟩ := h2
  have hseq := Result.ok_injective (hs₁.symm.trans hs₂)
  subst hseq
  exact Option.some.inj (Result.ok_injective (ho₁.symm.trans ho₂))

private theorem boolean_unpack {ev : env.Environment} {kn : nbe.Known} {b ff tt : U32}
    (hmap : DeclsMapAgree ev)
    (hbool : native.boolean ev kn = Result.ok (some (b, ff, tt))) :
    kn.bool_false = some ff ∧ kn.bool_true = some tt ∧
    (∃ dT npT nfT, env.Environment.get ev tt = Result.ok (.Ok dT) ∧
      dT.kind = .Constructor b npT nfT) ∧
    (∃ dF npF nfF, env.Environment.get ev ff = Result.ok (.Ok dF) ∧
      dF.kind = .Constructor b npF nfF) := by
  unfold native.boolean at hbool
  cases hff : kn.bool_false with
  | none => rw [hff] at hbool; cases Result.ok_injective hbool
  | some val =>
    rw [hff] at hbool
    cases htt : kn.bool_true with
    | none => rw [htt] at hbool; cases Result.ok_injective hbool
    | some val1 =>
      rw [htt] at hbool
      obtain ⟨m, hm, hbool⟩ := bind_eq_ok hbool
      obtain ⟨o, ho, hbool⟩ := bind_eq_ok hbool
      cases o with
      | none => cases Result.ok_injective hbool
      | some dT =>
        obtain ⟨dT', hdT', hbool⟩ := bind_eq_ok hbool
        have hdTeq : dT' = dT := Result.ok_injective hdT' |>.symm
        subst dT'
        cases hdkT : dT.kind with
        | Constructor ind npT nfT =>
          simp only [hdkT] at hbool
          obtain ⟨m1, hm1, hbool⟩ := bind_eq_ok hbool
          obtain ⟨o1, ho1, hbool⟩ := bind_eq_ok hbool
          cases o1 with
          | none => cases Result.ok_injective hbool
          | some dF =>
            obtain ⟨dF', hdF', hbool⟩ := bind_eq_ok hbool
            have hdFeq : dF' = dF := Result.ok_injective hdF' |>.symm
            subst dF'
            cases hdkF : dF.kind with
            | Constructor other npF nfF =>
              simp only [hdkF] at hbool
              by_cases hne : (ind != other) = true
              · simp only [hne, ↓reduceIte] at hbool; cases Result.ok_injective hbool
              · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hbool
                have hpair := Option.some.inj (Result.ok_injective hbool)
                obtain ⟨rfl, hpair2⟩ := Prod.mk.inj hpair
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
                have hindEq : ind = other := by
                  simp only [bne_iff_ne, ne_eq, not_not] at hne
                  exact hne
                subst hindEq
                have hgetT : env.Environment.get ev val1 = .ok (.Ok dT) :=
                  (hmap val1 dT).mp (by rw [hm, bind_ok]; exact ho)
                have hgetF : env.Environment.get ev val = .ok (.Ok dF) :=
                  (hmap val dF).mp (by rw [hm1, bind_ok]; exact ho1)
                exact ⟨rfl, rfl, ⟨dT, npT, nfT, hgetT, hdkT⟩, ⟨dF, npF, nfF, hgetF, hdkF⟩⟩
            | _ => simp only [hdkF] at hbool; cases Result.ok_injective hbool
        | _ => simp only [hdkT] at hbool; cases Result.ok_injective hbool

private theorem boolean_kept_of_clean {t : term.Terms} {ev : env.Environment}
    {kn knW : nbe.Known} {S_drop : U32 → Bool} {b ff tt : U32}
    (hmap : DeclsMapAgree ev) (hknExt : KnownExtends kn knW)
    (hsub : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) (natFreeWorld t ev knW) S_drop)
    (hclean : Layered.Check.KnownClean (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) S_drop)
    (hbool : native.boolean ev kn = Result.ok (some (b, ff, tt))) :
    S_drop b = false ∧ S_drop ff = false ∧ S_drop tt = false := by
  obtain ⟨hff, htt, ⟨dT, npT, nfT, hgetT, hdkT⟩, -⟩ := boolean_unpack hmap hbool
  have hkT : S_drop tt = false := hclean.2.2.2.1 tt (hknExt.bool_true tt htt)
  have hkF : S_drop ff = false := hclean.2.2.2.2 ff (hknExt.bool_false ff hff)
  have hdeclW : (natFreeWorld t ev knW).decl tt = some (declInfoOf dT) := by
    classical
    unfold natFreeWorld
    dsimp only
    rw [dite_eq_left ⟨dT, hgetT⟩]
    have hch : (⟨dT, hgetT⟩ : ∃ d, env.Environment.get ev tt = .ok (.Ok d)).choose = dT :=
      core.result.Result.Ok.inj (Result.ok_injective
        ((Exists.choose_spec (⟨dT, hgetT⟩ : ∃ d, env.Environment.get ev tt = .ok (.Ok d))).symm.trans hgetT))
    rw [hch]
  have hdeclM : (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop).decl tt = some (declInfoOf dT) := by
    rw [hsub.decl_clean tt hkT]; exact hdeclW
  have hkB : S_drop b = false :=
    hsub.row_closed tt (declInfoOf dT) b hdeclM (.ctorInduct hdeclM hdkT)
  exact ⟨hkB, hkF, hkT⟩

private theorem natFreeWorld_decl_of_lookup {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    (henv : Layered.Check.EnvOK t ev ctx rows) {m : U32} {d : env.Decl}
    (hlook : lookupDeclInMap ev.decls m = Result.ok (some d)) :
    (natFreeWorld t ev kn).decl m = some (declInfoOf d) := by
  have hget : env.Environment.get ev m = Result.ok (.Ok d) := by
    rw [Layered.Check.env_get_rows henv.table]
    have hrow : rows m = some d := Result.ok_injective ((henv.table.map m).symm.trans hlook)
    rw [hrow]
  classical
  unfold natFreeWorld
  dsimp only
  rw [dite_eq_left ⟨d, hget⟩]
  have hch : (⟨d, hget⟩ : ∃ d, env.Environment.get ev m = .ok (.Ok d)).choose = d :=
    core.result.Result.Ok.inj (Result.ok_injective
      ((Exists.choose_spec (⟨d, hget⟩ : ∃ d, env.Environment.get ev m = .ok (.Ok d))).symm.trans hget))
  rw [hch]

private theorem denotesHead_of_safe_row {t : term.Terms} {ev : env.Environment} {knW : nbe.Known}
    {S_drop : U32 → Bool} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {m : U32} {d : DeclInfo}
    (hLagrees : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ (withTerms L t))
    (hfoot : CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ m)
    (hdecl : (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop).decl m = some d)
    (hsafe : d.Safe) (hparams : d.params = []) :
    ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM := by
  obtain ⟨occ, hres⟩ := hLagrees.resolvesSafeFoot m d hfoot hdecl hsafe
  obtain ⟨rc, _, _, _, hco, _, _, _, hhead, _⟩ := hLagrees.declSound m d occ hdecl hres
  obtain ⟨hM, hden, _⟩ := hhead (ℓ := 0) List.nil (by simp [hparams])
  exact ⟨hM, occ, rc, hres, hco, hden⟩

start_proof native_verify_rank {ev : env.Environment}
    {ctx : synthetic.Context} {kn knW : nbe.Known} {g : GenContextC} {K₀ : U32 → Prop}
    {S_drop : U32 → Bool}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    (hkn : nbe.Known.new ev ctx = Result.ok kn)
    (hknExt : KnownExtends kn knW)
    (hLps : L.ps = List.nil) (hLsafe : L.unsafe_ = false) :
    ∀ (r : Nat) {t t' : term.Terms} {vs vs' : Layered.Check.NativeVerdicts}
      {n : U32} {op : native.Op} {hOp : Expr L.ζ 0 0}
      {owner : Option InputId} {used : Cursor pureSignature},
      (opToNatBinOp op).rank = r →
      Layered.Check.NativeVerifierRun t ev ctx vs n t' vs' owner used →
      VerifyPhysOK t ev ctx kn →
      L.srcLevels = arenaCell t.u.levels →
      Layered.Check.WorldSubClosed
        (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) (natFreeWorld t ev knW) S_drop →
      Layered.Check.KnownClean (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) S_drop →
      S_drop n = false →
      WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ (withTerms L t) →
      opOfSpelling ev n op →
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ n →
      (∀ d, (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop).decl n = some d → d.Safe) →
      DenotesHead L n 0 hOp →
      (∀ nat zero succ, kn.nat = some nat → kn.nat_zero = some zero → kn.nat_succ = some succ →
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ nat ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ zero ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ succ ∧
        DenotesHead L nat 0 P.nat ∧ DenotesHead L zero 0 P.zero ∧
        DenotesHead L succ 0 P.succ ∧ ∀ k, litN L.E L.B k = some (P.lit k)) →
      (∀ b ff tt, native.boolean ev kn = Result.ok (some (b, ff, tt)) →
        ∃ B, Bl = some B ∧
          CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ b ∧
          CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ ff ∧
          CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ tt ∧
          DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt) →
      (∀ (m : U32) (opM : native.Op),
        (m, true) ∈ vs.contents.entries →
        opOfSpelling ev m opM →
        S_drop m = false →
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ m →
        ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM) →
      VerifiedClosed P Bl (opToNatBinOp op) hOp ∧
      (∀ (m : U32) (opM : native.Op),
        (m, true) ∈ vs'.contents.entries →
        opOfSpelling ev m opM →
        S_drop m = false →
        CFootprint (Layered.Check.maskWorld (natFreeWorld t' ev knW) S_drop) g K₀ m →
        ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM) ∧
      VerifyPhysOK t' ev ctx kn ∧
      termCell t'.scope = termCell t.scope ∧
      arenaCell t'.u.levels = arenaCell t.u.levels := by
  intro r
  induction r using Nat.strong_induction_on
  case' ind r ih =>
    intro t t' vs vs' n op hOp owner used hrank hcall hphys hLsrc hsub hclean hkept hLagrees
      hsp hfoot hrootSafe hhead hPeano hBools hvs
    obtain ⟨rows, envOK⟩ := hphys.envOK
    obtain ⟨spelling, text, readOp, closure, deps, afterName, afterRow, beforeLoop,
      spellRun, deref, recognized, legalRow, closureRun, opDeps, legalLoop, loop⟩ :=
      Layered.Check.nativeVerify_dependencies_startP hcall.legal hcall.returns
    have hspellSrc : native.spelling ev n = .ok spelling :=
      native_spelling_srcP hphys.nameKeysFlat hcall.legal spellRun
    have htextEq : text = toStr spelling :=
      op_of_strOfString_eq_toStr deref recognized
    have hreadOp : opOfSpelling ev n readOp := ⟨spelling, hspellSrc, htextEq ▸ recognized⟩
    have hopEq : readOp = op := opOfSpelling_unique hreadOp hsp
    subst readOp
    have hclosSrc : native.Closure.of t ev n = .ok (some closure) :=
      native_Closure_of_srcP hphys.storeOK.terms.store.packed.base hphys.storeOK.terms.store.extra.base
        envOK.declsFlat hphys.nameKeysFlat legalRow closureRun
    have hvalLt : ∀ m d val hints, (natFreeWorld t ev knW).decl m = some d →
        d.kind = .Definition val hints → val.val < termLen t.scope := by
      intro m d val hints hd hk
      have hd0 : (natFreeWorld t ev kn).decl m = some d := hd
      exact (declsTermsIn_of_envOK hphys.storeOK envOK m d hd0).2.1 val hints hk
    have hclosInfo := closure_of_in_footprint hphys.storeOK hphys.declsMap hvalLt
      hsub hkept hfoot hrootSafe hLagrees hclosSrc
    obtain ⟨j, tEnd, vsEnd, curEnd, hNotLt, hDepRuns, hLoopEnd⟩ :=
      Layered.Check.nativeVerifyLoop_dependenciesP 0#usize t vs beforeLoop loop
    have hDepStep : ∀ {rem : List native.Op} {t₁ t₂ : term.Terms}
        {vs₁ vs₂ : Layered.Check.NativeVerdicts} {q₁ q₂ : Cursor pureSignature},
        Layered.Check.NativeDependencyRuns ev ctx closure rem t₁ vs₁ q₁ t₂ vs₂ q₂ →
        (∀ dep ∈ rem, dep ∈ deps.val) →
        VerifyPhysOK t₁ ev ctx kn →
        termCell t₁.scope = termCell t.scope →
        arenaCell t₁.u.levels = arenaCell t.u.levels →
        AllReplies (LegalReply pureClosures owner) q₁ →
        (∀ (m : U32) (opM : native.Op),
          (m, true) ∈ vs₁.contents.entries →
          opOfSpelling ev m opM →
          S_drop m = false →
          CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ m →
          ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM) →
        VerifyPhysOK t₂ ev ctx kn ∧
        termCell t₂.scope = termCell t.scope ∧
        arenaCell t₂.u.levels = arenaCell t.u.levels ∧
        (∀ (m : U32) (opM : native.Op),
          (m, true) ∈ vs₂.contents.entries →
          opOfSpelling ev m opM →
          S_drop m = false →
          CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ m →
          ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM) ∧
        (∀ dep ∈ rem, ∀ textD d, dep.spelling = .ok textD → closure.get textD = .ok (some d) →
          ∃ hD : Expr L.ζ 0 0, DenotesHead L d 0 hD ∧ VerifiedClosed P Bl (opToNatBinOp dep) hD) := by
      intro rem t₁ t₂ vs₁ vs₂ q₁ q₂ hruns
      induction hruns with
      | nil =>
        intro _ hp hn hl _ hvsI
        exact ⟨hp, hn, hl, hvsI, fun _ h => nomatch h⟩
      | @cons dep depsRest t₁ vs₁ q₁ tMid vsMid qMid t₂ vs₂ q₂ textD d hdepSp hdepGet hAuth hRest ihRest =>
        intro hremSub hp₁ hn₁ hl₁ hleg₁ hvs₁
        obtain ⟨_, cutAuth⟩ := body_prefix _ _ hAuth
        have hlegMid := allReplies_suffix (cutAuth ▸ hleg₁)
        obtain ⟨_, hkD, hfD, hsD, sD, hsDSp, hsDEq⟩ := hclosInfo textD d hdepGet
        have hrecD : native.Op.of textD = .ok (some dep) := op_of_spelling dep hdepSp
        have hspD : opOfSpelling ev d dep :=
          ⟨sD, hsDSp, (op_of_strOfString_eq_toStr hsDEq hrecD) ▸ hrecD⟩
        have hdepIn : opToNatBinOp dep ∈ (opToNatBinOp op).deps :=
          (op_deps_mem opDeps dep).mp (hremSub dep (List.mem_cons_self ..))
        have hrankLt : (opToNatBinOp dep).rank < r := by
          rw [← hrank]; exact NatBinOp.rank_lt_of_mem_deps hdepIn
        have hstep : VerifyPhysOK tMid ev ctx kn ∧
            termCell tMid.scope = termCell t.scope ∧
            arenaCell tMid.u.levels = arenaCell t.u.levels ∧
            (∀ (m : U32) (opM : native.Op),
              (m, true) ∈ vsMid.contents.entries →
              opOfSpelling ev m opM →
              S_drop m = false →
              CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ m →
              ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM) ∧
            (∃ hD : Expr L.ζ 0 0, DenotesHead L d 0 hD ∧ VerifiedClosed P Bl (opToNatBinOp dep) hD) := by
          rcases Layered.Check.nativeAuthorized_callsP hAuth with
            ⟨hHit, htMidEq, hvsMidEq, _⟩ | ⟨_, vsPre, _, hVer, hIns⟩
          · subst tMid vsMid
            have hmem : (d, true) ∈ vs₁.contents.entries := hashmap_get_mem_u32 hHit
            exact ⟨hp₁, hn₁, hl₁, hvs₁, hvs₁ d dep hmem hspD hkD hfD⟩
          · obtain ⟨usedD, _, hrunD⟩ := Layered.Check.NativeVerifierRun.of_run hleg₁ hVer
            obtain ⟨rows₁, envOK₁⟩ := hp₁.envOK
            obtain ⟨rawD, hrawD, hparamsD, hsafeD⟩ := hrunD.queryRow envOK₁
            have hW1Eq : natFreeWorld t₁ ev knW = natFreeWorld t ev knW :=
              natFreeWorld_of_cells hn₁ hl₁
            have hT1Eq : withTerms L t₁ = withTerms L t := by unfold withTerms; rw [hn₁]
            have hdeclD : (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop).decl d =
                some (declInfoOf rawD) := by
              rw [hsub.decl_clean d hkD]
              exact natFreeWorld_decl_of_lookup envOK hrawD
            obtain ⟨hD, hhD⟩ := denotesHead_of_safe_row hLagrees hfD hdeclD hsafeD
              (by simp [declInfoOf, hparamsD])
            have hvs₁' : ∀ (m : U32) (opM : native.Op),
                (m, true) ∈ vs₁.contents.entries → opOfSpelling ev m opM → S_drop m = false →
                CFootprint (Layered.Check.maskWorld (natFreeWorld t₁ ev knW) S_drop) g K₀ m →
                ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM := by
              rw [hW1Eq]; exact hvs₁
            obtain ⟨hvD, hvsPre, hpMid, hnMid1, hlMid1⟩ :=
              ih (opToNatBinOp dep).rank hrankLt rfl hrunD hp₁ (hLsrc.trans hl₁.symm)
                (hW1Eq.symm ▸ hsub) (hW1Eq.symm ▸ hclean) hkD
                (hW1Eq.symm ▸ hT1Eq.symm ▸ hLagrees) hspD (hW1Eq.symm ▸ hfD)
                (hW1Eq.symm ▸ hsD) hhD (hW1Eq.symm ▸ hPeano) (hW1Eq.symm ▸ hBools) hvs₁'
            have hnMid : termCell tMid.scope = termCell t.scope := hnMid1.trans hn₁
            have hlMid : arenaCell tMid.u.levels = arenaCell t.u.levels := hlMid1.trans hl₁
            have hWmidEq : natFreeWorld tMid ev knW = natFreeWorld t ev knW :=
              natFreeWorld_of_cells hnMid hlMid
            refine ⟨hpMid, hnMid, hlMid, fun m opM hmem hspM hkM hfM => ?_, ⟨hD, hhD, hvD⟩⟩
            rcases hashmap_insert_mem_u32 hIns m true hmem with ⟨rfl, _⟩ | hOld
            · have heqOp : opM = dep := opOfSpelling_unique hspM hspD
              subst heqOp
              exact ⟨hD, hhD, hvD⟩
            · exact hvsPre m opM hOld hspM hkM (hWmidEq.symm ▸ hfM)
        obtain ⟨hpMid, hnMid, hlMid, hvsMid, hdepVer⟩ := hstep
        obtain ⟨hp₂, hn₂, hl₂, hvs₂, hrestVer⟩ :=
          ihRest (fun dep' h => hremSub dep' (List.mem_cons_of_mem _ h)) hpMid hnMid hlMid hlegMid hvsMid
        refine ⟨hp₂, hn₂, hl₂, hvs₂, fun dep' hmem text' d' hsp' hget' => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | htail
        · have htextEq' : text' = textD := Result.ok_injective (hsp'.symm.trans hdepSp)
          subst htextEq'
          have hdEq' : d' = d := Option.some.inj (Result.ok_injective (hget'.symm.trans hdepGet))
          subst hdEq'
          exact hdepVer
        · exact hrestVer dep' htail text' d' hsp' hget'
    obtain ⟨hpEnd, hnEnd, hlEnd, hvsEnd, hDepsVer⟩ :=
      hDepStep hDepRuns (fun _ h => by simpa using h) hphys rfl rfl legalLoop hvs
    revert hpEnd hnEnd hlEnd hvsEnd hDepsVer hclosInfo hNotLt hLoopEnd legalLoop hDepRuns opDeps envOK hkn hknExt hLps hLsafe hhead

resume_proof native_verify_rank := by
  have legalEnd := hDepRuns.legal legalLoop
  obtain ⟨hvsEndEq, hTail⟩ := Layered.Check.nativeVerifyLoop_tailP hNotLt hLoopEnd
  have hTailAny : Layered.Check.VerifyTailAny tEnd ev ctx n op closure (some ()) t' curEnd List.nil := hTail
  obtain ⟨kn', nat, zero, succ, _, _, _, en, one, built, boolean, checked, _,
    afterKnown, beforeEngine, afterEngine, afterOne, afterBool, afterOp,
    hknRun, hnat, hzero, hsucc, _, _, hdefRun, henRun, hsuccRun, hboolRun, hopRun,
    _, _⟩ := hTail
  obtain ⟨rowsEnd, envOKEnd⟩ := hpEnd.envOK
  have hknEq : kn' = kn :=
    Result.ok_injective
      ((Leap.Host.Transfer.nbe.Known.new_src envOKEnd.nameMapFlat legalEnd hknRun).symm.trans hkn)
  subst kn'
  obtain ⟨_, cut0⟩ := body_prefix _ _ hknRun; have legal1 := allReplies_suffix (cut0 ▸ legalEnd)
  obtain ⟨_, cut1⟩ := body_prefix _ _ hdefRun; have legal2 := allReplies_suffix (cut1 ▸ legal1)
  obtain ⟨_, cut2⟩ := body_prefix _ _ henRun; have legal3 := allReplies_suffix (cut2 ▸ legal2)
  obtain ⟨_, cut3⟩ := body_prefix _ _ hsuccRun; have legal4 := allReplies_suffix (cut3 ▸ legal3)
  obtain ⟨_, cut4⟩ := body_prefix _ _ hboolRun; have legal5 := allReplies_suffix (cut4 ▸ legal4)
  have hWendEq : natFreeWorld tEnd ev knW = natFreeWorld t ev knW :=
    natFreeWorld_of_cells hnEnd hlEnd
  have hTendEq : withTerms L tEnd = withTerms L t := by unfold withTerms; rw [hnEnd]
  have hsubEnd : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld tEnd ev knW) S_drop)
      (natFreeWorld tEnd ev knW) S_drop := hWendEq.symm ▸ hsub
  have hcleanEnd : Layered.Check.KnownClean
      (Layered.Check.maskWorld (natFreeWorld tEnd ev knW) S_drop) S_drop := hWendEq.symm ▸ hclean
  have hAgEnd : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld tEnd ev knW) S_drop) g K₀
      (withTerms L tEnd) := hWendEq.symm ▸ hTendEq.symm ▸ hLagrees
  obtain ⟨G, Δ, hstV, hWV⟩ :=
    verifier_init_state_world (S_drop := S_drop) (L := L) (P := P) (Bl := Bl)
      hpEnd hkn hknExt hnat hzero hsucc legal2 henRun legal3 hsuccRun legal4 hboolRun
      hLps hLsafe (hLsrc.trans hlEnd.symm) hsubEnd hcleanEnd hAgEnd
      (hWendEq.symm ▸ hPeano nat zero succ hnat hzero hsucc)
      (fun b ff tt hbt => by
        obtain ⟨B, hB, hfB, hfF, hfT, hdB, hdF, hdT⟩ := hBools b ff tt hbt
        obtain ⟨hkB, hkF, hkT⟩ := boolean_kept_of_clean hpEnd.declsMap hknExt hsub hclean hbt
        exact ⟨B, hB, hWendEq.symm ▸ hfB, hWendEq.symm ▸ hfF, hWendEq.symm ▸ hfT,
          hkB, hkF, hkT, hdB, hdF, hdT⟩)
  -- Extract engine equalities for `v`
  obtain ⟨_, _, st0, -, -, -, -, -, het, heenv, -, -⟩ :=
    Layered.Check.verifier_state_newP hpEnd.storeOK hpEnd.levelsWF hpEnd.instOK
      envOKEnd hkn hpEnd.knownRes legal2 henRun
  obtain ⟨_, _, hscope1, -, -, -, -⟩ := Layered.Check.verifier_oneP st0 legal3 hsuccRun
  have hscopeEq : built.scope = tEnd.scope := hscope1.trans (congrArg term.Terms.scope het)
  revert hscopeEq hstV hWV heenv legal5 hopRun hTailAny hvsEndEq

resume_proof native_verify_rank := by
  let v : native.Verifier := ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩
  have hNodeV : (maskedNatFree v S_drop).node =
      (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop).node := by
    funext e
    simp only [maskedNatFree, Layered.Check.maskWorld, natFreeWorld, v, hscopeEq, hnEnd]
  have hDeclV : (maskedNatFree v S_drop).decl =
      (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop).decl := by
    funext m
    dsimp only [maskedNatFree, Layered.Check.maskWorld, natFreeWorld, v]
    rw [heenv]
  have hFootV : ∀ {m}, CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ m →
      CFootprint (maskedNatFree v S_drop) g K₀ m := by
    intro m hf
    induction hf with
    | ofKey hk => exact .ofKey hk
    | ofSpelling hs => exact .ofSpelling hs
    | step _ he ih =>
      exact .step ih (by
        cases he with
        | ty h1 h2 => exact .ty (hDeclV.symm ▸ h1) (hNodeV.symm ▸ h2)
        | defVal h1 h2 h3 h4 => exact .defVal (hDeclV.symm ▸ h1) h2 h3 (hNodeV.symm ▸ h4)
        | recRuleCtor h1 h2 h3 => exact .recRuleCtor (hDeclV.symm ▸ h1) h2 h3
        | recRuleRhs h1 h2 h3 h4 => exact .recRuleRhs (hDeclV.symm ▸ h1) h2 h3 (hNodeV.symm ▸ h4)
        | ctorInduct h1 h2 => exact .ctorInduct (hDeclV.symm ▸ h1) h2
        | recInduct h1 h2 => exact .recInduct (hDeclV.symm ▸ h1) h2
        | indCtor h1 h2 h3 => exact .indCtor (hDeclV.symm ▸ h1) h2 h3
        | indAll h1 h2 h3 => exact .indAll (hDeclV.symm ▸ h1) h2 h3)
  obtain ⟨rawRoot, hrawRoot, hparamsRoot, -⟩ := hcall.queryRow envOK
  have hparamsOp : ∀ d, (maskedNatFree v S_drop).decl n = some d → d.params = [] := by
    intro d hd
    rw [hDeclV, hsub.decl_clean n hkept, natFreeWorld_decl_of_lookup envOK hrawRoot] at hd
    cases hd
    simp [declInfoOf, hparamsRoot]
  have hclosV : ClosureInFootprint v S_drop g K₀ closure := fun text' d' hget' =>
    let ⟨_, hk', hf', _, _⟩ := hclosInfo text' d' hget'
    ⟨hFootV hf', hk'⟩
  have hSafeClosV : ∀ text' d' row, native.Closure.get closure text' = .ok (some d') →
      (maskedNatFree v S_drop).decl d' = some row → row.Safe := fun text' d' row hget' hrow =>
    (hclosInfo text' d' hget').2.2.2.1 row (hDeclV ▸ hrow)
  have hDepsV : DepsVerified (withTermsLevels L built) P Bl closure op := by
    intro dep' text' d' hmem' hsp' hget'
    have hdepInVal : dep' ∈ deps.val := (op_deps_mem opDeps dep').mpr hmem'
    exact hDepsVer dep' (by simpa using hdepInVal) text' d' hsp' hget'
  have hopRunV : (Twin.Body.Kernel.native.Verifier.op v op n v.en.env closure).eval
      (Twin.Body.Kernel.native.Verifier.op v op n v.en.env closure).entry afterBool =
      .ok ((some (), checked), afterOp) := by
    have hbodyEq : Twin.Body.Kernel.native.Verifier.op v op n v.en.env closure =
        Twin.Body.Kernel.native.Verifier.op v op n ev closure :=
      congrArg (fun e => Twin.Body.Kernel.native.Verifier.op v op n e closure) heenv
    rw [hbodyEq]
    exact hopRun
  obtain ⟨_, _, _, hvOp⟩ :=
    verifier_op_soundP hstV hWV (hFootV hfoot) hkept (fun d hd => hrootSafe d (hDeclV ▸ hd))
      hparamsOp hhead hclosV hSafeClosV hDepsV (by dsimp only [v]; decide) legal5 hopRunV
  revert hvOp hTailAny hvsEndEq envOKEnd legalEnd

finish_proof native_verify_rank := by
  -- Transport physical invariants and cell equalities across the rewind tail
  obtain ⟨hs', hl', hi', heq', hvals', _, _⟩ :=
    Layered.Check.verifier_op_step_frameP hpEnd.storeOK hpEnd.levelsWF hpEnd.instOK
      envOKEnd hkn hpEnd.knownRes legalEnd hTailAny
  have hnTail : termCell t'.scope = termCell tEnd.scope :=
    heq'.cells_eq hs'.terms.store hpEnd.storeOK.terms.store
  have hlTail : arenaCell t'.u.levels = arenaCell tEnd.u.levels := by
    funext i
    rw [arenaCell_eq_vals hl'.mem, arenaCell_eq_vals hpEnd.levelsWF.mem, hvals']
  have hlenTail : arenaLen t'.u.levels = arenaLen tEnd.u.levels := by
    rw [← arenaVals_length hl'.mem, ← arenaVals_length hpEnd.levelsWF.mem, hvals']
  have henv' : Layered.Check.EnvOK t' ev ctx rowsEnd :=
    Layered.Check.EnvOK.agree envOKEnd hnTail hlenTail
      (Layered.Check.EnvAgrees.refl _) (.inr rfl) envOKEnd.namesWF
  have hphys' : VerifyPhysOK t' ev ctx kn :=
    { storeOK := hs'
      levelsWF := hl'
      instOK := hi'
      envOK := ⟨rowsEnd, henv'⟩
      nameKeysFlat := hpEnd.nameKeysFlat
      knownRes := hpEnd.knownRes
      declsMap := hpEnd.declsMap }
  have hnFinal : termCell t'.scope = termCell t.scope := hnTail.trans hnEnd
  have hlFinal : arenaCell t'.u.levels = arenaCell t.u.levels := hlTail.trans hlEnd
  have hWfinal : natFreeWorld t' ev knW = natFreeWorld t ev knW :=
    natFreeWorld_of_cells hnFinal hlFinal
  refine ⟨hvOp, fun m opM hmem hspM hkM hfM => ?_, hphys', hnFinal, hlFinal⟩
  rw [hvsEndEq] at hmem
  exact hvsEnd m opM hmem hspM hkM (hWfinal ▸ hfM)

/-- Single-run induction on `NatBinOp.rank`:
any positive `NativeVerifierRun` on a kept safe root in the masked world produces
`Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp`, updates the cache invariant `hvs`,
preserves `VerifyPhysOK`, and leaves term and level cells identical after rewind. -/
theorem native_verify_verifiedClosed {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn knW : nbe.Known} {g : GenContextC} {K₀ : U32 → Prop}
    {S_drop : U32 → Bool}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {vs vs' : Layered.Check.NativeVerdicts} {n : U32} {op : native.Op}
    {hOp : Expr L.ζ 0 0} {owner : Option InputId} {used : Cursor pureSignature}
    (hcall : Layered.Check.NativeVerifierRun t ev ctx vs n t' vs' owner used)
    (hphys : VerifyPhysOK t ev ctx kn)
    (hkn : nbe.Known.new ev ctx = Result.ok kn)
    (hknExt : KnownExtends kn knW)
    (hLps : L.ps = List.nil) (hLsafe : L.unsafe_ = false)
    (hLsrc : L.srcLevels = arenaCell t.u.levels)
    (hsub : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) (natFreeWorld t ev knW) S_drop)
    (hclean : Layered.Check.KnownClean (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) S_drop)
    (hkept : S_drop n = false)
    (hLagrees : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ (withTerms L t))
    (hsp : opOfSpelling ev n op)
    (hfoot : CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ n)
    (hrootSafe : ∀ d, (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop).decl n = some d → d.Safe)
    (hhead : DenotesHead L n 0 hOp)
    (hPeano : ∀ nat zero succ, kn.nat = some nat → kn.nat_zero = some zero →
      kn.nat_succ = some succ →
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ nat ∧
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ zero ∧
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ succ ∧
      DenotesHead L nat 0 P.nat ∧ DenotesHead L zero 0 P.zero ∧
      DenotesHead L succ 0 P.succ ∧ ∀ k, litN L.E L.B k = some (P.lit k))
    (hBools : ∀ b ff tt, native.boolean ev kn = Result.ok (some (b, ff, tt)) →
      ∃ B, Bl = some B ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ b ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ ff ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ tt ∧
        DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt)
    (hvs : ∀ (m : U32) (opM : native.Op),
      (m, true) ∈ vs.contents.entries →
      opOfSpelling ev m opM →
      S_drop m = false →
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev knW) S_drop) g K₀ m →
      ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM) :
    VerifiedClosed P Bl (opToNatBinOp op) hOp ∧
    (∀ (m : U32) (opM : native.Op),
      (m, true) ∈ vs'.contents.entries →
      opOfSpelling ev m opM →
      S_drop m = false →
      CFootprint (Layered.Check.maskWorld (natFreeWorld t' ev knW) S_drop) g K₀ m →
      ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM) ∧
    VerifyPhysOK t' ev ctx kn ∧
    termCell t'.scope = termCell t.scope ∧
    arenaCell t'.u.levels = arenaCell t.u.levels := by
  exact native_verify_rank hkn hknExt hLps hLsafe (opToNatBinOp op).rank rfl hcall hphys hLsrc hsub hclean hkept hLagrees hsp hfoot hrootSafe hhead hPeano hBools hvs


/-! ### 6. Receipt transport (`ReceiptSim`) and `nativeMatch_verifiedClosed` -/

/-- The consumer's binding table restricted to what the origin holds safely. Keeps `coord` and `indDecor` unchanged, so `denoteCoord`
is definitionally preserved. -/
noncomputable def restrictTable {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (safeAt : U32 → Prop) (kept : Lean.Name → Prop) : BindingTable E pre := by
  classical exact
  { B with
    resolve := fun n => if safeAt n then B.resolve n else none
    support := fun sp => if kept sp then B.support sp else none }

private def knownNameList : List Lean.Name :=
  [`Nat, `Nat.zero, `Nat.succ, `String, `String.ofList, `Char, `Char.ofNat,
   `List, `List.nil, `List.cons, `Bool.true, `Bool.false, `eagerReduce, `And]

private theorem arenaExtends_of_indexExtends {α : Type} [Leap.EndStatement.ArenaRecord α]
    {a b : verified_arena.Arena α} (h : Layered.Check.IndexExtends a b) : ArenaExtends a b := by
  intro i v hv
  have hi : i ≤ Usize.max := by
    unfold arenaCell at hv
    split at hv
    · assumption
    · cases hv
  let idx : Usize := Usize.ofNatCore i (by
    have hlt : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
      simp only [Usize.max, UScalarTy.numBits, Usize.numBits]
      have : 0 < 2 ^ System.Platform.numBits := by positivity
      omega
    omega)
  exact Leap.EndStatement.arenaCell_of_index (h idx v (Layered.Terms.arena_index_of_cell (i := idx) hv))

theorem declsMapAgree_of_envRows {ev : env.Environment} {rows : U32 → Option env.Decl}
    (table : Layered.Check.EnvRows ev rows) : DeclsMapAgree ev := by
  intro n d
  rw [Layered.Check.env_get_rows table]
  simp only [env.Environment.impl.decls, bind_ok]
  change lookupDeclInMap ev.decls n = Result.ok (some d) ↔ _
  rw [table.map n, Result.ok.injEq]

private def levelChildren : level_ast.Univ → List U32
  | .Succ a => [a]
  | .Max a b => [a, b]
  | .IMax a b => [a, b]
  | _ => []

private def nodeLevels : expr_ast.Node → List U32
  | .«Sort» l => [l]
  | .Const _ ls => UniverseArgs.toList ls
  | _ => []

private inductive LevelBelow (levels : Nat → Option level_ast.Univ) (root : U32) : U32 → Prop where
  | root : LevelBelow levels root root
  | child {u c : U32} {uv : level_ast.Univ} :
      LevelBelow levels root u → levels u.val = some uv → c ∈ levelChildren uv →
      LevelBelow levels root c

/-- Term roots of an origin declaration that `RowKept` guarantees survive unchanged. -/
private def RetainedRoot (d : env.Decl) (root : U32) : Prop :=
  root = d.ty ∨
  (∃ val hints, d.kind = .Definition val hints ∧ Layered.Check.declSafe d ∧ root = val) ∨
  (∃ np ni nm nmin rules k ind r, d.kind = .Recursor np ni nm nmin rules k ind ∧
    d.«partial» = false ∧ r ∈ rules.val ∧ root = r.rhs)

/-- Inductive result-level root of an origin declaration that `RowKept` preserves. -/
private def RetainedLevelRoot (d : env.Decl) (l : U32) : Prop :=
  ∃ np ni ctors rec refl nst all idx,
    d.kind = .Inductive np ni ctors rec refl nst all l idx ∧ d.«partial» = false

private theorem retainedRoot_mem_declRoots {d : env.Decl} {root : U32}
    (h : RetainedRoot d root) : root ∈ Layered.Check.declRoots d := by
  rcases h with rfl | ⟨val, hints, hk, _, rfl⟩ | ⟨np, ni, nm, nmin, rules, k, ind, r, hk, _, hr, rfl⟩
  · simp [Layered.Check.declRoots]
  · simp [Layered.Check.declRoots, hk]
  · simp [Layered.Check.declRoots, hk]
    exact .inr ⟨r, hr, rfl⟩

private theorem retainedRoot_of_rowKept {d d' : env.Decl} {root : U32}
    (hkept : Layered.Check.RowKept d d') (h : RetainedRoot d root) : RetainedRoot d' root := by
  rcases h with hroot | ⟨val, hints, hk, hs, hroot⟩ | ⟨np, ni, nm, nmin, rules, k, ind, r, hk, hp, hr, hroot⟩
  · subst root
    by_cases hs : Layered.Check.declSafe d
    · rw [hkept.1 hs]; exact .inl rfl
    · rw [← (hkept.2 hs).2.1]; exact .inl rfl
  · subst root
    rw [hkept.1 hs]; exact .inr (.inl ⟨val, hints, hk, hs, rfl⟩)
  · subst root
    by_cases hs : Layered.Check.declSafe d
    · rw [hkept.1 hs]; exact .inr (.inr ⟨np, ni, nm, nmin, rules, k, ind, r, hk, hp, hr, rfl⟩)
    · have hnp : ¬ Layered.Check.plainKind d.kind := by simp [Layered.Check.plainKind, hk]
      obtain ⟨hk', hp'⟩ := (hkept.2 hs).2.2 hnp hp
      exact .inr (.inr ⟨np, ni, nm, nmin, rules, k, ind, r, hk'.trans hk, hp', hr, rfl⟩)

private theorem retainedLevelRoot_of_rowKept {d d' : env.Decl} {l : U32}
    (hkept : Layered.Check.RowKept d d') (h : RetainedLevelRoot d l) : RetainedLevelRoot d' l := by
  obtain ⟨np, ni, ctors, rec, refl, nst, all, idx, hk, hp⟩ := h
  by_cases hs : Layered.Check.declSafe d
  · rw [hkept.1 hs]; exact ⟨np, ni, ctors, rec, refl, nst, all, idx, hk, hp⟩
  · have hnp : ¬ Layered.Check.plainKind d.kind := by simp [Layered.Check.plainKind, hk]
    obtain ⟨hk', hp'⟩ := (hkept.2 hs).2.2 hnp hp
    exact ⟨np, ni, ctors, rec, refl, nst, all, idx, hk'.trans hk, hp'⟩

private theorem rowKept_trans {d₁ d₂ d₃ : env.Decl}
    (h12 : Layered.Check.RowKept d₁ d₂) (h23 : Layered.Check.RowKept d₂ d₃) :
    Layered.Check.RowKept d₁ d₃ := by
  refine ⟨fun hs => by rw [h23.1 (h12.1 hs ▸ hs), h12.1 hs], fun hns => ?_⟩
  obtain ⟨hns2, hty12, hnp12⟩ := h12.2 hns
  obtain ⟨hns3, hty23, hnp23⟩ := h23.2 hns2
  refine ⟨hns3, hty23.trans hty12, fun hnp hp => ?_⟩
  obtain ⟨hk2, hp2⟩ := hnp12 hnp hp
  obtain ⟨hk3, hp3⟩ := hnp23 (hk2.symm ▸ hnp) hp2
  exact ⟨hk3.trans hk2, hp3⟩

private theorem rowsKept_trans {e₁ e₂ e₃ : env.Environment}
    (h12 : Layered.Check.RowsKept e₁ e₂) (h23 : Layered.Check.RowsKept e₂ e₃) :
    Layered.Check.RowsKept e₁ e₃ := by
  intro m d hd
  obtain ⟨d₂, hd₂, hk12⟩ := h12 m d hd
  obtain ⟨d₃, hd₃, hk23⟩ := h23 m d₂ hd₂
  exact ⟨d₃, hd₃, rowKept_trans hk12 hk23⟩

/-- Physical transport from a verifier receipt's origin `(t₀, ev₀, ctx₀)` to a downstream
consumer state `(t_c, ev_c, ctx_c)` across any sequence of `.grow` and `.shrink` steps. -/
private structure ReceiptSim (t₀ : term.Terms) (ev₀ : env.Environment) (ctx₀ : synthetic.Context)
    (t_c : term.Terms) (ev_c : env.Environment) (ctx_c : synthetic.Context) : Prop where
  nameKeys : Layered.Check.IndexExtends ev₀.name_keys ev_c.name_keys
  names : Layered.Check.IndexExtends ev₀.names ev_c.names
  heads : Layered.Check.HeadsKept ev₀ ctx₀ ev_c ctx_c
  rows : Layered.Check.RowsKept ev₀ ev_c
  nodes : ∀ m d, lookupDeclInMap ev₀.decls m = .ok (some d) →
    ∀ root, RetainedRoot d root →
    ∀ e nd, Layered.Check.NodeBelow (termCell t₀.scope) root e →
      termCell t₀.scope e.val = some nd →
      termCell t_c.scope e.val = some nd
  levels : ∀ m d, lookupDeclInMap ev₀.decls m = .ok (some d) →
    (∀ root, RetainedRoot d root →
      ∀ e nd l₀ l uv, Layered.Check.NodeBelow (termCell t₀.scope) root e →
        termCell t₀.scope e.val = some nd → l₀ ∈ nodeLevels nd →
        LevelBelow (arenaCell t₀.u.levels) l₀ l →
        arenaCell t₀.u.levels l.val = some uv →
        arenaCell t_c.u.levels l.val = some uv) ∧
    (∀ l₀ l uv, RetainedLevelRoot d l₀ →
      LevelBelow (arenaCell t₀.u.levels) l₀ l →
      arenaCell t₀.u.levels l.val = some uv →
      arenaCell t_c.u.levels l.val = some uv)

private theorem receiptSim_refl (t : term.Terms) (ev : env.Environment) (ctx : synthetic.Context) :
    ReceiptSim t ev ctx t ev ctx where
  nameKeys := .refl _
  names := .refl _
  heads := fun _ _ _ h => h
  rows := fun _ d hd => ⟨d, hd, .refl d⟩
  nodes := fun _ _ _ _ _ _ _ _ h => h
  levels := fun _ _ _ => ⟨fun _ _ _ _ _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩

private theorem nodeBelow_mono {n₁ n₂ : Nat → Option expr_ast.Node}
    (hExt : ∀ i x, n₁ i = some x → n₂ i = some x) {root e : U32}
    (hb : Layered.Check.NodeBelow n₁ root e) : Layered.Check.NodeBelow n₂ root e := by
  induction hb with
  | root => exact .root
  | child _ hnd hc ih => exact .child ih (hExt _ _ hnd) hc

private theorem levelBelow_mono {s₁ s₂ : Nat → Option level_ast.Univ}
    (hExt : ∀ i x, s₁ i = some x → s₂ i = some x) {l₀ l : U32}
    (hb : LevelBelow s₁ l₀ l) : LevelBelow s₂ l₀ l := by
  induction hb with
  | root => exact .root
  | child _ hnd hc ih => exact .child ih (hExt _ _ hnd) hc

private theorem receiptSim_pre_grow {ts tt t_c : term.Terms} {evs evt ev_c : env.Environment}
    {ctxs ctxt ctx_c : synthetic.Context}
    (hsim : ReceiptSim tt evt ctxt t_c ev_c ctx_c)
    (hn : TermArenasExtend ts.scope tt.scope)
    (hl : ArenaExtends ts.u.levels tt.u.levels)
    (hk : Layered.Check.IndexExtends evs.name_keys evt.name_keys)
    (hm : Layered.Check.IndexExtends evs.names evt.names)
    (hHeads : Layered.Check.HeadsKept evs ctxs evt ctxt)
    (hRows : Layered.Check.RowsKept evs evt) :
    ReceiptSim ts evs ctxs t_c ev_c ctx_c where
  nameKeys := fun i x hx => hsim.nameKeys i x (hk i x hx)
  names := fun i x hx => hsim.names i x (hm i x hx)
  heads := fun text hmem m h => hsim.heads text hmem m (hHeads text hmem m h)
  rows := rowsKept_trans hRows hsim.rows
  nodes := fun m d hd root hr e nd hb hnd => by
    obtain ⟨d', hd', hkD⟩ := hRows m d hd
    exact hsim.nodes m d' hd' root (retainedRoot_of_rowKept hkD hr) e nd
      (nodeBelow_mono hn.cells hb) (hn.cells _ _ hnd)
  levels := fun m d hd => by
    obtain ⟨d', hd', hkD⟩ := hRows m d hd
    exact
      ⟨fun root hr e nd l₀ l uv hb hnd hl₀ hlb huv =>
        (hsim.levels m d' hd').1 root (retainedRoot_of_rowKept hkD hr) e nd l₀ l uv
          (nodeBelow_mono hn.cells hb) (hn.cells _ _ hnd) hl₀ (levelBelow_mono hl hlb) (hl _ _ huv),
       fun l₀ l uv hr hlb huv =>
        (hsim.levels m d' hd').2 l₀ l uv (retainedLevelRoot_of_rowKept hkD hr)
          (levelBelow_mono hl hlb) (hl _ _ huv)⟩

private theorem level_lt_of_nodeCell {t : term.Terms}
    (hs : Layered.Terms.StoreOK t.u.levels t.scope)
    {e : U32} {nd : expr_ast.Node} (hnd : termCell t.scope e.val = some nd)
    {l₀ : U32} (hl₀ : l₀ ∈ nodeLevels nd) :
    l₀.val < arenaLen t.u.levels := by
  have hmem := hs.terms.levelsIn e.val nd hnd
  cases nd with
  | «Sort» l =>
    simp only [nodeLevels, List.mem_singleton] at hl₀
    subst hl₀; exact hmem
  | Const _ us =>
    exact hmem l₀ hl₀
  | Bound _ | Free _ | App _ _ | Lam _ _ | Pi _ _ | Let _ _ _ | Proj _ _ _ | Nat _ | Str _ =>
    simp [nodeLevels] at hl₀

private theorem level_child_lt {levels : verified_arena.Arena level_ast.Univ}
    (hl : LevelArenaWF levels) {u c : U32} {uv : level_ast.Univ}
    (hlt : u.val < arenaLen levels) (hcell : arenaCell levels u.val = some uv)
    (hc : c ∈ levelChildren uv) : c.val < arenaLen levels := by
  have hdec := hl.earlier u.val uv hcell
  cases uv with
  | Zero | Param _ => simp [levelChildren] at hc
  | Succ a =>
    simp only [levelChildren, List.mem_singleton] at hc
    subst hc; exact Nat.lt_trans hdec hlt
  | Max a b =>
    simp only [levelChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Nat.lt_trans hdec.1 hlt
    · exact Nat.lt_trans hdec.2 hlt
  | IMax a b =>
    simp only [levelChildren, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact Nat.lt_trans hdec.1 hlt
    · exact Nat.lt_trans hdec.2 hlt

private theorem receiptSim_pre_shrink {ts tt t_c : term.Terms} {ev ev_c : env.Environment}
    {ctx ctx_c : synthetic.Context} {rows : U32 → Option env.Decl}
    (hsim : ReceiptSim tt ev ctx t_c ev_c ctx_c)
    (hs : Layered.Terms.StoreOK tt.u.levels tt.scope)
    (hl : LevelArenaWF tt.u.levels)
    (henv : Layered.Check.EnvOK tt ev ctx rows)
    (hnExt : TermArenasExtend tt.scope ts.scope)
    (hlExt : ArenaExtends tt.u.levels ts.u.levels) :
    ReceiptSim ts ev ctx t_c ev_c ctx_c := by
  have hrootLt : ∀ m d root, lookupDeclInMap ev.decls m = .ok (some d) → RetainedRoot d root →
      root.val < termLen tt.scope := by
    intro m d root hd hr
    have hrow : rows m = some d := Result.ok_injective ((henv.table.map m).symm.trans hd)
    rcases hr with hroot | ⟨val, hints, hdk, _, hroot⟩ |
        ⟨np, ni, nm, nmin, rules, k, ind, r, hdk, _, hrm, hroot⟩
    · subst root
      obtain ⟨raw, hraw, -⟩ := henv.tyClosed m d hrow
      exact Layered.Check.rawTermDenotes_lt hs.terms.store hraw
    · subst root
      obtain ⟨raw, hraw, -⟩ := henv.valueClosed m d val hints hrow hdk
      exact Layered.Check.rawTermDenotes_lt hs.terms.store hraw
    · subst root
      obtain ⟨raw, hraw, -⟩ := henv.rhsClosed m d np ni nm nmin rules k ind r hrow hdk hrm
      exact Layered.Check.rawTermDenotes_lt hs.terms.store hraw
  have hnodeShrink : ∀ m d root, lookupDeclInMap ev.decls m = .ok (some d) → RetainedRoot d root →
      ∀ e, Layered.Check.NodeBelow (termCell ts.scope) root e →
        e.val < termLen tt.scope ∧
        Layered.Check.NodeBelow (termCell tt.scope) root e ∧
        ∀ nd, termCell ts.scope e.val = some nd → termCell tt.scope e.val = some nd := by
    intro m d root hd hr e hb
    induction hb with
    | root =>
      have hlt := hrootLt m d root hd hr
      refine ⟨hlt, .root, fun nd hnd => ?_⟩
      obtain ⟨raw, hraw⟩ := hs.terms.decodes root hlt
      have ⟨nd', hnd'⟩ : ∃ nd', termCell tt.scope root.val = some nd' := by
        cases hraw <;> exact ⟨_, ‹_›⟩
      have hts1 := hnExt.cells _ _ hnd'
      rw [hts1] at hnd; cases hnd; exact hnd'
    | @child u ndU c hbu hndU hc ih =>
      obtain ⟨huLt, huBelow, huEq⟩ := ih
      have httU := huEq ndU hndU
      obtain ⟨rawU, hrawU⟩ := hs.terms.decodes u huLt
      obtain ⟨ndU', hndU', hch⟩ := Layered.Check.rawDenotes_children hrawU
      rw [httU] at hndU'; cases hndU'
      obtain ⟨rawC, hrawC⟩ := hch c hc
      have hcLt : c.val < termLen tt.scope := Layered.Check.rawTermDenotes_lt hs.terms.store hrawC
      refine ⟨hcLt, .child huBelow httU hc, fun ndC hndC => ?_⟩
      have ⟨ndC', hndC'⟩ : ∃ ndC', termCell tt.scope c.val = some ndC' := by
        cases hrawC <;> exact ⟨_, ‹_›⟩
      have hts1 := hnExt.cells _ _ hndC'
      rw [hts1] at hndC; cases hndC; exact hndC'
  have hlevelShrink : ∀ l₀ (hl₀Lt : l₀.val < arenaLen tt.u.levels),
      ∀ l, LevelBelow (arenaCell ts.u.levels) l₀ l →
        l.val < arenaLen tt.u.levels ∧
        LevelBelow (arenaCell tt.u.levels) l₀ l ∧
        ∀ uv, arenaCell ts.u.levels l.val = some uv → arenaCell tt.u.levels l.val = some uv := by
    intro l₀ hl₀Lt l hlb
    induction hlb with
    | root =>
      refine ⟨hl₀Lt, .root, fun uv huv => ?_⟩
      obtain ⟨uv', huv'⟩ := hl.mem.cells l₀.val hl₀Lt
      have h1 := hlExt _ _ huv'
      rw [h1] at huv; cases huv; exact huv'
    | @child u c uvU hbu huvU hc ih =>
      obtain ⟨huLt, huBelow, huEq⟩ := ih
      have httU := huEq uvU huvU
      have hcLt := level_child_lt hl huLt httU hc
      refine ⟨hcLt, .child huBelow httU hc, fun uvC huvC => ?_⟩
      obtain ⟨uvC', huvC'⟩ := hl.mem.cells c.val hcLt
      have h1 := hlExt _ _ huvC'
      rw [h1] at huvC; cases huvC; exact huvC'
  refine
    { nameKeys := hsim.nameKeys
      names := hsim.names
      heads := hsim.heads
      rows := hsim.rows
      nodes := fun m d hd root hr e nd hb hnd => by
        obtain ⟨_, hbT, heEq⟩ := hnodeShrink m d root hd hr e hb
        exact hsim.nodes m d hd root hr e nd hbT (heEq nd hnd)
      levels := fun m d hd => ⟨?_, ?_⟩ }
  · intro root hr e nd l₀ l uv hb hnd hl₀ hlb huv
    obtain ⟨_, hbT, heEq⟩ := hnodeShrink m d root hd hr e hb
    have hndT := heEq nd hnd
    have hl₀Lt := level_lt_of_nodeCell hs hndT hl₀
    obtain ⟨_, hlbT, hlEq⟩ := hlevelShrink l₀ hl₀Lt l hlb
    exact (hsim.levels m d hd).1 root hr e nd l₀ l uv hbT hndT hl₀ hlbT (hlEq uv huv)
  · intro l₀ l uv hr hlb huv
    have hrow : rows m = some d := Result.ok_injective ((henv.table.map m).symm.trans hd)
    obtain ⟨np, ni, ctors, rec, refl, nst, all, idx, hdk, _⟩ := hr
    have hl₀Lt := henv.resLevel m d np ni ctors rec refl nst all l₀ idx hrow hdk
    obtain ⟨_, hlbT, hlEq⟩ := hlevelShrink l₀ hl₀Lt l hlb
    exact (hsim.levels m d hd).2 l₀ l uv ⟨np, ni, ctors, rec, refl, nst, all, idx, hdk, ‹_›⟩ hlbT (hlEq uv huv)

private theorem receiptSim_node_eq {t₀ t_c : term.Terms} {ev₀ ev_c : env.Environment}
    {ctx₀ ctx_c : synthetic.Context} {rows₀ : U32 → Option env.Decl}
    (hs₀ : Layered.Terms.StoreOK t₀.u.levels t₀.scope)
    (he₀ : Layered.Check.EnvOK t₀ ev₀ ctx₀ rows₀)
    (hsim : ReceiptSim t₀ ev₀ ctx₀ t_c ev_c ctx_c)
    {m : U32} {d : env.Decl} {root : U32}
    (hd : lookupDeclInMap ev₀.decls m = .ok (some d)) (hr : RetainedRoot d root) :
    ∀ e, Layered.Check.NodeBelow (termCell t₀.scope) root e →
      e.val < termLen t₀.scope ∧ termCell t_c.scope e.val = termCell t₀.scope e.val := by
  have hrootLt : root.val < termLen t₀.scope := by
    have hrow : rows₀ m = some d := Result.ok_injective ((he₀.table.map m).symm.trans hd)
    rcases hr with hroot | ⟨val, hints, hdk, _, hroot⟩ | ⟨np, ni, nm, nmin, rules, k, ind, r, hdk, _, hrm, hroot⟩
    · subst root
      obtain ⟨raw, hraw, -⟩ := he₀.tyClosed m d hrow
      exact Layered.Check.rawTermDenotes_lt hs₀.terms.store hraw
    · subst root
      obtain ⟨raw, hraw, -⟩ := he₀.valueClosed m d val hints hrow hdk
      exact Layered.Check.rawTermDenotes_lt hs₀.terms.store hraw
    · subst root
      obtain ⟨raw, hraw, -⟩ := he₀.rhsClosed m d np ni nm nmin rules k ind r hrow hdk hrm
      exact Layered.Check.rawTermDenotes_lt hs₀.terms.store hraw
  intro e hb
  induction hb with
  | root =>
    obtain ⟨raw, hraw⟩ := hs₀.terms.decodes root hrootLt
    have ⟨nd, hnd⟩ : ∃ nd, termCell t₀.scope root.val = some nd := by cases hraw <;> exact ⟨_, ‹_›⟩
    exact ⟨hrootLt, (hsim.nodes m d hd root hr root nd .root hnd).trans hnd.symm⟩
  | @child u ndU c hbu hndU hc ih =>
    obtain ⟨huLt, _⟩ := ih
    obtain ⟨rawU, hrawU⟩ := hs₀.terms.decodes u huLt
    obtain ⟨ndU', hndU', hch⟩ := Layered.Check.rawDenotes_children hrawU
    rw [hndU] at hndU'; cases hndU'
    obtain ⟨rawC, hrawC⟩ := hch c hc
    have hcLt := Layered.Check.rawTermDenotes_lt hs₀.terms.store hrawC
    have ⟨ndC, hndC⟩ : ∃ ndC, termCell t₀.scope c.val = some ndC := by cases hrawC <;> exact ⟨_, ‹_›⟩
    exact ⟨hcLt, (hsim.nodes m d hd root hr c ndC (.child hbu hndU hc) hndC).trans hndC.symm⟩

private theorem receiptSim_level_eq_of_lt {t₀ t_c : term.Terms}
    (hl₀ : LevelArenaWF t₀.u.levels) {l₀ : U32} (hlt : l₀.val < arenaLen t₀.u.levels)
    (hext : ∀ l uv, LevelBelow (arenaCell t₀.u.levels) l₀ l →
      arenaCell t₀.u.levels l.val = some uv → arenaCell t_c.u.levels l.val = some uv) :
    ∀ l, LevelBelow (arenaCell t₀.u.levels) l₀ l →
      l.val < arenaLen t₀.u.levels ∧ arenaCell t_c.u.levels l.val = arenaCell t₀.u.levels l.val := by
  intro l hlb
  induction hlb with
  | root =>
    obtain ⟨uv, huv⟩ := hl₀.mem.cells l₀.val hlt
    exact ⟨hlt, (hext l₀ uv .root huv).trans huv.symm⟩
  | @child u c uvU hbu huvU hc ih =>
    obtain ⟨huLt, _⟩ := ih
    have hcLt := level_child_lt hl₀ huLt huvU hc
    obtain ⟨uvC, huvC⟩ := hl₀.mem.cells c.val hcLt
    exact ⟨hcLt, (hext c uvC (.child hbu huvU hc) huvC).trans huvC.symm⟩

private theorem cTermNames_of_nodeEq {n₁ n₂ : Nat → Option expr_ast.Node} {root : U32}
    (hEq : ∀ e, Layered.Check.NodeBelow n₁ root e → n₂ e.val = n₁ e.val) :
    ∀ {e c : U32}, Layered.Check.NodeBelow n₁ root e →
      CTermNames (fun x => n₁ x.val) e c → CTermNames (fun x => n₂ x.val) e c := by
  intro e c hb hc
  induction hc with
  | const h => exact .const ((hEq _ hb).trans h)
  | projOwner h => exact .projOwner ((hEq _ hb).trans h)
  | projRecv h _ ih =>
    exact .projRecv ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | appL h _ ih =>
    exact .appL ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | appR h _ ih =>
    exact .appR ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | lamDom h _ ih =>
    exact .lamDom ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | lamBody h _ ih =>
    exact .lamBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | piDom h _ ih =>
    exact .piDom ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | piBody h _ ih =>
    exact .piBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letTy h _ ih =>
    exact .letTy ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letVal h _ ih =>
    exact .letVal ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letBody h _ ih =>
    exact .letBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))

private theorem cTermFrees_of_nodeEq {n₁ n₂ : Nat → Option expr_ast.Node} {root : U32}
    (hEq : ∀ e, Layered.Check.NodeBelow n₁ root e → n₂ e.val = n₁ e.val) :
    ∀ {e : U32} {i : Nat}, Layered.Check.NodeBelow n₁ root e →
      Layered.Check.CTermFrees (fun x => n₁ x.val) e i →
      Layered.Check.CTermFrees (fun x => n₂ x.val) e i := by
  intro e i hb hc
  induction hc with
  | free h => exact .free ((hEq _ hb).trans h)
  | appL h _ ih =>
    exact .appL ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | appR h _ ih =>
    exact .appR ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | lamDom h _ ih =>
    exact .lamDom ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | lamBody h _ ih =>
    exact .lamBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | piDom h _ ih =>
    exact .piDom ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | piBody h _ ih =>
    exact .piBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letTy h _ ih =>
    exact .letTy ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letVal h _ ih =>
    exact .letVal ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letBody h _ ih =>
    exact .letBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | projRecv h _ ih =>
    exact .projRecv ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))

private theorem cTermHasStr_of_nodeEq {n₁ n₂ : Nat → Option expr_ast.Node} {root : U32}
    (hEq : ∀ e, Layered.Check.NodeBelow n₁ root e → n₂ e.val = n₁ e.val) :
    ∀ {e : U32}, Layered.Check.NodeBelow n₁ root e →
      Layered.Check.CTermHasStr (fun x => n₁ x.val) e →
      Layered.Check.CTermHasStr (fun x => n₂ x.val) e := by
  intro e hb hc
  induction hc with
  | str h => exact .str ((hEq _ hb).trans h)
  | appL h _ ih =>
    exact .appL ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | appR h _ ih =>
    exact .appR ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | lamDom h _ ih =>
    exact .lamDom ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | lamBody h _ ih =>
    exact .lamBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | piDom h _ ih =>
    exact .piDom ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | piBody h _ ih =>
    exact .piBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letTy h _ ih =>
    exact .letTy ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letVal h _ ih =>
    exact .letVal ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | letBody h _ ih =>
    exact .letBody ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))
  | projRecv h _ ih =>
    exact .projRecv ((hEq _ hb).trans h) (ih (.child hb h (by simp [Layered.Check.nodeChildren])))

private theorem constReach_of_nodeBelow {nodes : Nat → Option expr_ast.Node} {root e c : U32}
    {nd : expr_ast.Node} (hb : Layered.Check.NodeBelow nodes root e)
    (hnd : nodes e.val = some nd) (hc : c ∈ Layered.Check.nodeConsts nd) :
    Layered.Check.ConstReach nodes root c := by
  induction hb with
  | root => exact .here hnd hc
  | child _ hparent hch ih =>
    have hstep : ∀ {u v : U32}, Layered.Check.NodeBelow nodes root u →
        Layered.Check.ConstReach nodes u v → Layered.Check.ConstReach nodes root v := by
      intro u v hbu hcr
      induction hbu with
      | root => exact hcr
      | child _ hp hch' ih' => exact ih' (.child hp hch' hcr)
    exact hstep ‹_› (.child hparent hch (.here hnd hc))

private theorem rawUnivDenotes_of_levelEq {src₁ src₂ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup}
    {l₀ : U32} (hEq : ∀ l, LevelBelow src₂ l₀ l → src₂ l.val = src₁ l.val) :
    ∀ {l : U32} {u : RawLevel ps.length}, LevelBelow src₂ l₀ l →
      RawUnivDenotes src₁ ps hnd l u → RawUnivDenotes src₂ ps hnd l u := by
  intro l u hlb hr
  induction hr with
  | zero hc => exact .zero ((hEq _ hlb).trans hc)
  | param hc hp => exact .param ((hEq _ hlb).trans hc) hp
  | succ hc _ ih =>
    have hc2 := (hEq _ hlb).trans hc
    exact .succ hc2 (ih (.child hlb hc2 (by simp [levelChildren])))
  | max hc _ _ ih1 ih2 =>
    have hc2 := (hEq _ hlb).trans hc
    exact .max hc2
      (ih1 (.child hlb hc2 (by simp [levelChildren])))
      (ih2 (.child hlb hc2 (by simp [levelChildren])))
  | imax hc _ _ ih1 ih2 =>
    have hc2 := (hEq _ hlb).trans hc
    exact .imax hc2
      (ih1 (.child hlb hc2 (by simp [levelChildren])))
      (ih2 (.child hlb hc2 (by simp [levelChildren])))

private theorem rawUnivEval_of_levelEq {src₁ src₂ : Nat → Option level_ast.Univ}
    {l₀ : U32} (hEq : ∀ l, LevelBelow src₂ l₀ l → src₂ l.val = src₁ l.val) :
    ∀ {l : U32} {u : Lvl}, LevelBelow src₂ l₀ l →
      RawUnivEval src₁ l u → RawUnivEval src₂ l u := by
  intro l u hlb hr
  induction hr with
  | zero hc => exact .zero ((hEq _ hlb).trans hc)
  | param hc => exact .param ((hEq _ hlb).trans hc)
  | succ hc _ ih =>
    have hc2 := (hEq _ hlb).trans hc
    exact .succ hc2 (ih (.child hlb hc2 (by simp [levelChildren])))
  | max hc _ _ ih1 ih2 =>
    have hc2 := (hEq _ hlb).trans hc
    exact .max hc2
      (ih1 (.child hlb hc2 (by simp [levelChildren])))
      (ih2 (.child hlb hc2 (by simp [levelChildren])))
  | imax hc _ _ ih1 ih2 =>
    have hc2 := (hEq _ hlb).trans hc
    exact .imax hc2
      (ih1 (.child hlb hc2 (by simp [levelChildren])))
      (ih2 (.child hlb hc2 (by simp [levelChildren])))

private theorem litC_restrict {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {ℓ : Nat} {nm : Lean.Name} {ls : List (Level ℓ)}
    (hk : kept nm) :
    litC E (restrictTable B safeAt kept) nm ls = litC E B nm ls := by
  simp [litC, restrictTable, hk, denoteCoord]

private theorem litC_restrict_of_some {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {ℓ : Nat} {nm : Lean.Name} {ls : List (Level ℓ)} {t : Expr ζ ℓ 0}
    (hk : (∃ occ, B.support nm = some occ) → kept nm)
    (h : litC E B nm ls = some t) :
    litC E (restrictTable B safeAt kept) nm ls = some t := by
  have hsup : ∃ occ, B.support nm = some occ := by
    unfold litC at h
    cases hs : B.support nm with
    | none => simp [hs] at h
    | some occ => exact ⟨occ, rfl⟩
  rw [litC_restrict (hk hsup)]; exact h

private theorem litN_restrict {ζ : Sigs} {E : Env ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {safeAt : U32 → Prop} {kept : Lean.Name → Prop} {ℓ : Nat}
    (hZ : kept `Nat.zero) (hS : kept `Nat.succ) (k : Nat) :
    litN (ℓ := ℓ) E (restrictTable B safeAt kept) k = litN (ℓ := ℓ) E B k := by
  induction k with
  | zero => simp [litN, litC_restrict hZ]
  | succ n ih => simp [litN, litC_restrict hS, ih]

private theorem litN_restrict_of_some {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {safeAt : U32 → Prop} {kept : Lean.Name → Prop} {ℓ : Nat}
    (hZ : (∃ occ, B.support `Nat.zero = some occ) → kept `Nat.zero)
    (hS : (∃ occ, B.support `Nat.succ = some occ) → kept `Nat.succ) :
    ∀ {k : Nat} {t : Expr ζ ℓ 0},
      litN (ℓ := ℓ) E B k = some t →
      litN (ℓ := ℓ) E (restrictTable B safeAt kept) k = some t := by
  intro k
  induction k with
  | zero => intro t h; exact litC_restrict_of_some hZ h
  | succ n ih =>
    intro t h
    unfold litN at h ⊢
    cases hs : litC (ℓ := ℓ) E B `Nat.succ List.nil with
    | none => simp [hs, Bind.bind, Option.bind] at h
    | some s =>
      simp only [hs, Bind.bind, Option.bind] at h
      cases hn : litN (ℓ := ℓ) E B n with
      | none => simp [hn] at h
      | some e =>
        simp only [hn] at h
        rw [litC_restrict_of_some hS hs]
        simp only [Bind.bind, Option.bind, ih hn]
        exact h

private theorem litL_restrict_of_some {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {safeAt : U32 → Prop} {kept : Lean.Name → Prop} {ℓ : Nat}
    (hAll : ∀ nm ∈ Layered.Check.strLitNames, (∃ occ, B.support nm = some occ) → kept nm) :
    ∀ {cs : List Char} {t : Expr ζ ℓ 0},
      litL (ℓ := ℓ) E B cs = some t →
      litL (ℓ := ℓ) E (restrictTable B safeAt kept) cs = some t := by
  intro cs
  induction cs with
  | nil =>
    intro t h
    unfold litL at h ⊢
    cases hnil : litC (ℓ := ℓ) E B `List.nil (List.cons Level.zero List.nil) with
    | none => simp [hnil, Bind.bind, Option.bind] at h
    | some nil_ =>
      simp only [hnil, Bind.bind, Option.bind] at h
      cases hch : litC (ℓ := ℓ) E B `Char List.nil with
      | none => simp [hch] at h
      | some ch =>
        simp only [hch] at h
        rw [litC_restrict_of_some (hAll `List.nil (by decide)) hnil]
        simp only [Bind.bind, Option.bind, litC_restrict_of_some (hAll `Char (by decide)) hch]
        exact h
  | cons c cs ih =>
    intro t h
    unfold litL at h ⊢
    cases hco : litC (ℓ := ℓ) E B `List.cons (List.cons Level.zero List.nil) with
    | none => simp [hco, Bind.bind, Option.bind] at h
    | some cons_ =>
      simp only [hco, Bind.bind, Option.bind] at h
      cases hch : litC (ℓ := ℓ) E B `Char List.nil with
      | none => simp [hch] at h
      | some ch =>
        simp only [hch] at h
        cases hof : litC (ℓ := ℓ) E B `Char.ofNat List.nil with
        | none => simp [hof] at h
        | some ofNat =>
          simp only [hof] at h
          cases hn : litN (ℓ := ℓ) E B c.toNat with
          | none => simp [hn] at h
          | some n =>
            simp only [hn] at h
            cases htl : litL (ℓ := ℓ) E B cs with
            | none => simp [htl] at h
            | some tl =>
              simp only [htl] at h
              rw [litC_restrict_of_some (hAll `List.cons (by decide)) hco]
              simp only [Bind.bind, Option.bind,
                litC_restrict_of_some (hAll `Char (by decide)) hch,
                litC_restrict_of_some (hAll `Char.ofNat (by decide)) hof,
                litN_restrict_of_some (hAll `Nat.zero (by decide)) (hAll `Nat.succ (by decide)) hn,
                ih htl]
              exact h

private theorem litS_restrict_of_some {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {safeAt : U32 → Prop} {kept : Lean.Name → Prop} {ℓ : Nat}
    (hAll : ∀ nm ∈ Layered.Check.strLitNames, (∃ occ, B.support nm = some occ) → kept nm)
    {s : String} {t : Expr ζ ℓ 0}
    (h : litS (ℓ := ℓ) E B s = some t) :
    litS (ℓ := ℓ) E (restrictTable B safeAt kept) s = some t := by
  unfold litS at h ⊢
  cases hof : litC (ℓ := ℓ) E B `String.ofList List.nil with
  | none => simp [hof, Bind.bind, Option.bind] at h
  | some ofL =>
    simp only [hof, Bind.bind, Option.bind] at h
    cases hl : litL (ℓ := ℓ) E B s.toList with
    | none => simp [hl] at h
    | some l =>
      simp only [hl] at h
      rw [litC_restrict_of_some (hAll `String.ofList (by decide)) hof]
      simp only [Bind.bind, Option.bind, litL_restrict_of_some hAll hl]
      exact h

private theorem exprDenotes_restrict {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {nodes₁ nodes₂ : Nat → Option expr_ast.Node}
    {src₁ src₂ : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {root : U32}
    (hNodes : ∀ e, Layered.Check.NodeBelow nodes₂ root e → nodes₂ e.val = nodes₁ e.val)
    (hLevels : ∀ e nd l₀ l, Layered.Check.NodeBelow nodes₂ root e → nodes₂ e.val = some nd →
      l₀ ∈ nodeLevels nd → LevelBelow src₂ l₀ l → src₂ l.val = src₁ l.val)
    (hRes : ∀ e c occ, Layered.Check.NodeBelow nodes₂ root e →
      ((∃ us, nodes₂ e.val = some (.Const c us)) ∨ (∃ idx s, nodes₂ e.val = some (.Proj c idx s))) →
      B.resolve c = some occ → safeAt c)
    (hNat : ∀ e k, Layered.Check.NodeBelow nodes₂ root e → nodes₂ e.val = some (.Nat k) →
      ∀ nm ∈ Layered.Check.natLitNames, kept nm)
    (hStr : ∀ e s, Layered.Check.NodeBelow nodes₂ root e → nodes₂ e.val = some (.Str s) →
      ∀ nm ∈ Layered.Check.strLitNames, (∃ occ, B.support nm = some occ) → kept nm) :
    ∀ {e : U32} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext ζ ps.length n m} {φ : U32 → Option (Var n)}
      {t : Expr ζ ps.length n},
      Layered.Check.NodeBelow nodes₂ root e →
      ExprDenotes E K B nodes₁ src₁ ps hnd Ξ φ e t →
      ExprDenotes E K (restrictTable B safeAt kept) nodes₂ src₂ ps hnd Ξ φ e t := by
  intro e n m Ξ φ t hb hd
  induction hd with
  | bound hlt hc => exact .bound hlt ((hNodes _ hb).trans hc)
  | free hc hf => exact .free ((hNodes _ hb).trans hc) hf
  | sort hc hu =>
    have hc2 := (hNodes _ hb).trans hc
    obtain ⟨r, hr, hreq⟩ := hu
    exact .sort hc2 ⟨r, rawUnivDenotes_of_levelEq
      (fun l hlb => hLevels _ _ _ l hb hc2 (by simp [nodeLevels]) hlb) .root hr, hreq⟩
  | @const _ _ _ _ _ cname us ls occ rc t' hc hr hco hus hden =>
    have hc2 := (hNodes _ hb).trans hc
    have hsafeC := hRes _ _ _ hb (.inl ⟨_, hc2⟩) hr
    have hus2 : List.Forall₂ (UnivDenotes src₂ ps hnd) (UniverseArgs.toList us) ls := by
      have aux : ∀ {l1 : List U32} {l2 : List (Level ps.length)},
          (∀ l₀ ∈ l1, l₀ ∈ nodeLevels (.Const cname us)) →
          List.Forall₂ (UnivDenotes src₁ ps hnd) l1 l2 →
          List.Forall₂ (UnivDenotes src₂ ps hnd) l1 l2 := by
        intro l1 l2 hsub hfa
        induction hfa with
        | nil => exact .nil
        | cons h1 _ ih =>
          obtain ⟨r, hr', hreq⟩ := h1
          exact .cons ⟨r, rawUnivDenotes_of_levelEq
            (fun l hlb => hLevels _ _ _ l hb hc2 (hsub _ (List.mem_cons_self ..)) hlb) .root hr', hreq⟩
            (ih fun l₀ hl₀ => hsub l₀ (List.mem_cons_of_mem _ hl₀))
      exact aux (fun _ h => h) hus
    exact .const hc2 (by simp [restrictTable, hsafeC, hr]) hco hus2 hden
  | app hc _ _ ih1 ih2 =>
    have hc2 := (hNodes _ hb).trans hc
    exact .app hc2
      (ih1 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih2 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
  | lam hc _ _ ih1 ih2 =>
    have hc2 := (hNodes _ hb).trans hc
    exact .lam hc2
      (ih1 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih2 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
  | pi hc _ _ ih1 ih2 =>
    have hc2 := (hNodes _ hb).trans hc
    exact .pi hc2
      (ih1 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih2 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    have hc2 := (hNodes _ hb).trans hc
    exact .letE hc2
      (ih1 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih2 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih3 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
  | natLit hc hlit =>
    have hc2 := (hNodes _ hb).trans hc
    have hk := hNat _ _ hb hc2
    exact .natLit hc2 ((litN_restrict (hk `Nat.zero (by decide)) (hk `Nat.succ (by decide)) _).trans hlit)
  | strLit hc hlit =>
    have hc2 := (hNodes _ hb).trans hc
    exact .strLit hc2 (litS_restrict_of_some (hStr _ _ hb hc2) hlit)
  | proj hc hr hco hdec huniq hlt hidx _ hty hok htele ih =>
    have hc2 := (hNodes _ hb).trans hc
    have hsafeC := hRes _ _ _ hb (.inr ⟨_, _, hc2⟩) hr
    exact .proj hc2 (by simp [restrictTable, hsafeC, hr]) hco hdec huniq hlt hidx
      (ih (.child hb hc2 (by simp [Layered.Check.nodeChildren]))) hty hok htele

private theorem exprProjTeleOK_restrict {ζ : Sigs} {E : Env ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    {B : BindingTable E pre} {safeAt : U32 → Prop} {kept : Lean.Name → Prop}
    {nodes₁ nodes₂ : Nat → Option expr_ast.Node} {root : U32}
    (hNodes : ∀ e, Layered.Check.NodeBelow nodes₂ root e → nodes₂ e.val = nodes₁ e.val)
    (hRes : ∀ e c occ, Layered.Check.NodeBelow nodes₂ root e →
      (∃ idx s, nodes₂ e.val = some (.Proj c idx s)) → B.resolve c = some occ → safeAt c) :
    ∀ {ℓ n : Nat} {e : U32} {t : Expr ζ ℓ n},
      Layered.Check.NodeBelow nodes₂ root e →
      ExprProjTeleOK E B nodes₁ e t →
      ExprProjTeleOK E (restrictTable B safeAt kept) nodes₂ e t := by
  intro ℓ n e t hb hp
  induction hp with
  | bound hc => exact .bound ((hNodes _ hb).trans hc)
  | free hc => exact .free ((hNodes _ hb).trans hc)
  | sort hc => exact .sort ((hNodes _ hb).trans hc)
  | const hc => exact .const ((hNodes _ hb).trans hc)
  | natLit hc => exact .natLit ((hNodes _ hb).trans hc)
  | strLit hc => exact .strLit ((hNodes _ hb).trans hc)
  | app hc _ _ ih1 ih2 =>
    have hc2 := (hNodes _ hb).trans hc
    exact .app hc2
      (ih1 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih2 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
  | lam hc _ _ ih1 ih2 =>
    have hc2 := (hNodes _ hb).trans hc
    exact .lam hc2
      (ih1 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih2 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
  | pi hc _ _ ih1 ih2 =>
    have hc2 := (hNodes _ hb).trans hc
    exact .pi hc2
      (ih1 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih2 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
  | letE hc _ _ _ ih1 ih2 ih3 =>
    have hc2 := (hNodes _ hb).trans hc
    exact .letE hc2
      (ih1 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih2 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
      (ih3 (.child hb hc2 (by simp [Layered.Check.nodeChildren])))
  | proj hc hr hco hdec huniq hlt hidx _ hpt ih =>
    have hc2 := (hNodes _ hb).trans hc
    have hsafeC := hRes _ _ _ hb ⟨_, _, hc2⟩ hr
    exact .proj hc2 (by simp [restrictTable, hsafeC, hr]) hco hdec huniq hlt hidx
      (ih (.child hb hc2 (by simp [Layered.Check.nodeChildren]))) hpt

private theorem slotBelow_to_nodeBelow_of_eq {nodes₁ nodes₂ : Nat → Option expr_ast.Node}
    {root e : U32}
    (hEq : ∀ u, Layered.Check.NodeBelow nodes₁ root u → nodes₂ u.val = nodes₁ u.val)
    (h : Layered.Check.SlotBelow Layered.Session.index (Layered.Session.nodesV nodes₂) root e) :
    Layered.Check.NodeBelow nodes₁ root e := by
  induction h with
  | refl => exact .root
  | @appF p f a _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @appA p f a _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @lamD p d b _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @lamB p d b _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @piD p d b _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @piB p d b _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @letT p a v b _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @letV p a v b _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @letB p a v b _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])
  | @projS p n f s _ hc ih =>
    rw [Layered.Session.nodesV, Layered.Session.index, hEq p ih] at hc
    cases hnd : nodes₁ p.val with
    | none => simp [hnd] at hc
    | some w =>
      cases w <;> simp [Layered.Session.nodeV, hnd] at hc
      rcases hc with ⟨rfl, rfl, rfl⟩
      exact .child ih hnd (by simp [Layered.Check.nodeChildren])

private theorem knownExtends_of_headsKept {ev₀ ev_c : env.Environment}
    {ctx₀ ctx_c : synthetic.Context} {kn₀ kn_c : nbe.Known}
    (hres₀ : Layered.Check.KnownResolutions ev₀ ctx₀ kn₀)
    (hheads : Layered.Check.HeadsKept ev₀ ctx₀ ev_c ctx_c)
    (hres_c : Layered.Check.KnownResolutions ev_c ctx_c kn_c)
    (hsucc₀ : ∃ succ, kn₀.nat_succ = some succ) :
    KnownExtends kn₀ kn_c := by
  have hslot : ∀ (i : Nat) (m : U32), (Layered.Check.knownOptions kn₀)[i]? = some (some m) →
      (Layered.Check.knownOptions kn_c)[i]? = some (some m) := by
    intro i m hi
    have hlt : i < (Layered.Check.knownOptions kn₀).length :=
      (List.getElem?_eq_some_iff.mp hi).1
    have hltT : i < (Layered.Check.knownTexts.map toStr).length := by
      simpa [Layered.Check.knownTexts, Layered.Check.knownOptions] using hlt
    have hltC : i < (Layered.Check.knownOptions kn_c).length := by
      simpa [Layered.Check.knownOptions] using hlt
    set text := (Layered.Check.knownTexts.map toStr)[i]'hltT
    have ht : (Layered.Check.knownTexts.map toStr)[i]? = some text := List.getElem?_eq_getElem hltT
    have hr0 := hres₀ i text (some m) ht hi
    have hrc := hheads text (List.getElem_mem hltT) m hr0
    have hoc : (Layered.Check.knownOptions kn_c)[i]? = some ((Layered.Check.knownOptions kn_c)[i]'hltC) :=
      List.getElem?_eq_getElem hltC
    have hrc2 := hres_c i text _ ht hoc
    have heq := Result.ok_injective (hrc2.symm.trans hrc)
    rw [hoc, heq]
  have hsuccEq : kn₀.nat_succ = kn_c.nat_succ := by
    obtain ⟨s, hs⟩ := hsucc₀
    have hs' := hslot 2 s (by simp [Layered.Check.knownOptions, hs])
    simp only [Layered.Check.knownOptions, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hs'
    rw [hs, hs']
  exact
    { nat := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 0 m (by simp [Layered.Check.knownOptions, hm])
      nat_zero := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 1 m (by simp [Layered.Check.knownOptions, hm])
      nat_succ := hsuccEq.symm
      string := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 3 m (by simp [Layered.Check.knownOptions, hm])
      string_of_list := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 4 m (by simp [Layered.Check.knownOptions, hm])
      char_ := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 5 m (by simp [Layered.Check.knownOptions, hm])
      char_of_nat := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 6 m (by simp [Layered.Check.knownOptions, hm])
      list := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 7 m (by simp [Layered.Check.knownOptions, hm])
      list_nil := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 8 m (by simp [Layered.Check.knownOptions, hm])
      list_cons := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 9 m (by simp [Layered.Check.knownOptions, hm])
      bool_true := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 10 m (by simp [Layered.Check.knownOptions, hm])
      bool_false := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 11 m (by simp [Layered.Check.knownOptions, hm])
      eager_reduce := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 12 m (by simp [Layered.Check.knownOptions, hm])
      and_ := fun m hm => by simpa [Layered.Check.knownOptions] using hslot 13 m (by simp [Layered.Check.knownOptions, hm]) }

private theorem boolean_mono_receipt {ev₀ ev_c : env.Environment} {kn₀ kn_c : nbe.Known}
    {b ff tt : U32}
    (hmap₀ : DeclsMapAgree ev₀) (hmap_c : DeclsMapAgree ev_c)
    (hrows_c : ∀ m d, lookupDeclInMap ev_c.decls m = .ok (some d) → env.Environment.get ev_c m = .ok (.Ok d))
    (hget_lookup₀ : ∀ m d, env.Environment.get ev₀ m = .ok (.Ok d) → lookupDeclInMap ev₀.decls m = .ok (some d))
    (hps₀ : Layered.Check.PartialShape ev₀)
    (hrowsKept : Layered.Check.RowsKept ev₀ ev_c)
    (hknExt : KnownExtends kn₀ kn_c)
    (hbool₀ : native.boolean ev₀ kn₀ = Result.ok (some (b, ff, tt))) :
    native.boolean ev_c kn_c = Result.ok (some (b, ff, tt)) ∧
    (∃ dT npT nfT, lookupDeclInMap ev₀.decls tt = .ok (some dT) ∧ dT.kind = .Constructor b npT nfT) ∧
    (∃ dF npF nfF, lookupDeclInMap ev₀.decls ff = .ok (some dF) ∧ dF.kind = .Constructor b npF nfF) := by
  obtain ⟨hff, htt, ⟨dT, npT, nfT, hgetT, hdkT⟩, ⟨dF, npF, nfF, hgetF, hdkF⟩⟩ :=
    boolean_unpack hmap₀ hbool₀
  have hlookT := hget_lookup₀ tt dT hgetT
  have hlookF := hget_lookup₀ ff dF hgetF
  obtain ⟨dT', hlookT', hkT⟩ := hrowsKept tt dT hlookT
  obtain ⟨dF', hlookF', hkF⟩ := hrowsKept ff dF hlookF
  have hdkT' : dT'.kind = .Constructor b npT nfT := by
    by_cases hs : Layered.Check.declSafe dT
    · rw [hkT.1 hs]; exact hdkT
    · have hp : dT.«partial» = false := by
        cases h : dT.«partial» with
        | false => rfl
        | true => have := hps₀ tt dT hlookT h; simp [Layered.Check.plainKind, hdkT] at this
      exact ((hkT.2 hs).2.2 (by simp [Layered.Check.plainKind, hdkT]) hp).1.trans hdkT
  have hdkF' : dF'.kind = .Constructor b npF nfF := by
    by_cases hs : Layered.Check.declSafe dF
    · rw [hkF.1 hs]; exact hdkF
    · have hp : dF.«partial» = false := by
        cases h : dF.«partial» with
        | false => rfl
        | true => have := hps₀ ff dF hlookF h; simp [Layered.Check.plainKind, hdkF] at this
      exact ((hkF.2 hs).2.2 (by simp [Layered.Check.plainKind, hdkF]) hp).1.trans hdkF
  have hmT' := (hmap_c tt dT').mpr (hrows_c tt dT' hlookT')
  have hmF' := (hmap_c ff dF').mpr (hrows_c ff dF' hlookF')
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok] at hmT' hmF'
  have hres : native.boolean ev_c kn_c = Result.ok (some (b, ff, tt)) := by
    unfold native.boolean
    rw [hknExt.bool_false ff hff, hknExt.bool_true tt htt]
    dsimp only
    simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, bind_ok]
    rw [hmT', bind_ok]
    simp only [lift, bind_ok, hdkT']
    rw [hmF', bind_ok]
    simp only [hdkF', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨hres, ⟨dT, npT, nfT, hlookT, hdkT⟩, ⟨dF, npF, nfF, hlookF, hdkF⟩⟩

private theorem lookup_of_maskWorld_decl {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {S_drop : U32 → Bool} (henv : Layered.Check.EnvOK t ev ctx rows) {m : U32} {d : DeclInfo}
    (h : (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl m = some d) :
    S_drop m = false ∧ ∃ raw, lookupDeclInMap ev.decls m = .ok (some raw) ∧ d = declInfoOf raw := by
  unfold Layered.Check.maskWorld at h; dsimp only at h
  cases hsd : S_drop m with
  | true => simp [hsd] at h
  | false =>
    simp only [hsd, Bool.false_eq_true, ↓reduceIte] at h
    unfold natFreeWorld at h; dsimp only at h
    split at h
    · rename_i hex
      have hget := hex.choose_spec
      rw [Layered.Check.env_get_rows henv.table] at hget
      cases hrow : rows m with
      | none => rw [hrow] at hget; cases hget
      | some raw =>
        rw [hrow] at hget
        have hrawEq : hex.choose = raw := (Option.some.inj hget).symm
        cases h
        exact ⟨rfl, raw, by rw [henv.table.map m, hrow], by rw [hrawEq]⟩
    · cases h

private theorem maskWorld_decl_of_lookup {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {rows : U32 → Option env.Decl}
    {S_drop : U32 → Bool} (henv : Layered.Check.EnvOK t ev ctx rows) {m : U32} {raw : env.Decl}
    (hsd : S_drop m = false) (hlook : lookupDeclInMap ev.decls m = .ok (some raw)) :
    (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl m = some (declInfoOf raw) := by
  simp only [Layered.Check.maskWorld, hsd, Bool.false_eq_true, ↓reduceIte]
  exact natFreeWorld_decl_of_lookup henv hlook

private theorem origin_crowEdge_to_consumer {t₀ t_c : term.Terms} {ev₀ ev_c : env.Environment}
    {ctx₀ ctx_c : synthetic.Context} {rows₀ rows_c : U32 → Option env.Decl}
    {kn_c : nbe.Known} {S_drop : U32 → Bool}
    (hs₀ : Layered.Terms.StoreOK t₀.u.levels t₀.scope)
    (he₀ : Layered.Check.EnvOK t₀ ev₀ ctx₀ rows₀)
    (hcl₀ : Layered.Check.DeclsClosed t₀ ev₀)
    (envOK_c : Layered.Check.EnvOK t_c ev_c ctx_c rows_c)
    (hsim : ReceiptSim t₀ ev₀ ctx₀ t_c ev_c ctx_c)
    {m k : U32}
    (he : CRowEdge (Layered.Check.maskWorld (natFreeWorld t₀ ev₀ kn_c) S_drop) m k) :
    CRowEdge (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) m k := by
  cases he with
  | ty hdm hct =>
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
    have htyEq : rawC.ty = raw.ty := by
      by_cases hs : Layered.Check.declSafe raw
      · rw [hk.1 hs]
      · exact (hk.2 hs).2.1
    have hMC := maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC
    have hnodeEq := fun e hb => (receiptSim_node_eq hs₀ he₀ hsim hlook (.inl rfl) e hb).2
    refine .ty hMC ?_
    change CTermNames (fun x => termCell t_c.scope x.val) rawC.ty k
    rw [htyEq]
    exact cTermNames_of_nodeEq hnodeEq .root hct
  | defVal hdm hsafe hkind hct =>
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    have hMC := maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd (hsim.rows.safe hlook hsafe)
    have hnodeEq := fun e hb =>
      (receiptSim_node_eq hs₀ he₀ hsim hlook (.inr (.inl ⟨_, _, hkind, hsafe, rfl⟩)) e hb).2
    exact .defVal hMC hsafe hkind (cTermNames_of_nodeEq hnodeEq .root hct)
  | recRuleCtor hdm hkind hr =>
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    dsimp only [declInfoOf] at hkind
    obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
    have hkC : rawC.kind = raw.kind := by
      by_cases hs : Layered.Check.declSafe raw
      · rw [hk.1 hs]
      · have hp : raw.«partial» = false := by
          cases h : raw.«partial» with
          | false => rfl
          | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
        exact ((hk.2 hs).2.2 (by simp [Layered.Check.plainKind, hkind]) hp).1
    exact .recRuleCtor (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
      (by simpa [declInfoOf, hkC] using hkind) hr
  | recRuleRhs hdm hkind hr hct =>
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    dsimp only [declInfoOf] at hkind
    obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
    have hp : raw.«partial» = false := by
      cases h : raw.«partial» with
      | false => rfl
      | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
    have hkC : rawC.kind = raw.kind := by
      by_cases hs : Layered.Check.declSafe raw
      · rw [hk.1 hs]
      · exact ((hk.2 hs).2.2 (by simp [Layered.Check.plainKind, hkind]) hp).1
    have hnodeEq := fun e hb =>
      (receiptSim_node_eq hs₀ he₀ hsim hlook (.inr (.inr ⟨_, _, _, _, _, _, _, _, hkind, hp, hr, rfl⟩)) e hb).2
    exact .recRuleRhs (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
      (by simpa [declInfoOf, hkC] using hkind) hr (cTermNames_of_nodeEq hnodeEq .root hct)
  | ctorInduct hdm hkind =>
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    dsimp only [declInfoOf] at hkind
    obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
    have hkC : rawC.kind = raw.kind := by
      by_cases hs : Layered.Check.declSafe raw
      · rw [hk.1 hs]
      · have hp : raw.«partial» = false := by
          cases h : raw.«partial» with
          | false => rfl
          | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
        exact ((hk.2 hs).2.2 (by simp [Layered.Check.plainKind, hkind]) hp).1
    exact .ctorInduct (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
      (by simpa [declInfoOf, hkC] using hkind)
  | recInduct hdm hkind =>
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    dsimp only [declInfoOf] at hkind
    obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
    have hkC : rawC.kind = raw.kind := by
      by_cases hs : Layered.Check.declSafe raw
      · rw [hk.1 hs]
      · have hp : raw.«partial» = false := by
          cases h : raw.«partial» with
          | false => rfl
          | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
        exact ((hk.2 hs).2.2 (by simp [Layered.Check.plainKind, hkind]) hp).1
    exact .recInduct (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
      (by simpa [declInfoOf, hkC] using hkind)
  | indCtor hdm hkind hc =>
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    dsimp only [declInfoOf] at hkind
    obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
    have hkC : rawC.kind = raw.kind := by
      by_cases hs : Layered.Check.declSafe raw
      · rw [hk.1 hs]
      · have hp : raw.«partial» = false := by
          cases h : raw.«partial» with
          | false => rfl
          | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
        exact ((hk.2 hs).2.2 (by simp [Layered.Check.plainKind, hkind]) hp).1
    exact .indCtor (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
      (by simpa [declInfoOf, hkC] using hkind) hc
  | indAll hdm hkind hm =>
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    dsimp only [declInfoOf] at hkind
    obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
    have hkC : rawC.kind = raw.kind := by
      by_cases hs : Layered.Check.declSafe raw
      · rw [hk.1 hs]
      · have hp : raw.«partial» = false := by
          cases h : raw.«partial» with
          | false => rfl
          | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
        exact ((hk.2 hs).2.2 (by simp [Layered.Check.plainKind, hkind]) hp).1
    exact .indAll (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
      (by simpa [declInfoOf, hkC] using hkind) hm

private theorem origin_worldSubClosed {t₀ t_c : term.Terms} {ev₀ ev_c : env.Environment}
    {ctx₀ ctx_c : synthetic.Context} {rows₀ rows_c : U32 → Option env.Decl}
    {kn_c : nbe.Known} {S_drop : U32 → Bool}
    (hs₀ : Layered.Terms.StoreOK t₀.u.levels t₀.scope)
    (he₀ : Layered.Check.EnvOK t₀ ev₀ ctx₀ rows₀)
    (hcl₀ : Layered.Check.DeclsClosed t₀ ev₀)
    (envOK_c : Layered.Check.EnvOK t_c ev_c ctx_c rows_c)
    (hsim : ReceiptSim t₀ ev₀ ctx₀ t_c ev_c ctx_c)
    (hsub_c : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop)
      (natFreeWorld t_c ev_c kn_c) S_drop) :
    Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld t₀ ev₀ kn_c) S_drop)
      (natFreeWorld t₀ ev₀ kn_c) S_drop :=
  { node_eq := rfl
    srcLevel_eq := rfl
    level_eq := rfl
    known_eq := rfl
    natOp_eq := rfl
    authorized_clean := fun _ _ => Iff.rfl
    decl_clean := fun m hm => by simp only [Layered.Check.maskWorld, hm, Bool.false_eq_true, ↓reduceIte]
    decl_new := fun m hm => by simp only [Layered.Check.maskWorld, hm, ↓reduceIte]
    row_closed := fun m d k hdm he => by
      obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
      obtain ⟨rawC, hlookC, _⟩ := hsim.rows m raw hlook
      exact hsub_c.row_closed m (declInfoOf rawC) k
        (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
        (origin_crowEdge_to_consumer hs₀ he₀ hcl₀ envOK_c hsim he)
    decl_ty_clean := fun m d hdm => by
      obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
      obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
      have htyEq : rawC.ty = raw.ty := by
        by_cases hs : Layered.Check.declSafe raw
        · rw [hk.1 hs]
        · exact (hk.2 hs).2.1
      have hcC := hsub_c.decl_ty_clean m (declInfoOf rawC)
        (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
      have hnodeEq := fun e hb => (receiptSim_node_eq hs₀ he₀ hsim hlook (.inl rfl) e hb).2
      refine ⟨fun c hc => hcC.1 c (by
          change CTermNames (fun x => termCell t_c.scope x.val) rawC.ty c
          rw [htyEq]; exact cTermNames_of_nodeEq hnodeEq .root hc),
        fun i hi => hcC.2.1 i (by
          change Layered.Check.CTermFrees (fun x => termCell t_c.scope x.val) rawC.ty i
          rw [htyEq]; exact cTermFrees_of_nodeEq hnodeEq .root hi),
        fun hstr => ?_⟩
      have hsC := hcC.2.2 (by
        change Layered.Check.CTermHasStr (fun x => termCell t_c.scope x.val) rawC.ty
        rw [htyEq]; exact cTermHasStr_of_nodeEq hnodeEq .root hstr)
      exact stringKnownClean_of_known_eq
        ((maskWorld_natFreeWorld_known t₀ ev₀ kn_c S_drop).trans
          (maskWorld_natFreeWorld_known t_c ev_c kn_c S_drop).symm) hsC
    decl_def_clean := fun m d val hints hdm hsafe hkind => by
      obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
      have hMC := maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd (hsim.rows.safe hlook hsafe)
      have hcC := hsub_c.decl_def_clean m (declInfoOf raw) val hints hMC hsafe hkind
      have hnodeEq := fun e hb =>
        (receiptSim_node_eq hs₀ he₀ hsim hlook (.inr (.inl ⟨val, hints, hkind, hsafe, rfl⟩)) e hb).2
      refine ⟨fun c hc => hcC.1 c (cTermNames_of_nodeEq hnodeEq .root hc),
        fun i hi => hcC.2.1 i (cTermFrees_of_nodeEq hnodeEq .root hi),
        fun hstr => ?_⟩
      have hsC := hcC.2.2 (cTermHasStr_of_nodeEq hnodeEq .root hstr)
      exact stringKnownClean_of_known_eq
        ((maskWorld_natFreeWorld_known t₀ ev₀ kn_c S_drop).trans
          (maskWorld_natFreeWorld_known t_c ev_c kn_c S_drop).symm) hsC
    decl_rec_clean := fun m d np ni nm nmin rules k ind r hdm hkind hr => by
      obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
      dsimp only [declInfoOf] at hkind
      obtain ⟨rawC, hlookC, hk⟩ := hsim.rows m raw hlook
      have hp : raw.«partial» = false := by
        cases h : raw.«partial» with
        | false => rfl
        | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
      have hkC : rawC.kind = raw.kind := by
        by_cases hs : Layered.Check.declSafe raw
        · rw [hk.1 hs]
        · exact ((hk.2 hs).2.2 (by simp [Layered.Check.plainKind, hkind]) hp).1
      have hcC := hsub_c.decl_rec_clean m (declInfoOf rawC) np ni nm nmin rules k ind r
        (maskWorld_decl_of_lookup (kn := kn_c) envOK_c hsd hlookC)
        (by simpa [declInfoOf, hkC] using hkind) hr
      have hnodeEq := fun e hb =>
        (receiptSim_node_eq hs₀ he₀ hsim hlook (.inr (.inr ⟨np, ni, nm, nmin, rules, k, ind, r, hkind, hp, hr, rfl⟩)) e hb).2
      refine ⟨fun c hc => hcC.1 c (cTermNames_of_nodeEq hnodeEq .root hc),
        fun i hi => hcC.2.1 i (cTermFrees_of_nodeEq hnodeEq .root hi),
        fun hstr => ?_⟩
      have hsC := hcC.2.2 (cTermHasStr_of_nodeEq hnodeEq .root hstr)
      exact stringKnownClean_of_known_eq
        ((maskWorld_natFreeWorld_known t₀ ev₀ kn_c S_drop).trans
          (maskWorld_natFreeWorld_known t_c ev_c kn_c S_drop).symm) hsC }

private def originGenCtx (g_c : GenContextC) : GenContextC where
  resolve := fun sp => if sp ∈ knownNameList then g_c.resolve sp else none
  domainOnly := fun sp h => by
    split_ifs with hkn
    · exact g_c.domainOnly sp h
    · rfl
  injective := fun sp₁ sp₂ m h1 h2 => by
    split_ifs at h1 h2
    exact g_c.injective sp₁ sp₂ m h1 h2

private theorem origin_worldAgreesC {t₀ t_c : term.Terms} {ev₀ ev_c : env.Environment}
    {ctx₀ ctx_c : synthetic.Context} {rows₀ rows_c : U32 → Option env.Decl}
    {kn₀ kn_c : nbe.Known} {g_c : GenContextC} {K₀ : U32 → Prop} {S_drop : U32 → Bool}
    {L : LogicalWorld} {nat₀ : U32}
    (hs₀ : Layered.Terms.StoreOK t₀.u.levels t₀.scope)
    (hl₀ : LevelArenaWF t₀.u.levels)
    (he₀ : Layered.Check.EnvOK t₀ ev₀ ctx₀ rows₀)
    (hcl₀ : Layered.Check.DeclsClosed t₀ ev₀)
    (envOK_c : Layered.Check.EnvOK t_c ev_c ctx_c rows_c)
    (hsim : ReceiptSim t₀ ev₀ ctx₀ t_c ev_c ctx_c)
    (hkeyInj : ∀ sp ∈ Layered.Check.strLitNames, ∀ m₁ m₂,
      NameKeyDenotes (arenaCell ev_c.name_keys) m₁ sp → g_c.resolve sp = some m₂ → m₁ = m₂)
    (hLsrc : L.srcLevels = arenaCell t_c.u.levels)
    (hAg_c : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ (withTerms L t_c))
    (hEdgeToC : ∀ {m k}, CRowEdge (Layered.Check.maskWorld (natFreeWorld t₀ ev₀ kn_c) S_drop) m k →
      CRowEdge (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) m k)
    (hnat₀ : kn₀.nat = some nat₀) (hknExt : KnownExtends kn₀ kn_c)
    (hsafeNat : ∃ d, (Layered.Check.maskWorld (natFreeWorld t₀ ev₀ kn_c) S_drop).decl nat₀ = some d ∧ d.Safe) :
    let MOr0 := Layered.Check.maskWorld (natFreeWorld t₀ ev₀ kn_c) S_drop
    let M_c := Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop
    let safeAt : U32 → Prop := fun m => ∃ d, MOr0.decl m = some d ∧ d.Safe
    let kept : Lean.Name → Prop := fun sp => sp ∈ knownNameList ∧ ∃ m, g_c.resolve sp = some m ∧ safeAt m
    let BOr0 := restrictTable L.B safeAt kept
    let LOr0 : LogicalWorld := { L with B := BOr0, srcLevels := arenaCell t₀.u.levels }
    let K₀Or0 : U32 → Prop := fun m => CFootprint M_c g_c K₀ m ∧ safeAt m
    (hkeptZero : kept `Nat.zero) → (hkeptSucc : kept `Nat.succ) →
    WorldAgreesC MOr0 (originGenCtx g_c) K₀Or0 (withTerms LOr0 t₀) := by
  intro MOr0 M_c safeAt kept BOr0 LOr0 K₀Or0 hkeptZero hkeptSucc
  classical
  have hMC_of_safe₀ : ∀ {m d}, MOr0.decl m = some d → d.Safe → M_c.decl m = some d := by
    intro m d hdm hsafe
    obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
    exact maskWorld_decl_of_lookup envOK_c hsd (hsim.rows.safe hlook hsafe)
  have hsafe₀_of_lookup_and_C : ∀ {m raw dC}, lookupDeclInMap ev₀.decls m = .ok (some raw) →
      M_c.decl m = some dC → dC.Safe → MOr0.decl m = some (declInfoOf raw) ∧ (declInfoOf raw).Safe := by
    intro m raw dC hlook₀ hMC hsC
    obtain ⟨hsd, rawC, hlookC, rfl⟩ := lookup_of_maskWorld_decl envOK_c hMC
    obtain ⟨rawC', hlookC', hk⟩ := hsim.rows m raw hlook₀
    have heq : rawC' = rawC := Option.some.inj (Result.ok_injective (hlookC'.symm.trans hlookC))
    subst heq
    have hsafe₀ : Layered.Check.declSafe raw := by
      by_contra hns
      exact (hk.2 hns).1 hsC
    exact ⟨maskWorld_decl_of_lookup he₀ hsd hlook₀, hsafe₀⟩
  have hsafeAt_of_resolve : ∀ {m raw occ}, lookupDeclInMap ev₀.decls m = .ok (some raw) →
      L.B.resolve m = some occ → safeAt m := by
    intro m raw occ hlook₀ hresL
    obtain ⟨dC, hMC, hsC⟩ := hAg_c.resolveSafe m occ hresL
    exact ⟨declInfoOf raw, hsafe₀_of_lookup_and_C hlook₀ hMC hsC⟩
  have hkept_of_spelled : ∀ {nm}, nm ∈ Layered.Check.strLitNames → Layered.Check.Spelled ev₀ nm →
      ∀ occ, L.B.support nm = some occ → kept nm := by
    intro nm hnm hsp occ hsupL
    obtain ⟨m₁, d₁, _, hden₀, hlook₀⟩ := hsp
    have hdenC : NameKeyDenotes (arenaCell ev_c.name_keys) m₁ nm :=
      Leap.EndStatement.NameKeyDenotes.mono (arenaExtends_of_indexExtends hsim.nameKeys) hden₀
    have hspAg := hAg_c.spellingsAgree nm (Layered.Session.strLit_fixed nm hnm)
    dsimp only [withTerms] at hspAg
    cases hgres : g_c.resolve nm with
    | none => rw [hgres] at hspAg; rw [hspAg] at hsupL; cases hsupL
    | some m₂ =>
      rw [hgres] at hspAg
      dsimp only at hspAg
      cases hMC : M_c.decl m₂ with
      | none =>
        have hMC' := hMC
        dsimp only [M_c] at hMC'
        rw [hMC'] at hspAg; rw [hspAg] at hsupL; cases hsupL
      | some d₂ =>
        have hMC' := hMC
        dsimp only [M_c] at hMC'
        rw [hMC'] at hspAg
        by_cases hs2 : d₂.unsafe_ = false ∧ d₂.partial_ = false
        · have hmEq : m₁ = m₂ := hkeyInj nm hnm m₁ m₂ hdenC hgres
          subst hmEq
          have hknMem : nm ∈ knownNameList := by fin_cases hnm <;> decide
          exact ⟨hknMem, m₁, hgres, ⟨declInfoOf d₁, hsafe₀_of_lookup_and_C hlook₀ hMC hs2⟩⟩
        · simp only [hs2, ↓reduceIte] at hspAg; rw [hspAg] at hsupL; cases hsupL
  have hFootToC : ∀ {m}, CFootprint MOr0 (originGenCtx g_c) K₀Or0 m → CFootprint M_c g_c K₀ m := by
    intro m hf
    induction hf with
    | ofKey hk => exact hk.1
    | ofSpelling hs =>
      obtain ⟨sp, hsp, hres⟩ := hs
      dsimp only [originGenCtx] at hres
      split at hres
      · exact .ofSpelling ⟨sp, hsp, hres⟩
      · cases hres
    | step _ he ih => exact .step ih (hEdgeToC he)
  refine
    { declSound := ?_
      resolveSafe := fun m occ hres => by
        simp only [withTerms, LOr0, BOr0, restrictTable] at hres
        split at hres
        · assumption
        · cases hres
      resolvesSafeFoot := fun m d hf hdm hsafe => by
        obtain ⟨occ, hresL⟩ := hAg_c.resolvesSafeFoot m d (hFootToC hf) (hMC_of_safe₀ hdm hsafe) hsafe
        dsimp only [withTerms] at hresL
        exact ⟨occ, by simp [withTerms, LOr0, BOr0, restrictTable, show safeAt m from ⟨d, hdm, hsafe⟩, hresL]⟩
      spellingsAgree := ?_
      knownMatch := ?_
      nodesAgree := fun _ _ h => h
      nodesAgreeInv := fun _ _ h => h
      ctorCoordKind := fun m d occ _ η sSort c hdm hres hco => by
        simp only [withTerms, LOr0, BOr0, restrictTable] at hres hco
        split at hres
        · rename_i hsm
          obtain ⟨d', hdm', hsafe'⟩ := hsm
          rw [hdm] at hdm'; cases hdm'
          exact hAg_c.ctorCoordKind m d occ η sSort c (hMC_of_safe₀ hdm hsafe') hres hco
        · cases hres
      srcLevelsAgree := fun _ _ h => h
      levelsAgree := fun l u h => by
        unfold MOr0 Layered.Check.maskWorld natFreeWorld at h
        dsimp only at h
        split at h
        · rename_i hex; cases h
          exact Layered.Check.rawUnivEval_of_lvlEval_eq (fun _ => rfl) hex.choose_spec
        · cases h
      reservedBuiltins := ?_
      nativeSound := fun _ _ _ _ _ _ _ _ _ hauth => by
        simp only [MOr0, Layered.Check.maskWorld, natFreeWorld] at hauth
      propProjMotiveOK := hAg_c.propProjMotiveOK }
  -- declSound
  · intro m d occ hdm hres
    simp only [withTerms, LOr0, BOr0, restrictTable] at hres
    split at hres
    · rename_i hsm
      obtain ⟨d', hdm', hsafe⟩ := hsm
      rw [hdm] at hdm'; cases hdm'
      obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
      have hMC := hMC_of_safe₀ hdm hsafe
      obtain ⟨rc, hnd, ty₀, u, hco, htyDen, htyProj, htyTyped, hhead, hdef, hind, hctor, hrec, hquot⟩ :=
        hAg_c.declSound m (declInfoOf raw) occ hMC hres
      have hrootTransport : ∀ {root : U32} (hr : RetainedRoot raw root),
          (∀ e, Layered.Check.NodeBelow (termCell t₀.scope) root e →
            termCell t₀.scope e.val = termCell t_c.scope e.val) ∧
          (∀ e nd l₀ l, Layered.Check.NodeBelow (termCell t₀.scope) root e →
            termCell t₀.scope e.val = some nd → l₀ ∈ nodeLevels nd →
            LevelBelow (arenaCell t₀.u.levels) l₀ l →
            arenaCell t₀.u.levels l.val = arenaCell t_c.u.levels l.val) ∧
          (∀ e c occC, Layered.Check.NodeBelow (termCell t₀.scope) root e →
            ((∃ us, termCell t₀.scope e.val = some (.Const c us)) ∨
             (∃ idx s, termCell t₀.scope e.val = some (.Proj c idx s))) →
            L.B.resolve c = some occC → safeAt c) ∧
          (∀ e k, Layered.Check.NodeBelow (termCell t₀.scope) root e →
            termCell t₀.scope e.val = some (.Nat k) →
            ∀ nm ∈ Layered.Check.natLitNames,
              (∃ occN, L.B.support nm = some occN) → kept nm) ∧
          (∀ e s, Layered.Check.NodeBelow (termCell t₀.scope) root e →
            termCell t₀.scope e.val = some (.Str s) →
            ∀ nm ∈ Layered.Check.strLitNames,
              (∃ occS, L.B.support nm = some occS) → kept nm) := by
        intro root hr
        refine ⟨fun e hb => (receiptSim_node_eq hs₀ he₀ hsim hlook hr e hb).2.symm,
          fun e nd l₀ l hb hndE hl₀Mem hlb => ?_,
          fun e c occC hb hc hresC => ?_,
          fun e k hb hndE nm hnm ⟨occN, hsupN⟩ =>
            hkept_of_spelled (Layered.Session.natLit_strLit nm hnm)
              (hcl₀.nat m raw hlook root (retainedRoot_mem_declRoots hr) e k hb hndE nm hnm)
              occN hsupN,
          fun e s hb hndE nm hnm ⟨occS, hsupS⟩ =>
            hkept_of_spelled hnm
              (hcl₀.str m raw hlook root (retainedRoot_mem_declRoots hr) e s hb hndE nm hnm)
              occS hsupS⟩
        · have hl₀Lt : l₀.val < arenaLen t₀.u.levels := by
            have hlin := hs₀.terms.levelsIn e.val nd hndE
            cases nd <;> simp [nodeLevels, Layered.Terms.NodeLevelsOK] at hl₀Mem hlin
            · subst hl₀Mem; exact hlin
            · exact hlin l₀ hl₀Mem
          exact (receiptSim_level_eq_of_lt hl₀ hl₀Lt
            (fun l' uv' hlb' huv' => (hsim.levels m raw hlook).1 root hr e nd l₀ l' uv' hb hndE hl₀Mem hlb' huv')
            l hlb).2.symm
        · rcases hc with ⟨us, hndE⟩ | ⟨idx, s, hndE⟩
          · have hcr := constReach_of_nodeBelow (c := c) hb hndE (by simp [Layered.Check.nodeConsts])
            obtain ⟨dC, hlookC⟩ := hcl₀.consts m raw hlook root (retainedRoot_mem_declRoots hr) c hcr
            exact hsafeAt_of_resolve hlookC hresC
          · have hcr := constReach_of_nodeBelow (c := c) hb hndE (by simp [Layered.Check.nodeConsts])
            obtain ⟨dC, hlookC⟩ := hcl₀.consts m raw hlook root (retainedRoot_mem_declRoots hr) c hcr
            exact hsafeAt_of_resolve hlookC hresC
      have hdenTransport : ∀ {root : U32} (hr : RetainedRoot raw root) {t : Expr L.ζ raw.params.val.length 0},
          ExprDenotes L.E .all L.B (termCell t_c.scope) (arenaCell t_c.u.levels)
            raw.params.val hnd .nil (fun _ => none) root t →
          ExprDenotes L.E .all BOr0 (termCell t₀.scope) (arenaCell t₀.u.levels)
            raw.params.val hnd .nil (fun _ => none) root t := by
        intro root hr t hdT
        obtain ⟨hN, hL, hR, _, hStr⟩ := hrootTransport hr
        have hNatK : ∀ e k, Layered.Check.NodeBelow (termCell t₀.scope) root e →
            termCell t₀.scope e.val = some (.Nat k) → ∀ nm ∈ Layered.Check.natLitNames, kept nm := by
          intro _ _ _ _ nm hnm
          rcases (show nm = `Nat ∨ nm = `Nat.zero ∨ nm = `Nat.succ by simpa [Layered.Check.natLitNames] using hnm) with
            rfl | rfl | rfl
          · exact ⟨by decide, nat₀, hAg_c.knownMatch.nat.symm.trans (hknExt.nat nat₀ hnat₀), hsafeNat⟩
          · exact hkeptZero
          · exact hkeptSucc
        exact exprDenotes_restrict hN hL hR hNatK hStr .root hdT
      have hprojTransport : ∀ {root : U32} (hr : RetainedRoot raw root) {t : Expr L.ζ raw.params.val.length 0},
          ExprProjTeleOK L.E L.B (termCell t_c.scope) root t →
          ExprProjTeleOK L.E BOr0 (termCell t₀.scope) root t := by
        intro root hr t hpT
        obtain ⟨hN, _, hR, _, _⟩ := hrootTransport hr
        exact exprProjTeleOK_restrict (kept := kept) hN (fun e c occC hb hpr hrC => hR e c occC hb (.inr hpr) hrC) .root hpT
      simp only [withTerms, hLsrc] at htyDen htyProj
      refine ⟨rc, hnd, ty₀, u, hco, hdenTransport (.inl rfl) htyDen, hprojTransport (.inl rfl) htyProj,
        htyTyped, hhead, ?_, ?_, ?_, ?_, hquot⟩
      -- def
      · intro val hints hkind hsf
        obtain ⟨v₀, hvDen, hvProj, hvTy, hvEq⟩ := hdef val hints hkind hsf
        simp only [withTerms, hLsrc] at hvDen hvProj
        have hr : RetainedRoot raw val := .inr (.inl ⟨val, hints, hkind, hsf, rfl⟩)
        exact ⟨v₀, hdenTransport hr hvDen, hprojTransport hr hvProj, hvTy, hvEq⟩
      -- ind
      · intro np ni ctors rec refl nst all res idx hkind
        obtain ⟨ι, η, sSort, dec, hrc, hdec, hnp, hni, hall, ⟨hctLen, hct⟩, hrecF, hrfx, hlev, ⟨u_res, hEq, hresEv, hresDen⟩⟩ :=
          hind np ni ctors rec refl nst all res idx hkind
        dsimp only [declInfoOf] at hkind
        simp only [withTerms, hLsrc] at hresEv
        have hp : raw.«partial» = false := by
          cases h : raw.«partial» with
          | false => rfl
          | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
        have hrow₀ : rows₀ m = some raw := Result.ok_injective ((he₀.table.map m).symm.trans hlook)
        have hresLt := he₀.resLevel m raw np ni ctors rec refl nst all res idx hrow₀ hkind
        have hresEq : ∀ l, LevelBelow (arenaCell t₀.u.levels) res l →
            arenaCell t₀.u.levels l.val = arenaCell t_c.u.levels l.val := fun l hlb =>
          (receiptSim_level_eq_of_lt hl₀ hresLt
            (fun l' uv' hlb' huv' => (hsim.levels m raw hlook).2 res l' uv'
              ⟨np, ni, ctors, rec, refl, nst, all, idx, hkind, hp⟩ hlb' huv') l hlb).2.symm
        refine ⟨ι, η, sSort, dec, hrc, hdec, hnp, hni, hall, ⟨hctLen, fun j hj => ?_⟩,
          hrecF, hrfx, hlev, ⟨u_res, hEq, rawUnivEval_of_levelEq hresEq .root hresEv, hresDen⟩⟩
        obtain ⟨occC, hresC, hcoC⟩ := hct j hj
        dsimp only [withTerms] at hresC
        have hmem : ctors.val[j]'hj ∈ Layered.Check.declMeta raw := by
          simp only [Layered.Check.declMeta, hkind, List.mem_append]
          exact Or.inl (List.getElem_mem hj)
        obtain ⟨dC, hlookC⟩ := hcl₀.blockMeta m raw hlook _ hmem
        have hsafeC := hsafeAt_of_resolve hlookC hresC
        exact ⟨occC, by simp [withTerms, LOr0, BOr0, restrictTable, hsafeC, hresC], hcoC⟩
      -- ctor
      · intro ind np nf hkind
        obtain ⟨ι, η, sSort, c, occInd, hrc, hresInd, hcoInd, hnp, hnf, hwt⟩ := hctor ind np nf hkind
        dsimp only [declInfoOf] at hkind
        dsimp only [withTerms] at hresInd
        obtain ⟨dInd, hlookInd⟩ := hcl₀.blockMeta m raw hlook ind (by simp [Layered.Check.declMeta, hkind])
        have hsafeInd := hsafeAt_of_resolve hlookInd hresInd
        refine ⟨ι, η, sSort, c, occInd, hrc, by simp [withTerms, LOr0, BOr0, restrictTable, hsafeInd, hresInd], hcoInd,
          hnp, hnf, fun hzero huniq hi dec hdec => ?_⟩
        obtain ⟨hEq, htele⟩ := hwt hzero huniq hi dec hdec
        refine ⟨hEq, ?_⟩
        have htele1 := Layered.Check.writtenCtorTele_table (Layered.Session.tableT BOr0) htele
        have hEqNode : ∀ e, Layered.Check.NodeBelow (termCell t₀.scope) raw.ty e →
            termCell t_c.scope e.val = termCell t₀.scope e.val :=
          fun e hb => (receiptSim_node_eq hs₀ he₀ hsim hlook (.inl rfl) e hb).2
        have hA : ∀ h, Layered.Check.SlotBelow Layered.Session.index (Layered.Session.nodesV (termCell t_c.scope)) raw.ty h →
            Layered.Session.nodesV (termCell t₀.scope) (Layered.Session.index h) =
            Layered.Session.nodesV (termCell t_c.scope) (Layered.Session.index h) := by
          intro h hsb
          simp only [Layered.Session.nodesV, Layered.Session.index,
            hEqNode h (slotBelow_to_nodeBelow_of_eq hEqNode hsb)]
        exact Layered.Check.writtenCtorTele_below hA htele1
      -- rec
      · intro np ni nm nmin rules k ind hkind
        obtain ⟨ι, η, sSort, dec, occInd, hpsLen, hrc, hdec, hresInd, hcoInd, hnp, hni, hnm', hnmin, hkProp, hrules⟩ :=
          hrec np ni nm nmin rules k ind hkind
        dsimp only [declInfoOf] at hkind
        dsimp only [withTerms] at hresInd
        have hp : raw.«partial» = false := by
          cases h : raw.«partial» with
          | false => rfl
          | true => have := hcl₀.partialShape m raw hlook h; simp [Layered.Check.plainKind, hkind] at this
        obtain ⟨dInd, hlookInd⟩ := hcl₀.blockMeta m raw hlook ind (by simp [Layered.Check.declMeta, hkind])
        have hsafeInd := hsafeAt_of_resolve hlookInd hresInd
        refine ⟨ι, η, sSort, dec, occInd, hpsLen, hrc, hdec,
          by simp [withTerms, LOr0, BOr0, restrictTable, hsafeInd, hresInd], hcoInd, hnp, hni, hnm', hnmin, hkProp, ?_⟩
        dsimp only
        intro r hrm
        obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hrhsDen, hrhsProj, hrhsTy, hrhsRed⟩ := hrules r hrm
        dsimp only [withTerms] at hresC
        simp only [withTerms, hLsrc] at hrhsDen hrhsProj
        have hmemC : r.ctor ∈ Layered.Check.declMeta raw := by
          simp only [Layered.Check.declMeta, hkind, List.mem_cons]
          exact Or.inr (List.mem_map.mpr ⟨r, hrm, rfl⟩)
        obtain ⟨dC, hlookC⟩ := hcl₀.blockMeta m raw hlook _ hmemC
        have hsafeC := hsafeAt_of_resolve hlookC hresC
        have hr : RetainedRoot raw r.rhs :=
          .inr (.inr ⟨np, ni, nm, nmin, rules, k, ind, r, hkind, hp, hrm, rfl⟩)
        exact ⟨c, occC, rhs₀, hnf, by simp [withTerms, LOr0, BOr0, restrictTable, hsafeC, hresC], hcoC,
          hdenTransport hr hrhsDen, hprojTransport hr hrhsProj, hrhsTy, hrhsRed⟩
    · cases hres
  -- spellingsAgree
  · intro sp hsp
    dsimp only [originGenCtx, withTerms, LOr0, BOr0, restrictTable]
    by_cases hkn : sp ∈ knownNameList
    · simp only [hkn, ↓reduceIte]
      by_cases hksp : kept sp
      · simp only [hksp, ↓reduceIte]
        obtain ⟨_, m, hgres, d, hdm, hsf⟩ := hksp
        rw [hgres]
        dsimp only
        have hsm : safeAt m := ⟨d, hdm, hsf⟩
        simp only [hsm, ↓reduceIte]
        rw [hdm]
        dsimp only
        have hMC := hMC_of_safe₀ hdm hsf
        have hAgSp := hAg_c.spellingsAgree sp hsp
        dsimp only [withTerms] at hAgSp
        rw [hgres] at hAgSp
        dsimp only at hAgSp
        have hMC' := hMC
        dsimp only [M_c] at hMC'
        rw [hMC'] at hAgSp
        dsimp only at hAgSp
        dsimp only [DeclInfo.Safe] at hsf
        simp only [hsf] at hAgSp ⊢
        exact hAgSp
      · simp only [hksp, ↓reduceIte]
        cases hgres : g_c.resolve sp with
        | none => exact trivial
        | some m =>
          by_cases hnoneD : MOr0.decl m = none
          · simp [hnoneD]
          · obtain ⟨d, hdm⟩ := Option.ne_none_iff_exists'.mp hnoneD
            by_cases hsf : d.unsafe_ = false ∧ d.partial_ = false
            · exact (hksp ⟨hkn, m, hgres, d, hdm, hsf⟩).elim
            · simp [hdm, hsf]
    · have hnk : ¬ kept sp := fun ⟨h, _⟩ => hkn h
      simp [hkn, hnk]
  -- knownMatch
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩ := hAg_c.knownMatch
    exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14⟩
  -- reservedBuiltins
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro m d hgres hdm hsf
      have hgresC : g_c.resolve `Nat = some m := by simpa [originGenCtx, knownNameList] using hgres
      have hkN : kept `Nat := ⟨by decide, m, hgresC, ⟨d, hdm, hsf⟩⟩
      obtain ⟨natT, hlitC, hlitN⟩ := hAg_c.reservedBuiltins.1 m d hgresC (hMC_of_safe₀ hdm hsf) hsf
      refine ⟨natT, (litC_restrict (safeAt := safeAt) hkN).trans hlitC, fun k => ?_⟩
      obtain ⟨tK, htk, htyK⟩ := hlitN k
      exact ⟨tK, (litN_restrict (safeAt := safeAt) hkeptZero hkeptSucc k).trans htk, htyK⟩
    · intro m d hgres hdm hsf
      have hgresC : g_c.resolve `Nat.zero = some m := by simpa [originGenCtx, knownNameList] using hgres
      have hkZ : kept `Nat.zero := ⟨by decide, m, hgresC, ⟨d, hdm, hsf⟩⟩
      obtain ⟨tZ, htZ⟩ := hAg_c.reservedBuiltins.2.1 m d hgresC (hMC_of_safe₀ hdm hsf) hsf
      exact ⟨tZ, (litC_restrict (safeAt := safeAt) hkZ).trans htZ⟩
    · intro m d hgres hdm hsf
      have hgresC : g_c.resolve `Nat.succ = some m := by simpa [originGenCtx, knownNameList] using hgres
      have hkS : kept `Nat.succ := ⟨by decide, m, hgresC, ⟨d, hdm, hsf⟩⟩
      obtain ⟨tS, htS⟩ := hAg_c.reservedBuiltins.2.2.1 m d hgresC (hMC_of_safe₀ hdm hsf) hsf
      exact ⟨tS, (litC_restrict (safeAt := safeAt) hkS).trans htS⟩
    · intro m d hgres
      simp [originGenCtx, knownNameList] at hgres

private theorem nativeMatch_verifiedClosed_aux {t₀ : term.Terms} {ev₀ : env.Environment}
    {ctx₀ : synthetic.Context} {n : U32}
    (hnm : Layered.Check.NativeMatch t₀ ev₀ ctx₀ n) :
    ∀ {t_c : term.Terms} {ev_c : env.Environment} {ctx_c : synthetic.Context}
      {kn_c : nbe.Known} {g_c : GenContextC} {K₀ : U32 → Prop} {S_drop : U32 → Bool}
      {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
      {op : native.Op} {hOp : Expr L.ζ 0 0},
      ReceiptSim t₀ ev₀ ctx₀ t_c ev_c ctx_c →
      VerifyPhysOK t_c ev_c ctx_c kn_c →
      nbe.Known.new ev_c ctx_c = Result.ok kn_c →
      (∀ sp ∈ Layered.Check.strLitNames, ∀ m₁ m₂,
        NameKeyDenotes (arenaCell ev_c.name_keys) m₁ sp → g_c.resolve sp = some m₂ → m₁ = m₂) →
      L.ps = List.nil → L.unsafe_ = false → L.srcLevels = arenaCell t_c.u.levels →
      Layered.Check.WorldSubClosed
        (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop)
        (natFreeWorld t_c ev_c kn_c) S_drop →
      Layered.Check.KnownClean (natFreeWorld t_c ev_c kn_c) S_drop →
      S_drop n = false →
      WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ (withTerms L t_c) →
      opOfSpelling ev_c n op →
      CFootprint (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ n →
      (∀ d, (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop).decl n = some d → d.Safe) →
      DenotesHead L n 0 hOp →
      (∀ nat zero succ, kn_c.nat = some nat → kn_c.nat_zero = some zero → kn_c.nat_succ = some succ →
        CFootprint (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ nat ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ zero ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ succ ∧
        DenotesHead L nat 0 P.nat ∧ DenotesHead L zero 0 P.zero ∧
        DenotesHead L succ 0 P.succ ∧ ∀ k, litN L.E L.B k = some (P.lit k)) →
      (∀ b ff tt, native.boolean ev_c kn_c = Result.ok (some (b, ff, tt)) →
        ∃ B, Bl = some B ∧
          CFootprint (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ b ∧
          CFootprint (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ ff ∧
          CFootprint (Layered.Check.maskWorld (natFreeWorld t_c ev_c kn_c) S_drop) g_c K₀ tt ∧
          DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt) →
      VerifiedClosed P Bl (opToNatBinOp op) hOp := by
  induction hnm with
  | grow hn hl hk hm hHeads hRows _ ih =>
    intro t_c ev_c ctx_c kn_c g_c K₀ S_drop L P Bl op hOp hsim
    exact ih (receiptSim_pre_grow hsim hn hl hk hm hHeads hRows)
  | shrink hs hl henv hn hl' _ ih =>
    intro t_c ev_c ctx_c kn_c g_c K₀ S_drop L P Bl op hOp hsim
    exact ih (receiptSim_pre_shrink hsim hs hl henv hn hl')
  | @run t₀ t₀' ev₀ ctx₀ rows₀ kn₀ vs₀ vs₀' n owner used hs₀ hl₀ hi₀ he₀ hk₀ hkn₀ hres₀ hcl₀ hvs₀ hrun₀ ihvs =>
    intro t_c ev_c ctx_c kn_c g_c K₀ S_drop L P Bl op hOp hsim hphys_c hkn_c hkeyInj
      hLps hLsafe hLsrc hsub_c hclean_c hkept hAg_c hsp_c hfoot_c hrootSafe_c hhead_c hPeano_c hBools_c
    classical
    obtain ⟨rows_c, envOK_c⟩ := hphys_c.envOK
    let WOr0 := natFreeWorld t₀ ev₀ kn_c
    let MOr0 := Layered.Check.maskWorld WOr0 S_drop
    let W_c := natFreeWorld t_c ev_c kn_c
    let M_c := Layered.Check.maskWorld W_c S_drop
    have hmap₀ : DeclsMapAgree ev₀ := declsMapAgree_of_envRows he₀.table
    have hphys₀ : VerifyPhysOK t₀ ev₀ ctx₀ kn₀ :=
      ⟨hs₀, hl₀, hi₀, ⟨rows₀, he₀⟩, hk₀, hres₀, hmap₀⟩
    obtain ⟨kn₀', nat₀, zero₀, succ₀, hkn₀', hnat₀, hzero₀, hsucc₀⟩ :=
      Layered.Check.nativeVerify_knownNatP he₀.nameMapFlat hrun₀.legal hrun₀.returns
    have hkn₀Eq : kn₀' = kn₀ := Result.ok_injective (hkn₀'.symm.trans hkn₀)
    subst kn₀'
    have hknExt : KnownExtends kn₀ kn_c :=
      knownExtends_of_headsKept hres₀ hsim.heads hphys_c.knownRes ⟨succ₀, hsucc₀⟩
    have hEdgeToC : ∀ {m k}, CRowEdge MOr0 m k → CRowEdge M_c m k :=
      fun he => origin_crowEdge_to_consumer hs₀ he₀ hcl₀ envOK_c hsim he
    have hsubOr0 : Layered.Check.WorldSubClosed MOr0 WOr0 S_drop :=
      origin_worldSubClosed hs₀ he₀ hcl₀ envOK_c hsim hsub_c
    have hcleanOr0 : Layered.Check.KnownClean MOr0 S_drop :=
      knownClean_of_known_eq (maskWorld_natFreeWorld_known t₀ ev₀ kn_c S_drop) hclean_c
    let safeAt : U32 → Prop := fun m => ∃ d, MOr0.decl m = some d ∧ d.Safe
    let kept : Lean.Name → Prop := fun sp => sp ∈ knownNameList ∧ ∃ m, g_c.resolve sp = some m ∧ safeAt m
    let gOr0 : GenContextC := originGenCtx g_c
    let BOr0 := restrictTable L.B safeAt kept
    let LOr0 : LogicalWorld := { L with B := BOr0, srcLevels := arenaCell t₀.u.levels }
    let K₀Or0 : U32 → Prop := fun m => CFootprint M_c g_c K₀ m ∧ safeAt m
    have hMC_of_safe₀ : ∀ {m d}, MOr0.decl m = some d → d.Safe → M_c.decl m = some d := by
      intro m d hdm hsafe
      obtain ⟨hsd, raw, hlook, rfl⟩ := lookup_of_maskWorld_decl he₀ hdm
      exact maskWorld_decl_of_lookup envOK_c hsd (hsim.rows.safe hlook hsafe)
    have hsafe₀_of_lookup_and_C : ∀ {m raw dC}, lookupDeclInMap ev₀.decls m = .ok (some raw) →
        M_c.decl m = some dC → dC.Safe → MOr0.decl m = some (declInfoOf raw) ∧ (declInfoOf raw).Safe := by
      intro m raw dC hlook₀ hMC hsC
      obtain ⟨hsd, rawC, hlookC, rfl⟩ := lookup_of_maskWorld_decl envOK_c hMC
      obtain ⟨rawC', hlookC', hk⟩ := hsim.rows m raw hlook₀
      have heq : rawC' = rawC := Option.some.inj (Result.ok_injective (hlookC'.symm.trans hlookC))
      subst heq
      have hsafe₀ : Layered.Check.declSafe raw := by
        by_contra hns
        exact (hk.2 hns).1 hsC
      exact ⟨maskWorld_decl_of_lookup he₀ hsd hlook₀, hsafe₀⟩
    have hsafeAt_of_resolve : ∀ {m raw occ}, lookupDeclInMap ev₀.decls m = .ok (some raw) →
        L.B.resolve m = some occ → safeAt m := by
      intro m raw occ hlook₀ hresL
      obtain ⟨dC, hMC, hsC⟩ := hAg_c.resolveSafe m occ hresL
      exact ⟨declInfoOf raw, hsafe₀_of_lookup_and_C hlook₀ hMC hsC⟩
    have hnm₀ : Layered.Check.NativeMatch t₀ ev₀ ctx₀ n :=
      .run hs₀ hl₀ hi₀ he₀ hk₀ hkn₀ hres₀ hcl₀ hvs₀ hrun₀
    have hnatRes₀ := hnm₀.natReservedOK he₀ hres₀.knownOK
    have hsafeZero : safeAt zero₀ := by
      obtain ⟨_, dz, hdz, _⟩ := hnatRes₀.1 zero₀ hzero₀
      obtain ⟨dZ, hgetZ⟩ : ∃ d : env.Decl, ev₀.get_opt zero₀ = .ok (some d) := by
        unfold Layered.Check.staticWorld at hdz; dsimp only at hdz
        split at hdz
        · rename_i hex; exact hex
        · cases hdz
      have hrowZ : ∃ raw, lookupDeclInMap ev₀.decls zero₀ = .ok (some raw) := by
        rw [Layered.Check.env_get_opt_rows he₀.table] at hgetZ
        cases h : rows₀ zero₀ with
        | none => rw [h] at hgetZ; cases Result.ok_injective hgetZ
        | some raw => exact ⟨raw, by rw [he₀.table.map zero₀, h]⟩
      obtain ⟨raw, hlook⟩ := hrowZ
      obtain ⟨_, _, _, _, hZhead, _, _⟩ :=
        hPeano_c nat₀ zero₀ succ₀ (hknExt.nat nat₀ hnat₀) (hknExt.nat_zero zero₀ hzero₀)
          (hknExt.nat_succ.trans hsucc₀)
      obtain ⟨occZ, _, hresZ, _, _⟩ := hZhead
      exact hsafeAt_of_resolve hlook hresZ
    have hsafeSucc : safeAt succ₀ := by
      obtain ⟨_, ds, hds, _⟩ := hnatRes₀.2 succ₀ hsucc₀
      obtain ⟨dS, hgetS⟩ : ∃ d : env.Decl, ev₀.get_opt succ₀ = .ok (some d) := by
        unfold Layered.Check.staticWorld at hds; dsimp only at hds
        split at hds
        · rename_i hex; exact hex
        · cases hds
      have hrowS : ∃ raw, lookupDeclInMap ev₀.decls succ₀ = .ok (some raw) := by
        rw [Layered.Check.env_get_opt_rows he₀.table] at hgetS
        cases h : rows₀ succ₀ with
        | none => rw [h] at hgetS; cases Result.ok_injective hgetS
        | some raw => exact ⟨raw, by rw [he₀.table.map succ₀, h]⟩
      obtain ⟨raw, hlook⟩ := hrowS
      obtain ⟨_, _, _, _, _, hShead, _⟩ :=
        hPeano_c nat₀ zero₀ succ₀ (hknExt.nat nat₀ hnat₀) (hknExt.nat_zero zero₀ hzero₀)
          (hknExt.nat_succ.trans hsucc₀)
      obtain ⟨occS, _, hresS, _, _⟩ := hShead
      exact hsafeAt_of_resolve hlook hresS
    have hsafeNat : safeAt nat₀ := by
      obtain ⟨nat₁, rawN, hresN1, hlookN⟩ := hnm₀.natDecl
      have hresN0 := hres₀ 0 (toStr "Nat") (some nat₀) rfl (by simp [Layered.Check.knownOptions, hnat₀])
      have hnatEq : nat₁ = nat₀ := Option.some.inj (Result.ok_injective (hresN1.symm.trans hresN0))
      subst hnatEq
      obtain ⟨_, _, _, hNhead, _, _, _⟩ :=
        hPeano_c nat₁ zero₀ succ₀ (hknExt.nat nat₁ hnat₀) (hknExt.nat_zero zero₀ hzero₀)
          (hknExt.nat_succ.trans hsucc₀)
      obtain ⟨occN, _, hresN, _, _⟩ := hNhead
      exact hsafeAt_of_resolve hlookN hresN
    have hkeptZero : kept `Nat.zero :=
      ⟨by decide, zero₀, hAg_c.knownMatch.nat_zero.symm.trans (hknExt.nat_zero zero₀ hzero₀), hsafeZero⟩
    have hkeptSucc : kept `Nat.succ :=
      ⟨by decide, succ₀, hAg_c.knownMatch.nat_succ.symm.trans (hknExt.nat_succ.trans hsucc₀), hsafeSucc⟩
    have hFootToC : ∀ {m}, CFootprint MOr0 gOr0 K₀Or0 m → CFootprint M_c g_c K₀ m := by
      intro m hf
      induction hf with
      | ofKey hk => exact hk.1
      | ofSpelling hs =>
        obtain ⟨sp, hsp, hres⟩ := hs
        dsimp only [gOr0, originGenCtx] at hres
        split at hres
        · exact .ofSpelling ⟨sp, hsp, hres⟩
        · cases hres
      | step _ he ih => exact .step ih (hEdgeToC he)
    have hAgOr0 : WorldAgreesC MOr0 gOr0 K₀Or0 (withTerms LOr0 t₀) :=
      origin_worldAgreesC hs₀ hl₀ he₀ hcl₀ envOK_c hsim hkeyInj hLsrc hAg_c hEdgeToC
        hnat₀ hknExt hsafeNat hkeptZero hkeptSucc
    have hM_of_lookup₀ : ∀ {m raw}, S_drop m = false → lookupDeclInMap ev₀.decls m = .ok (some raw) →
        MOr0.decl m = some (declInfoOf raw) := fun hsd hlook => maskWorld_decl_of_lookup he₀ hsd hlook
    -- 7. Origin spelling, root safety, footprint, head, Peano, Bools, and incoming cache invariant
    have hspOr0 : opOfSpelling ev₀ n op := by
      obtain ⟨spelling, text, readOp, _, _, _, _, _, spellRun, deref, recognized, _, _, _, _, _⟩ :=
        Layered.Check.nativeVerify_dependencies_startP hrun₀.legal hrun₀.returns
      have hsp0 := native_spelling_srcP hk₀ hrun₀.legal spellRun
      have htextEq : text = toStr spelling :=
        op_of_strOfString_eq_toStr deref recognized
      have hsp0C := native_spelling_mono hsim.nameKeys hsp0
      have hopEq : readOp = op := opOfSpelling_unique ⟨spelling, hsp0C, htextEq ▸ recognized⟩ hsp_c
      subst hopEq
      exact ⟨spelling, hsp0, htextEq ▸ recognized⟩
    obtain ⟨rawRoot, hlookRoot, _, hsafeRoot⟩ := hrun₀.queryRow he₀
    have hsafeAtRoot : safeAt n := ⟨declInfoOf rawRoot, hM_of_lookup₀ hkept hlookRoot, hsafeRoot⟩
    have hfootOr0 : CFootprint MOr0 gOr0 K₀Or0 n := .ofKey ⟨hfoot_c, hsafeAtRoot⟩
    have hrootSafeOr0 : ∀ d, MOr0.decl n = some d → d.Safe := fun d hd => by
      rw [hM_of_lookup₀ hkept hlookRoot] at hd; cases hd; exact hsafeRoot
    have hdenHeadMove : ∀ {m k hM}, safeAt m → DenotesHead L m k hM → DenotesHead LOr0 m k hM := by
      intro m k hM hsm ⟨occ, rc, hres, hco, hden⟩
      exact ⟨occ, rc, by simp [LOr0, BOr0, restrictTable, hsm, hres], hco, hden⟩
    have hheadOr0 : DenotesHead LOr0 n 0 hOp := hdenHeadMove hsafeAtRoot hhead_c
    have hPeanoOr0 : ∀ nat zero succ, kn₀.nat = some nat → kn₀.nat_zero = some zero →
        kn₀.nat_succ = some succ →
        CFootprint MOr0 gOr0 K₀Or0 nat ∧ CFootprint MOr0 gOr0 K₀Or0 zero ∧ CFootprint MOr0 gOr0 K₀Or0 succ ∧
        DenotesHead LOr0 nat 0 P.nat ∧ DenotesHead LOr0 zero 0 P.zero ∧
        DenotesHead LOr0 succ 0 P.succ ∧ ∀ k, litN LOr0.E LOr0.B k = some (P.lit k) := by
      intro nat zero succ hn hz hs
      have hnatEq : nat = nat₀ := Option.some.inj (hn.symm.trans hnat₀)
      have hzeroEq : zero = zero₀ := Option.some.inj (hz.symm.trans hzero₀)
      have hsuccEq : succ = succ₀ := Option.some.inj (hs.symm.trans hsucc₀)
      subst hnatEq hzeroEq hsuccEq
      obtain ⟨hfN, hfZ, hfS, hdN, hdZ, hdS, hlit⟩ :=
        hPeano_c nat zero succ (hknExt.nat nat hn) (hknExt.nat_zero zero hz) (hknExt.nat_succ.trans hs)
      exact ⟨.ofKey ⟨hfN, hsafeNat⟩, .ofKey ⟨hfZ, hsafeZero⟩, .ofKey ⟨hfS, hsafeSucc⟩,
        hdenHeadMove hsafeNat hdN, hdenHeadMove hsafeZero hdZ, hdenHeadMove hsafeSucc hdS,
        fun k => (litN_restrict (safeAt := safeAt) hkeptZero hkeptSucc k).trans (hlit k)⟩
    have hBoolsOr0 : ∀ b ff tt, native.boolean ev₀ kn₀ = Result.ok (some (b, ff, tt)) →
        ∃ B, Bl = some B ∧
          CFootprint MOr0 gOr0 K₀Or0 b ∧ CFootprint MOr0 gOr0 K₀Or0 ff ∧ CFootprint MOr0 gOr0 K₀Or0 tt ∧
          DenotesHead LOr0 b 0 B.bool ∧ DenotesHead LOr0 ff 0 B.ff ∧ DenotesHead LOr0 tt 0 B.tt := by
      intro b ff tt hbool₀
      have hrowsC_get : ∀ m d, lookupDeclInMap ev_c.decls m = .ok (some d) → env.Environment.get ev_c m = .ok (.Ok d) := by
        intro m d hl; rw [Layered.Check.env_get_rows envOK_c.table]; exact Result.ok_injective ((envOK_c.table.map m).symm.trans hl)
      have hget_look₀ : ∀ m d, env.Environment.get ev₀ m = .ok (.Ok d) → lookupDeclInMap ev₀.decls m = .ok (some d) := by
        intro m d hg; rw [Layered.Check.env_get_rows he₀.table] at hg
        rw [he₀.table.map m, hg]
      obtain ⟨hboolC, ⟨dT, npT, nfT, hlookT, hdkT⟩, ⟨dF, npF, nfF, hlookF, hdkF⟩⟩ :=
        boolean_mono_receipt hmap₀ hphys_c.declsMap hrowsC_get hget_look₀
          hcl₀.partialShape hsim.rows hknExt hbool₀
      obtain ⟨B, hBl, hfB, hfF, hfT, hdB, hdF, hdT⟩ := hBools_c b ff tt hboolC
      obtain ⟨dB, hlookB⟩ := hcl₀.blockMeta tt dT hlookT b (by simp [Layered.Check.declMeta, hdkT])
      have ⟨occB, _, hresB, _, _⟩ := hdB
      have ⟨occF, _, hresF, _, _⟩ := hdF
      have ⟨occT, _, hresT, _, _⟩ := hdT
      have hsafeB : safeAt b := hsafeAt_of_resolve hlookB hresB
      have hsafeF : safeAt ff := hsafeAt_of_resolve hlookF hresF
      have hsafeT : safeAt tt := hsafeAt_of_resolve hlookT hresT
      exact ⟨B, hBl, .ofKey ⟨hfB, hsafeB⟩, .ofKey ⟨hfF, hsafeF⟩, .ofKey ⟨hfT, hsafeT⟩,
        hdenHeadMove hsafeB hdB, hdenHeadMove hsafeF hdF, hdenHeadMove hsafeT hdT⟩
    have hvsOr0 : ∀ (m : U32) (opM : native.Op),
        (m, true) ∈ vs₀.contents.entries → opOfSpelling ev₀ m opM → S_drop m = false →
        CFootprint MOr0 gOr0 K₀Or0 m →
        ∃ hM : Expr LOr0.ζ 0 0, DenotesHead LOr0 m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM := by
      intro m opM hmem hspM hkM hfM
      have hnmM := hvs₀ m hmem
      obtain ⟨rawM, hlookM, hparamsM, hsafeM⟩ := hnmM.queryRow
      have hdmM := hM_of_lookup₀ hkM hlookM
      have hsmM : safeAt m := ⟨declInfoOf rawM, hdmM, hsafeM⟩
      obtain ⟨hM, hhMOr0⟩ := denotesHead_of_safe_row hAgOr0 hfM hdmM hsafeM (by simp [declInfoOf, hparamsM])
      have hhMC : DenotesHead L m 0 hM := by
        obtain ⟨occ, rc, hres, hco, hden⟩ := hhMOr0
        simp only [LOr0, BOr0, restrictTable, hsmM, ↓reduceIte] at hres
        exact ⟨occ, rc, hres, hco, hden⟩
      have hspMC : opOfSpelling ev_c m opM := by
        obtain ⟨s, hs, ho⟩ := hspM
        exact ⟨s, native_spelling_mono hsim.nameKeys hs, ho⟩
      have hrootSafeM : ∀ d, M_c.decl m = some d → d.Safe := fun d hd => by
        rw [hMC_of_safe₀ hdmM hsafeM] at hd; cases hd; exact hsafeM
      have hvM := ihvs m hmem hsim hphys_c hkn_c hkeyInj hLps hLsafe hLsrc hsub_c hclean_c
        hkM hAg_c hspMC (hFootToC hfM) hrootSafeM hhMC hPeano_c hBools_c
      exact ⟨hM, hhMOr0, hvM⟩
    exact (native_verify_verifiedClosed (L := LOr0) (P := P) (Bl := Bl)
      hrun₀ hphys₀ hkn₀ hknExt hLps hLsafe rfl hsubOr0 hcleanOr0 hkept hAgOr0 hspOr0 hfootOr0 hrootSafeOr0
      hheadOr0 hPeanoOr0 hBoolsOr0 hvsOr0).1

/-- End-to-end induction over `Layered.Check.NativeMatch` (`.run`, `.grow`, `.shrink`):
interprets any `NativeMatch t ev ctx n` receipt at the caller's current `LogicalWorld` `L`
(`L.ps = []`, `L.unsafe_ = false`) under a closed mask `S_drop`, yielding
`Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp`.
Discharges the verifier counter bound internally (`0 + 338 < 2 ^ 32`) and uses `hkeyInj`
on `Layered.Check.strLitNames` to match origin literal-support rows with consumer resolutions. -/
theorem nativeMatch_verifiedClosed {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {g : GenContextC} {K₀ : U32 → Prop}
    {S_drop : U32 → Bool}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {n : U32} {op : native.Op} {hOp : Expr L.ζ 0 0}
    (hnm : Layered.Check.NativeMatch t ev ctx n)
    (hphys : VerifyPhysOK t ev ctx kn)
    (hkn : nbe.Known.new ev ctx = Result.ok kn)
    (hkeyInj : ∀ sp ∈ Layered.Check.strLitNames, ∀ m₁ m₂,
      NameKeyDenotes (arenaCell ev.name_keys) m₁ sp → g.resolve sp = some m₂ → m₁ = m₂)
    (hLps : L.ps = List.nil) (hLsafe : L.unsafe_ = false)
    (hLsrc : L.srcLevels = arenaCell t.u.levels)
    (hsub : Layered.Check.WorldSubClosed
      (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) (natFreeWorld t ev kn) S_drop)
    (hclean : Layered.Check.KnownClean (natFreeWorld t ev kn) S_drop)
    (hkept : S_drop n = false)
    (hLagrees : WorldAgreesC (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ (withTerms L t))
    (hsp : opOfSpelling ev n op)
    (hfoot : CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ n)
    (hrootSafe : ∀ d, (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop).decl n = some d → d.Safe)
    (hhead : DenotesHead L n 0 hOp)
    (hPeano : ∀ nat zero succ, kn.nat = some nat → kn.nat_zero = some zero →
      kn.nat_succ = some succ →
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ nat ∧
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ zero ∧
      CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ succ ∧
      DenotesHead L nat 0 P.nat ∧ DenotesHead L zero 0 P.zero ∧
      DenotesHead L succ 0 P.succ ∧ ∀ k, litN L.E L.B k = some (P.lit k))
    (hBools : ∀ b ff tt, native.boolean ev kn = Result.ok (some (b, ff, tt)) →
      ∃ B, Bl = some B ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ b ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ ff ∧
        CFootprint (Layered.Check.maskWorld (natFreeWorld t ev kn) S_drop) g K₀ tt ∧
        DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt) :
    VerifiedClosed P Bl (opToNatBinOp op) hOp :=
  nativeMatch_verifiedClosed_aux hnm (receiptSim_refl t ev ctx) hphys hkn hkeyInj
    hLps hLsafe hLsrc hsub hclean hkept hLagrees hsp hfoot hrootSafe hhead hPeano hBools

/-- Headline `WorldAgreesC.nativeSound` discharge from `Model.Native.VerifiedClosed`:
turns `VerifiedClosed` for every authorized `native.Op` definition in `W` into the exact
`WorldAgreesC.nativeSound` obligation via `Model.Native.verified_of_closed` and
`Model.Native.verified_eq`. -/
theorem worldAgrees_nativeSound_of_verified {W : Layered.Nbe.World} {L : LogicalWorld}
    {P : Peano L.E} {Bl : Option (Bools L.E)}
    (hLit : ∀ k : Nat, litN L.E L.B k = some (P.lit k))
    (hBoolTrue : ∀ b, W.ReservedSafe W.known.bool_true b →
      ∃ B bocc brc, Bl = some B ∧ L.B.resolve b = some bocc ∧ L.B.coord bocc = some brc ∧
        denoteCoord (ℓ := 0) L.E L.B brc List.nil = some B.tt)
    (hBoolFalse : ∀ b, W.ReservedSafe W.known.bool_false b →
      ∃ B bocc brc, Bl = some B ∧ L.B.resolve b = some bocc ∧ L.B.coord bocc = some brc ∧
        denoteCoord (ℓ := 0) L.E L.B brc List.nil = some B.ff)
    (hVer : ∀ cname op occ rc,
      W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
      L.B.resolve cname = some occ → L.B.coord occ = some rc →
      ∃ hOp : Expr L.ζ 0 0,
        denoteCoord (ℓ := 0) L.E L.B rc List.nil = some hOp ∧
        VerifiedClosed P Bl (opToNatBinOp op) hOp) :
    ∀ cname op x y r occ rc,
      W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
      NativeResult W op x y r →
      L.B.resolve cname = some occ →
      L.B.coord occ = some rc →
      ∃ (h' a' b' T r' : Expr L.ζ 0 0),
        denoteCoord L.E L.B rc List.nil = some h' ∧
        litN L.E L.B x = some a' ∧
        litN L.E L.B y = some b' ∧
        (∀ z, r = .nat z → litN L.E L.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L.B.resolve bname = some bocc ∧ L.B.coord bocc = some brc ∧
            denoteCoord L.E L.B brc List.nil = some r') ∧
        (L.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T) := by
  intro cname op x y r occ rc hcls hop hauth hres hresN hcoN
  obtain ⟨hOp, hdenOp, hvClosed⟩ := hVer cname op occ rc hcls hop hauth hresN hcoN
  have hOpEq : OpEq P Bl (opToNatBinOp op) hOp := verified_eq (verified_of_closed L.hE hvClosed)
  cases op with
  | Add | Sub | Mul | Pow | Div | Mod | Gcd | Land | Lor | Xor | ShiftLeft | ShiftRight =>
    simp only [NativeResult] at hres
    subst hres
    simp only [OpEq, opToNatBinOp, NatBinOp.natFn] at hOpEq
    exact ⟨hOp, P.lit x, P.lit y, P.nat, P.lit _, hdenOp, hLit x, hLit y,
      (fun z hz => by cases hz; exact hLit _),
      (fun _ _ h => nomatch h),
      hOpEq x y⟩
  | Beq =>
    simp only [OpEq, opToNatBinOp, NatBinOp.natFn, NatBinOp.boolFn] at hOpEq
    obtain ⟨B, hBl, hBoolEq⟩ := hOpEq
    simp only [NativeResult] at hres
    split at hres
    · rename_i heq
      rcases hres with ⟨b, hbSafe, _, _, hEq⟩
      obtain ⟨B', bocc, brc, hBl', hrb, hcb, hdb⟩ := hBoolTrue b hbSafe
      rw [hBl] at hBl'; cases hBl'
      have hdef := hBoolEq x y
      simp only [heq, Bools.lit, ↓reduceIte] at hdef
      exact ⟨hOp, P.lit x, P.lit y, B.bool, B.tt, hdenOp, hLit x, hLit y,
        (fun _ h => by rw [h] at hEq; cases hEq),
        (fun bname cls h => by rw [h] at hEq; cases hEq; exact ⟨bocc, brc, hrb, hcb, hdb⟩),
        hdef⟩
    · rename_i hne
      rcases hres with ⟨b, hbSafe, _, _, hEq⟩
      obtain ⟨B', bocc, brc, hBl', hrb, hcb, hdb⟩ := hBoolFalse b hbSafe
      rw [hBl] at hBl'; cases hBl'
      have hheq : (x == y) = false := Bool.eq_false_iff.mpr hne
      have hdef := hBoolEq x y
      simp only [hheq, Bools.lit, Bool.false_eq_true, ↓reduceIte] at hdef
      exact ⟨hOp, P.lit x, P.lit y, B.bool, B.ff, hdenOp, hLit x, hLit y,
        (fun _ h => by rw [h] at hEq; cases hEq),
        (fun bname cls h => by rw [h] at hEq; cases hEq; exact ⟨bocc, brc, hrb, hcb, hdb⟩),
        hdef⟩
  | Ble =>
    simp only [OpEq, opToNatBinOp, NatBinOp.natFn, NatBinOp.boolFn] at hOpEq
    obtain ⟨B, hBl, hBoolEq⟩ := hOpEq
    simp only [NativeResult] at hres
    split at hres
    · rename_i hle
      rcases hres with ⟨b, hbSafe, _, _, hEq⟩
      obtain ⟨B', bocc, brc, hBl', hrb, hcb, hdb⟩ := hBoolTrue b hbSafe
      rw [hBl] at hBl'; cases hBl'
      have hhle : decide (x ≤ y) = true := decide_eq_true hle
      have hdef := hBoolEq x y
      simp only [hhle, Bools.lit, ↓reduceIte] at hdef
      exact ⟨hOp, P.lit x, P.lit y, B.bool, B.tt, hdenOp, hLit x, hLit y,
        (fun _ h => by rw [h] at hEq; cases hEq),
        (fun bname cls h => by rw [h] at hEq; cases hEq; exact ⟨bocc, brc, hrb, hcb, hdb⟩),
        hdef⟩
    · rename_i hgt
      rcases hres with ⟨b, hbSafe, _, _, hEq⟩
      obtain ⟨B', bocc, brc, hBl', hrb, hcb, hdb⟩ := hBoolFalse b hbSafe
      rw [hBl] at hBl'; cases hBl'
      have hhle : decide (x ≤ y) = false := decide_eq_false hgt
      have hdef := hBoolEq x y
      simp only [hhle, Bools.lit, Bool.false_eq_true, ↓reduceIte] at hdef
      exact ⟨hOp, P.lit x, P.lit y, B.bool, B.ff, hdenOp, hLit x, hLit y,
        (fun _ h => by rw [h] at hEq; cases hEq),
        (fun bname cls h => by rw [h] at hEq; cases hEq; exact ⟨bocc, brc, hrb, hcb, hdb⟩),
        hdef⟩

end Layered.Stateful.Native
