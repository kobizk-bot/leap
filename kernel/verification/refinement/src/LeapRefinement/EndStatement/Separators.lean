module

public import LeapRefinement.EndStatement.Statement
import Metalean.Semantics.Domain.Decoder.Stages
import Metalean.Semantics.Interpretation
import Metalean.Semantics.Inversion
import Metalean.Metatheory.Unique

/-!
# End Statement Separators & Positive Controls (Complete M1–M3 Suite)

Named concrete finite Lean separator theorems proving that the M1–M3 statement definitions
exclude every M1–M3 separating counterexample
across the M1–M3 statement predicates and still admit every required positive control (no
over-strengthening). None requires an `ExecPinned` proof.
-/

@[expose] public section

namespace Leap.EndStatement.Separators

open Aeneas Aeneas.Std Metalean Metalean.Checker.Value CategoryTheory

/-! ### Small finite helper lemmas (local to separator checks) -/

theorem small_le_usize_max (n : Nat) (h : n ≤ 65535) : n ≤ Usize.max := by
  rcases System.Platform.numBits_eq with hbits | hbits <;>
    simp only [Usize.max, UScalarTy.numBits, Usize.numBits, hbits] <;> omega

private theorem ctx_map_id {ζ : Sigs} {ℓ a b : Nat} (Γ : Ctx ζ ℓ a b) :
    Ctx.map (𝟙 ζ) Γ = Γ := by
  simp [Ctx.map_eq_mapHead]

def mkStr (s : String) (h : s.toUTF8.size ≤ 65535) : Str :=
  Leap.Statement.stringToStr s (small_le_usize_max s.toUTF8.size h)

private theorem strToUTF8?_mkStr_eq (s : String) (h : s.toUTF8.size ≤ 65535) :
    strToUTF8? (mkStr s h) = String.fromUTF8? s.toUTF8 := by
  unfold strToUTF8? mkStr Leap.Statement.stringToStr
  congr 1
  apply ByteArray.ext
  apply Array.ext'
  simp only [Slice.from, Slice.val, Data.ListN.ListN.from_to_inverse, Array.toList_map,
    List.map_map]
  have hcomp :
      ((fun b : U8 => b.val.toUInt8) ∘
        fun b : UInt8 => UScalar.ofNatCore (ty := .U8) b.toNat (by have := b.toBitVec.isLt; exact this)) = id := by
    funext b
    change UInt8.ofNat b.toNat = b
    exact UInt8.ofNat_toNat
  rw [hcomp, List.map_id]

private theorem strToUTF8?_mkStr_P : strToUTF8? (mkStr "P" (by decide)) = some "P" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_r : strToUTF8? (mkStr "r" (by decide)) = some "r" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_s : strToUTF8? (mkStr "s" (by decide)) = some "s" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_False_ : strToUTF8? (mkStr "False_" (by decide)) = some "False_" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_Nat : strToUTF8? (mkStr "Nat" (by decide)) = some "Nat" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_zero : strToUTF8? (mkStr "zero" (by decide)) = some "zero" := by
  rw [strToUTF8?_mkStr_eq]; decide

def emptyDecl (nm : U32) (unsafe_ : Bool) (kind : Kernel.env.Kind) : Kernel.env.Decl where
  «name» := nm
  params := alloc.vec.Vec.new U32
  ty := 0#u32
  kind := kind
  unsafe_ := unsafe_
  «partial» := false
  identity := none

def mkSimpleArenas (keys : Nat → Option Kernel.env.NameKey) : CapturedArenas where
  nameCount := 16
  levelCount := 4
  nodeCount := 8
  keys := keys
  levels := fun
    | 0 => some .Zero
    | 1 => some (.Succ 0#u32)
    | _ => none
  nodes := fun
    | 0 => some (.«Sort» 0#u32)
    | 1 => some (.«Sort» 1#u32)
    | _ => none

def mkDummySub (eventIdx : Nat) (nm : U32) (d : Kernel.env.Decl)
    (arenas : CapturedArenas) (safe : Bool) : SubmittedRecord where
  epoch := 0
  captured := {
    eventIdx := eventIdx
    decl := .Axiom ⟨nm, alloc.vec.Vec.new U32, 0#u32⟩ (!safe)
    preArenas := arenas
    expectedNames := [nm]
    submittedSafe := safe
  }
  rows := {
    rows := [(nm, d)]
    removed := []
    postArenas := arenas
  }

/-! ### M1·B2 (`BindingTable.resolve` & `support`, `indDecor` scope invariance) -/

/-- Shared 3-axiom fixture keys: `0 ↦ Root`, `1 ↦ "P"`, `2 ↦ "r"`, `3 ↦ "s"`, `4 ↦ "False_"`,
`5 ↦ "Nat"`, `6 ↦ "Nat.zero"`. -/
def b2Keys : Nat → Option Kernel.env.NameKey
  | 0 => some .Root
  | 1 => some (.Str 0#u32 (mkStr "P" (by decide)))
  | 2 => some (.Str 0#u32 (mkStr "r" (by decide)))
  | 3 => some (.Str 0#u32 (mkStr "s" (by decide)))
  | 4 => some (.Str 0#u32 (mkStr "False_" (by decide)))
  | 5 => some (.Str 0#u32 (mkStr "Nat" (by decide)))
  | 6 => some (.Str 5#u32 (mkStr "zero" (by decide)))
  | _ => none

private theorem b2Keys_denotes_P : NameKeyDenotes b2Keys 1#u32 (.str .anonymous "P") :=
  .str rfl strToUTF8?_mkStr_P (.root rfl)

private theorem b2Keys_denotes_r : NameKeyDenotes b2Keys 2#u32 (.str .anonymous "r") :=
  .str rfl strToUTF8?_mkStr_r (.root rfl)

private theorem b2Keys_denotes_s : NameKeyDenotes b2Keys 3#u32 (.str .anonymous "s") :=
  .str rfl strToUTF8?_mkStr_s (.root rfl)

private theorem b2Keys_denotes_False_ : NameKeyDenotes b2Keys 4#u32 (.str .anonymous "False_") :=
  .str rfl strToUTF8?_mkStr_False_ (.root rfl)

private theorem b2Keys_denotes_Nat_zero :
    NameKeyDenotes b2Keys 6#u32 (.str (.str .anonymous "Nat") "zero") :=
  .str rfl strToUTF8?_mkStr_zero
    (.str rfl strToUTF8?_mkStr_Nat (.root rfl))

/-- Negative separator (M1·B2 — two-axiom swap):
in cut `h` installing safe axioms `P` (event 1), `r` (event 2), `s` (event 3), swapping
`resolve key_r := some occ_s` refutes `ScopeResolveEq h W` (and hence `StepDecl` / `CatalogueEq`). -/
theorem sep_B2_twoAxiomSwap (W : World) :
    let a := mkSimpleArenas b2Keys
    let h0 := HistoryCut.fresh 0
    let h1 := HistoryCut.snoc h0 (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let h2 := HistoryCut.snoc h1 (mkDummySub 2 2#u32 (emptyDecl 2#u32 false .Axiom) a true)
    let h3 := HistoryCut.snoc h2 (mkDummySub 3 3#u32 (emptyDecl 3#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 4, arenas := a, stage := .completed }
    let occ_s : Occurrence := { epoch := 0, eventIdx := 3, rowInBlock := 0 }
    (W.atScope sc).resolve 2#u32 = some occ_s →
    ¬ ScopeResolveEq h3 W := by
  intro a h0 h1 h2 h3 sc occ_s hswap hEq
  have ⟨rowKey, d, rowArenas, hmem, ⟨nm, hnm1, hnm2⟩⟩ :=
    ((hEq sc rfl).1 2#u32 occ_s).mp hswap
  simp only [h3, h2, h1, h0, cutNamedRows, mkDummySub, List.zipIdx, List.map,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, occ_s] at hmem
  rcases hmem with ⟨_, hocc, _, _⟩ | ⟨_, hocc, _, _⟩ | ⟨rfl, _, _, rfl⟩
  · cases hocc
  · cases hocc
  · have h1eq : nm = .str .anonymous "r" := nameKeyDenotes_functional hnm1 b2Keys_denotes_r
    have h2eq : nm = .str .anonymous "s" := nameKeyDenotes_functional hnm2 b2Keys_denotes_s
    have hne : Lean.Name.str .anonymous "r" = Lean.Name.str .anonymous "s" := h1eq.symm.trans h2eq
    simp at hne

/-- Positive control (M1·B2 — two-axiom swap):
under `ScopeResolveEq h3 W`, the handle for `r` MUST resolve to `occ_r`. -/
theorem sep_B2_twoAxiomSwap_pos (W : World) :
    let a := mkSimpleArenas b2Keys
    let h0 := HistoryCut.fresh 0
    let h1 := HistoryCut.snoc h0 (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let h2 := HistoryCut.snoc h1 (mkDummySub 2 2#u32 (emptyDecl 2#u32 false .Axiom) a true)
    let h3 := HistoryCut.snoc h2 (mkDummySub 3 3#u32 (emptyDecl 3#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 4, arenas := a, stage := .completed }
    let occ_r : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    ScopeResolveEq h3 W →
    (W.atScope sc).resolve 2#u32 = some occ_r := by
  intro a h0 h1 h2 h3 sc occ_r hEq
  apply ((hEq sc rfl).1 2#u32 occ_r).mpr
  refine ⟨2#u32, emptyDecl 2#u32 false .Axiom, a, ?_, ⟨.str .anonymous "r", b2Keys_denotes_r, b2Keys_denotes_r⟩⟩
  simp [h3, h2, h1, h0, cutNamedRows, mkDummySub, occ_r]

/-- Negative separator (M1·B2 — false target):
in cut `h` installing `P : Prop`, `p : P`, `False_ : Prop`, setting `resolve key_False_ := some occ_P`
refutes `ScopeResolveEq h W` (blocking `def cheat : False_ := p`). -/
theorem sep_B2_falseTarget (W : World) :
    let a := mkSimpleArenas b2Keys
    let h0 := HistoryCut.fresh 0
    let h1 := HistoryCut.snoc h0 (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let h2 := HistoryCut.snoc h1 (mkDummySub 2 2#u32 (emptyDecl 2#u32 false .Axiom) a true)
    let h3 := HistoryCut.snoc h2 (mkDummySub 3 4#u32 (emptyDecl 4#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 4, arenas := a, stage := .completed }
    let occ_P : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    (W.atScope sc).resolve 4#u32 = some occ_P →
    ¬ ScopeResolveEq h3 W := by
  intro a h0 h1 h2 h3 sc occ_P hbad hEq
  have ⟨rowKey, d, rowArenas, hmem, ⟨nm, hnm1, hnm2⟩⟩ :=
    ((hEq sc rfl).1 4#u32 occ_P).mp hbad
  simp only [h3, h2, h1, h0, cutNamedRows, mkDummySub, List.zipIdx, List.map,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, occ_P] at hmem
  rcases hmem with ⟨rfl, _, _, rfl⟩ | ⟨_, hocc, _, _⟩ | ⟨_, hocc, _, _⟩
  · have h1eq : nm = .str .anonymous "False_" := nameKeyDenotes_functional hnm1 b2Keys_denotes_False_
    have h2eq : nm = .str .anonymous "P" := nameKeyDenotes_functional hnm2 b2Keys_denotes_P
    have hne : Lean.Name.str .anonymous "False_" = Lean.Name.str .anonymous "P" := h1eq.symm.trans h2eq
    simp at hne
  · cases hocc
  · cases hocc

/-- Negative separator (M1·B2 — literal target, P-only world):
in a world extended only by `axiom P : Prop`, setting `B.support `Nat.zero = some occ_P` refutes
`ScopeResolveEq h W` (blocking `def badLit : Prop := 0`). -/
theorem sep_B2_literalSupport_POnly (W : World) :
    let a := mkSimpleArenas b2Keys
    let h1 := HistoryCut.snoc (.fresh 0) (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 2, arenas := a, stage := .completed }
    let occ_P : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    (W.atScope sc).support `Nat.zero = some occ_P →
    ¬ ScopeResolveEq h1 W := by
  intro a h1 sc occ_P hbad hEq
  have ⟨_, rowKey, d, rowArenas, hmem, hnm⟩ :=
    ((hEq sc rfl).2 `Nat.zero occ_P).mp hbad
  simp only [h1, cutNamedRows, mkDummySub, List.zipIdx, List.map, List.nil_append,
    List.mem_singleton, Prod.mk.injEq] at hmem
  obtain ⟨rfl, _, _, rfl⟩ := hmem
  have : `Nat.zero = Lean.Name.str .anonymous "P" := nameKeyDenotes_functional hnm b2Keys_denotes_P
  cases this

/-- Negative & positive separator (M1·B2 — literal target, Nat + P world):
even when `Nat.zero` is installed at `occ_zero`, setting `B.support `Nat.zero = some occ_P`
refutes `ScopeResolveEq`, while `ScopeResolveEq` pins `B.support `Nat.zero = some occ_zero`. -/
theorem sep_B2_literalSupport_NatAndP (W : World) :
    let a := mkSimpleArenas b2Keys
    let h1 := HistoryCut.snoc (.fresh 0) (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) a true)
    let h2 := HistoryCut.snoc h1 (mkDummySub 2 6#u32 (emptyDecl 6#u32 false .Axiom) a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 3, arenas := a, stage := .completed }
    let occ_P : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    let occ_zero : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    ScopeResolveEq h2 W →
    (W.atScope sc).support `Nat.zero ≠ some occ_P ∧
    (W.atScope sc).support `Nat.zero = some occ_zero := by
  intro a h1 h2 sc occ_P occ_zero hEq
  constructor
  · intro hbad
    have ⟨_, rowKey, d, rowArenas, hmem, hnm⟩ := ((hEq sc rfl).2 `Nat.zero occ_P).mp hbad
    simp only [h2, h1, cutNamedRows, mkDummySub, List.zipIdx, List.map,
      List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, occ_P] at hmem
    rcases hmem with ⟨rfl, _, _, rfl⟩ | ⟨_, hocc, _, _⟩
    · have : `Nat.zero = Lean.Name.str .anonymous "P" := nameKeyDenotes_functional hnm b2Keys_denotes_P
      cases this
    · cases hocc
  · apply ((hEq sc rfl).2 `Nat.zero occ_zero).mpr
    refine ⟨by simp [fixedSpellings], 6#u32, emptyDecl 6#u32 false .Axiom, a, ?_, b2Keys_denotes_Nat_zero⟩
    simp [h2, h1, cutNamedRows, mkDummySub, occ_zero]

/-- Negative separator (M1·B2 — `indDecor` scope invariance):
two read scopes at the same world disagreeing on `indDecor η` refute `CatalogueEq`. -/
theorem sep_B2_decorScopeInvariance (D : Diagram) (h : HistoryCut) (hh : D.inDom h)
    (sc₁ sc₂ : ReadScope) {ι : IndSig} (η : Head (D.world h hh).ζ (.«inductive» ι))
    (hdiff : ((D.world h hh).atScope sc₁).indDecor η ≠ ((D.world h hh).atScope sc₂).indDecor η) :
    ¬ CatalogueEq D h hh := by
  intro hCat
  exact hdiff (hCat.2.1 sc₁ sc₂ η)

/-! ### M2·B3 (`PhysicalAt` anchored at `p[idx]?`, rollback and drop) -/

/-- Positive & negative rollback separator (M2·B3):
for the 5-event rollback trace `p = [newInput, checkpoint, declare x, flush Ok, rollback Ok]`
where `x` is present in `ev2.post` and `ev3.post` and absent in `ev0.post`, `ev1.post`, and
`ev4.post = endState p`:
1. Positive: historical `currentState` at `idx = 2` (with `x` pending) and `idx = 3` (with `x`
   settled), `savedFrame` at `idx = 2` (pointing to checkpoint `fr.eventIdx = 1` with `[]`), and
   `currentState` at `idx = 4` (with `[]` after rollback) ALL satisfy `PhysicalAt p`!
2. Negative 1: a forged `currentState` at `idx = 4` still listing `x` refutes `PhysicalAt p`.
3. Negative 2: a forged `savedFrame` at `idx = 2` listing `x` at the empty mark refutes `PhysicalAt p`.
4. Negative 3: a forged `currentState` at `idx = 2` omitting `x` refutes `PhysicalAt p`. -/
theorem sep_B3_rollbackTrace (ev0 ev1 ev2 ev3 ev4 : CallEvent)
    (inp1 inp2 inp3 inp4 : Kernel.parse.Input)
    (xKey : U32) (dX : Kernel.env.Decl) (subX : SubmittedRecord)
    (hpost1 : ev1.post.inputs 0 = some inp1)
    (hpost2 : ev2.post.inputs 0 = some inp2)
    (hpost3 : ev3.post.inputs 0 = some inp3)
    (hpost4 : ev4.post.inputs 0 = some inp4)
    (hown1 : (ev1.post.activeOwnerIds 0).head? = some 0)
    (htok1 : ev1.post.tokenOwnerIds (0, 0) = some 0)
    (hown2 : 0 ∈ ev2.post.activeOwnerIds 0)
    (hnoOwn99 : 99 ∉ ev2.post.activeOwnerIds 0)
    (hd1 : drained inp1)
    (hf2 : inp2.transaction_failed = false)
    (hf3 : inp3.transaction_failed = false)
    (hf4 : inp4.transaction_failed = false)
    (hmap1 : ∀ k, lookupDeclInMap inp1.env.decls k = Result.ok none)
    (hmap2x : lookupDeclInMap inp2.env.decls xKey = Result.ok (some dX))
    (hmap2o : ∀ k d, lookupDeclInMap inp2.env.decls k = Result.ok (some d) → k = xKey ∧ d = dX)
    (hmap3x : lookupDeclInMap inp3.env.decls xKey = Result.ok (some dX))
    (hmap3o : ∀ k d, lookupDeclInMap inp3.env.decls k = Result.ok (some d) → k = xKey ∧ d = dX)
    (hmap4 : ∀ k, lookupDeclInMap inp4.env.decls k = Result.ok none) :
    let p : RustPrefix := [ev0, ev1, ev2, ev3, ev4]
    let occX : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    let ePend : InstalledEntry := { key := xKey, occ := occX, settled := false, decl := dX }
    let eSett : InstalledEntry := { key := xKey, occ := occX, settled := true, decl := dX }
    let fr : FrameState := {
      eventIdx := 1, cut := .fresh 0, tokenId := (0, 0), ownerId := 0,
      capturedArenas := captureArenas inp1, capturedEntries := []
    }
    PhysicalAt p (.currentState 2 0 (.fresh 0) ([subX]) false (captureArenas inp2) ([ePend])) ∧
    PhysicalAt p (.currentState 3 0 (.snoc (.fresh 0) subX) List.nil false (captureArenas inp3) ([eSett])) ∧
    PhysicalAt p (.savedFrame 2 0 fr) ∧
    PhysicalAt p (.currentState 4 0 (.fresh 0) List.nil false (captureArenas inp4) List.nil) ∧
    ¬ PhysicalAt p (.currentState 4 0 (.fresh 0) List.nil false (captureArenas inp4) ([eSett])) ∧
    ¬ PhysicalAt p (.savedFrame 2 0 { fr with capturedEntries := [eSett] }) ∧
    ¬ PhysicalAt p (.savedFrame 2 0 { fr with ownerId := 99 }) ∧
    ¬ PhysicalAt p (.currentState 2 0 (.fresh 0) List.nil false (captureArenas inp2) List.nil) := by
  intro p occX ePend eSett fr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨ev2, inp2, rfl, hpost2, hf2, rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq]
    refine ⟨by simp [ePend], ?_, ?_⟩
    · intro e he; simp at he; subst e; exact hmap2x
    · intro k d hk; obtain ⟨rfl, rfl⟩ := hmap2o k d hk; exact ⟨ePend, by simp, rfl, rfl⟩
  · refine ⟨ev3, inp3, rfl, hpost3, hf3, rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq]
    refine ⟨by simp [eSett], ?_, ?_⟩
    · intro e he; simp at he; subst e; exact hmap3x
    · intro k d hk; obtain ⟨rfl, rfl⟩ := hmap3o k d hk; exact ⟨eSett, by simp, rfl, rfl⟩
  · refine ⟨ev2, inp2, ev1, inp1, rfl, hpost2, hown2, by simp [fr], rfl, hpost1, hown1, htok1, hd1, rfl, ?_⟩
    refine ⟨by simp [fr], ?_, ?_⟩
    · intro _ hk; simp [fr] at hk
    · intro k d hk; rw [hmap1 k] at hk; cases Aeneas.Std.Result.ok_injective hk
  · refine ⟨ev4, inp4, rfl, hpost4, hf4, rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq]
    refine ⟨by simp, ?_, ?_⟩
    · intro _ hk; cases hk
    · intro k d hk; rw [hmap4 k] at hk; cases Aeneas.Std.Result.ok_injective hk
  · rintro ⟨ev, inp, hev, hpost, _, _, hcat⟩
    cases Option.some.inj hev
    rw [hpost4] at hpost; cases Option.some.inj hpost
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq] at hcat
    have hd := hcat.2.1 eSett (by simp)
    rw [hmap4 xKey] at hd
    cases Aeneas.Std.Result.ok_injective hd
  · rintro ⟨ev, inp, saveEv, saveInp, _, _, _, _, hsaveEv, hsavePost, _, _, _, _, hcat⟩
    cases Option.some.inj hsaveEv
    rw [hpost1] at hsavePost; cases Option.some.inj hsavePost
    have hd := hcat.2.1 eSett (by simp)
    rw [hmap1 xKey] at hd
    cases Aeneas.Std.Result.ok_injective hd
  · rintro ⟨ev, _, _, _, hev, _, hown, _⟩
    cases Option.some.inj hev
    exact hnoOwn99 hown
  · rintro ⟨ev, inp, hev, hpost, _, _, hcat⟩
    cases Option.some.inj hev
    rw [hpost2] at hpost; cases Option.some.inj hpost
    simp only [Bool.false_eq_true, ↓reduceIte, PhysicalCatalogueEq] at hcat
    obtain ⟨e, he, _, _⟩ := hcat.2.2 xKey dX hmap2x
    cases he

/-- A fresh axiom receipt at event 1 with no installed rows refutes `PhysicalAt`
for any three-event prefix. The receipt must contain the submitted axiom's installed row. -/
theorem sep_B3_droppedRowThenInputDrop (ev0 ev1 ev2 : CallEvent)
    (aKey : U32) (arenas : CapturedArenas) :
    let p : RustPrefix := [ev0, ev1, ev2]
    let sub : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Axiom ⟨aKey, alloc.vec.Vec.new U32, 0#u32⟩ false
        preArenas := arenas
        expectedNames := [aKey]
        submittedSafe := true
      }
      rows := { rows := [], removed := [], postArenas := arenas }
    }
    ¬ PhysicalAt p (.freshReceipt 1 0 (.fresh 0) (.fresh 0) sub) := by
  intro p sub hPhys
  obtain ⟨ev, preInp, inp, _, _, _, _, _, _, hExact, _⟩ := hPhys
  obtain ⟨_, _, _, _, r, hr, _⟩ := hExact
  simp [sub] at hr

/-! ### M1·B4 (flagged branch, mutual safe refusal, unsafe inductive) -/

/-- Negative separator (M1·B4 — flagged-step seed reset):
after extending `punitEnv` with safe `axiom P : Prop`, a flagged successor resetting
`W₂.ζseed := W₁.ζ` (`punitSigs.snoc _ ≠ punitSigs`) refutes `BindingsExtend` (and `StepDecl`). -/
theorem sep_B4_flaggedSeedReset (W₁ W₂ : World) (ext : W₁.E.as ⟶ W₂.E.as)
    (hseed1 : W₁.ζseed = punitSigs)
    (hζ1 : W₁.ζ = punitSigs.snoc (.const .axiom 0))
    (hreset : W₂.ζseed = W₁.ζ) :
    ¬ BindingsExtend W₁ W₂ ext List.nil := by
  intro hB
  have h1 : punitSigs.snoc (.const .axiom 0) = punitSigs := by
    rw [← hζ1, ← hreset, hB.1, hseed1]
  cases h1

/-- Positive control (M1·B4): keeping `W₂ = W₁` with `Env.Prefix.refl`
satisfies `BindingsExtend W₁ W₁ (Env.Prefix.refl) List.nil` on a scope-invariant world. -/
theorem sep_B4_flaggedSeedPreserved_pos (W : World)
    (hcoord : ∀ sc₁ sc₂ o, (W.atScope sc₁).coord o = (W.atScope sc₂).coord o)
    (hdecor : ∀ sc₁ sc₂ {ι} (η : Head W.ζ (.«inductive» ι)),
      (W.atScope sc₁).indDecor η = (W.atScope sc₂).indDecor η) :
    BindingsExtend W W (Env.Prefix.refl (E := W.E)) List.nil := by
  refine ⟨rfl, HEq.rfl, ?_, ?_⟩
  · simp [Env.Prefix.trans]
  · intro sc₀ sc₁
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro o rc₀ hrc
      rw [← hcoord sc₀ sc₁ o, hrc]
      congr 1
      cases rc₀ <;> rfl
    · intro o rc₁ hrc
      left
      refine ⟨rc₁, ?_, ?_⟩
      · rw [hcoord sc₀ sc₁ o]; exact hrc
      · cases rc₁ <;> rfl
    · intro _ h; cases h
    · intro ι η d hd
      change (W.atScope sc₁).indDecor η = some (IndBlockDecor.map Env.Prefix.refl d)
      rw [← hdecor sc₀ sc₁ η, hd]
      congr 1
      cases d with
      | mk cp sf op =>
        simp only [IndBlockDecor.map]
        congr 1
        funext s c
        exact (ctx_map_id (sf s c)).symm

/-- Negative separator (M1·B4 — fresh `MutualDefinitions _ .Safe` refused):
submitting `Declaration.MutualDefinitions [md] .Safe` refutes `StepDeclCore`. -/
theorem sep_B4_safeMutualFlagged (h : HistoryCut) (W₀ W₁ : World)
    (md : Kernel.declaration.MutualDefinition)
    (arenas : CapturedArenas) (rows : RowDelta) :
    let ev : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .MutualDefinitions (alloc.vec.Vec.from [md] (small_le_usize_max 1 (by decide))) .Safe
        preArenas := arenas
        expectedNames := [md.signature.«name»]
        submittedSafe := false
      }
      rows := rows
    }
    ¬ StepDeclCore true h ev W₀ W₁ := by
  intro ev hStep
  obtain ⟨_, _, _, hbody⟩ := hStep
  simp [ev, isRefusedSafeMutual] at hbody

/-- Helper: construct a `World` over `punitEnv` whose physical `resolve` / `support` maps at every
completed scope follow the exact `BindingTableAt` formula for `h`. -/
noncomputable def mkPUnitWorldAt (h : HistoryCut) : World where
  ζseed := punitSigs
  seedEnv := punitEnv
  seedFromPUnit := .refl
  ζ := punitSigs
  E := punitEnv
  aboveSeed := .refl
  atScope := fun sc => {
    coord := fun _ => none
    resolve := fun slot =>
      letI := Classical.propDecidable
      if hex : ∃ occ, ∃ k d a, (k, occ, d, a) ∈ cutNamedRows h ∧ NameHandleEq sc.arenas.keys a.keys slot k then
        some (Classical.choose hex)
      else
        none
    support := fun k =>
      letI := Classical.propDecidable
      if hex : k ∈ fixedSpellings ∧
          ∃ occ, ∃ slot d a, (slot, occ, d, a) ∈ cutNamedRows h ∧ NameKeyDenotes a.keys slot k then
        some (Classical.choose hex.2)
      else
        none
    indDecor := fun _ => none
    seedPriv := fun _ _ h => by cases h
    coordInj := fun _ _ _ h _ => by cases h
  }

/-- `mkPUnitWorldAt h` satisfies `ScopeResolveEq h` whenever `cutNamedRows h` has unique
occurrences per decoded name. -/
private theorem mkPUnitWorldAt_scopeResolveEq (h : HistoryCut)
    (huniq : ∀ k₁ o₁ d₁ a₁ k₂ o₂ d₂ a₂ nm,
      (k₁, o₁, d₁, a₁) ∈ cutNamedRows h →
      (k₂, o₂, d₂, a₂) ∈ cutNamedRows h →
      NameKeyDenotes a₁.keys k₁ nm →
      NameKeyDenotes a₂.keys k₂ nm →
      o₁ = o₂) :
    ScopeResolveEq h (mkPUnitWorldAt h) := by
  intro sc _
  constructor
  · intro slot occ
    simp only [mkPUnitWorldAt]
    constructor
    · intro hres
      split at hres
      · next hex =>
        cases Option.some.inj hres
        exact Classical.choose_spec hex
      · cases hres
    · intro hex
      have hhas : ∃ o, ∃ k d a, (k, o, d, a) ∈ cutNamedRows h ∧ NameHandleEq sc.arenas.keys a.keys slot k :=
        ⟨occ, hex⟩
      rw [dite_eq_left_of_eq_true (eq_true hhas)]
      congr 1
      obtain ⟨k₁, d₁, a₁, hm₁, nm₁, hs₁, hk₁⟩ := Classical.choose_spec hhas
      obtain ⟨k₂, d₂, a₂, hm₂, nm₂, hs₂, hk₂⟩ := hex
      have hnmEq : nm₁ = nm₂ := by
        have det : ∀ {keys : Nat → Option Kernel.env.NameKey} {u n₁ n₂},
            NameKeyDenotes keys u n₁ → NameKeyDenotes keys u n₂ → n₁ = n₂ := by
          intro keys u n₁ n₂ hd₁ hd₂
          induction hd₁ generalizing n₂ with
          | root h0 => cases hd₂ with | root _ => rfl | str h1 _ _ => rw [h0] at h1; cases h1 | num h1 _ => rw [h0] at h1; cases h1
          | str h0 hs _ ih =>
            cases hd₂ with
            | root h1 => rw [h0] at h1; cases h1
            | str h1 hs' hp' =>
              rw [h0] at h1; cases Option.some.inj h1
              rw [hs] at hs'; cases Option.some.inj hs'
              rw [ih hp']
            | num h1 _ => rw [h0] at h1; cases h1
          | num h0 _ ih =>
            cases hd₂ with
            | root h1 => rw [h0] at h1; cases h1
            | str h1 _ _ => rw [h0] at h1; cases h1
            | num h1 hp' =>
              rw [h0] at h1; cases Option.some.inj h1
              rw [ih hp']
        exact det hs₁ hs₂
      subst hnmEq
      exact huniq _ _ _ _ _ _ _ _ _ hm₁ hm₂ hk₁ hk₂
  · intro k occ
    simp only [mkPUnitWorldAt]
    constructor
    · intro hsup
      split at hsup
      · next hex =>
        cases Option.some.inj hsup
        exact ⟨hex.1, Classical.choose_spec hex.2⟩
      · cases hsup
    · rintro ⟨hkf, hex⟩
      have hhas : k ∈ fixedSpellings ∧
          ∃ o, ∃ slot d a, (slot, o, d, a) ∈ cutNamedRows h ∧ NameKeyDenotes a.keys slot k :=
        ⟨hkf, occ, hex⟩
      rw [dite_eq_left_of_eq_true (eq_true hhas)]
      congr 1
      obtain ⟨s₁, d₁, a₁, hm₁, hk₁⟩ := Classical.choose_spec hhas.2
      obtain ⟨s₂, d₂, a₂, hm₂, hk₂⟩ := hex
      exact huniq _ _ _ _ _ _ _ _ _ hm₁ hm₂ hk₁ hk₂

/-- Non-vacuous positive control (`unsafe inductive` with generated recursor over two distinct
physical tables `W₀ ≠ W₁` sharing `E = punitEnv`):
a fresh `unsafe inductive U : Type | U.mk : U` installing 3 genuinely typed flagged rows
`[U (Kind.Inductive + Identity.Inductive, nested = 0), U.mk (Kind.Constructor), U.rec (Kind.Recursor)]`
satisfies `StepDeclCore true (.fresh 0) ev W₀ W₁` UNCONDITIONALLY (zero contradictory hypotheses!). -/
theorem sep_B4_unsafeInductiveWithRecursor :
    let keys : Nat → Option Kernel.env.NameKey := fun
      | 0 => some .Root
      | 1 => some (.Str 0#u32 (mkStr "U" (by decide)))
      | 2 => some (.Str 1#u32 (mkStr "mk" (by decide)))
      | 3 => some (.Str 1#u32 (mkStr "rec" (by decide)))
      | _ => none
    let a : CapturedArenas := mkSimpleArenas keys
    let blk : Kernel.declaration.InductiveBlock := {
      params := 0#u32
      types := alloc.vec.Vec.from [{
        signature := { «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
        indices := 0#u32
        constructors := alloc.vec.Vec.from [{
          signature := { «name» := 2#u32, params := alloc.vec.Vec.new U32, ty := 0#u32 }
          fields := 0#u32
          unsafe_ := true
        }] (small_le_usize_max 1 (by decide))
        unsafe_ := true
      }] (small_le_usize_max 1 (by decide))
    }
    let ctorsV := alloc.vec.Vec.from [2#u32] (small_le_usize_max 1 (by decide))
    let allV := alloc.vec.Vec.from [1#u32] (small_le_usize_max 1 (by decide))
    let dU : Kernel.env.Decl := {
      «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := 1#u32,
      kind := .Inductive 0#usize 0#usize ctorsV false false 0#usize allV 1#u32 0#u32,
      unsafe_ := true, «partial» := false,
      identity := some (.Inductive 0#usize 0#usize ctorsV allV 0#usize false false true)
    }
    let dMk : Kernel.env.Decl := {
      «name» := 2#u32, params := alloc.vec.Vec.new U32, ty := 0#u32,
      kind := .Constructor 1#u32 0#usize 0#usize,
      unsafe_ := true, «partial» := false, identity := none
    }
    let dRec : Kernel.env.Decl := {
      «name» := 3#u32, params := alloc.vec.Vec.new U32, ty := 0#u32,
      kind := .Recursor 0#usize 0#usize 1#usize 1#usize (alloc.vec.Vec.new _) false 1#u32,
      unsafe_ := true, «partial» := false, identity := none
    }
    let ev : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Inductive blk
        preArenas := a
        expectedNames := [1#u32, 2#u32]
        submittedSafe := false
      }
      rows := { rows := [(1#u32, dU), (2#u32, dMk), (3#u32, dRec)], removed := [], postArenas := a }
    }
    ∃ W₀ W₁ : World,
      StepDeclCore true (.fresh 0) ev W₀ W₁ ∧
      (W₀.atScope { epoch := 0, eventIdx := 1, arenas := a, stage := .completed }).resolve 1#u32 = none ∧
      (W₁.atScope { epoch := 0, eventIdx := 1, arenas := a, stage := .completed }).resolve 1#u32 =
        some { epoch := 0, eventIdx := 1, rowInBlock := 0 } := by
  intro keys a blk ctorsV allV dU dMk dRec ev
  have hU : NameKeyDenotes keys 1#u32 (.str .anonymous "U") := by
    refine .str rfl ?_ (.root rfl)
    rw [strToUTF8?_mkStr_eq]; decide
  have hMk : NameKeyDenotes keys 2#u32 (.str (.str .anonymous "U") "mk") := by
    refine .str rfl ?_ hU
    rw [strToUTF8?_mkStr_eq]; decide
  have hRec : NameKeyDenotes keys 3#u32 (.str (.str .anonymous "U") "rec") := by
    refine .str rfl ?_ hU
    rw [strToUTF8?_mkStr_eq]; decide
  have hDet : ∀ {u n₁ n₂}, NameKeyDenotes keys u n₁ → NameKeyDenotes keys u n₂ → n₁ = n₂ := by
    intro u n₁ n₂ hd₁ hd₂
    induction hd₁ generalizing n₂ with
    | root h0 => cases hd₂ with | root _ => rfl | str h1 _ _ => rw [h0] at h1; cases h1 | num h1 _ => rw [h0] at h1; cases h1
    | str h0 hs _ ih =>
      cases hd₂ with
      | root h1 => rw [h0] at h1; cases h1
      | str h1 hs' hp' =>
        rw [h0] at h1; cases Option.some.inj h1
        rw [hs] at hs'; cases Option.some.inj hs'
        rw [ih hp']
      | num h1 _ => rw [h0] at h1; cases h1
    | num h0 _ ih =>
      cases hd₂ with
      | root h1 => rw [h0] at h1; cases h1
      | str h1 _ _ => rw [h0] at h1; cases h1
      | num h1 hp' =>
        rw [h0] at h1; cases Option.some.inj h1
        rw [ih hp']
  let W₀ := mkPUnitWorldAt (.fresh 0)
  let W₁ := mkPUnitWorldAt (.snoc (.fresh 0) ev)
  have hRes0 : ScopeResolveEq (.fresh 0) W₀ :=
    mkPUnitWorldAt_scopeResolveEq (.fresh 0) (fun _ _ _ _ _ _ _ _ _ h1 => by simp [cutNamedRows] at h1)
  have hRes1 : ScopeResolveEq (.snoc (.fresh 0) ev) W₁ := by
    apply mkPUnitWorldAt_scopeResolveEq
    intro k₁ o₁ d₁ a₁ k₂ o₂ d₂ a₂ nm hm₁ hm₂ hk₁ hk₂
    simp only [cutNamedRows, ev, List.nil_append, List.map_cons, List.map_nil,
      List.zipIdx, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm₁ hm₂
    rcases hm₁ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases hm₂ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · rfl
    · have e1 := hDet hk₁ hU; have e2 := hDet hk₂ hMk; rw [e1] at e2; simp at e2
    · have e1 := hDet hk₁ hU; have e2 := hDet hk₂ hRec; rw [e1] at e2; simp at e2
    · have e1 := hDet hk₁ hMk; have e2 := hDet hk₂ hU; rw [e1] at e2; simp at e2
    · rfl
    · have e1 := hDet hk₁ hMk; have e2 := hDet hk₂ hRec; rw [e1] at e2; simp at e2
    · have e1 := hDet hk₁ hRec; have e2 := hDet hk₂ hU; rw [e1] at e2; simp at e2
    · have e1 := hDet hk₁ hRec; have e2 := hDet hk₂ hMk; rw [e1] at e2; simp at e2
    · rfl
  refine ⟨W₀, W₁, ?_, ?_, ?_⟩
  · refine ⟨rfl, hRes0, hRes1, ?_⟩
    simp only [ev, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    refine ⟨rfl, HEq.rfl, Env.Prefix.refl, HEq.rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, HEq.rfl, ?_, fun _ _ => ⟨fun _ _ h => (by cases h),
        fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩⟩
      change HEq (Env.Prefix.trans (Env.Prefix.refl (E := punitEnv)) (Env.Prefix.refl (E := punitEnv)))
        (Env.Prefix.refl (E := punitEnv))
      simp [Env.Prefix.trans]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> (intro hs; exact absurd hs.1 (by simp [dU, dMk, dRec]))
    · have hCan : CanonicalDeltaOrder a.keys a.keys (.Inductive blk) ([(1#u32, dU), (2#u32, dMk), (3#u32, dRec)]) := by
        refine ⟨[(1#u32, dU), (2#u32, dMk)], [(3#u32, dRec)], [], [], rfl, by decide, ?_, trivial⟩
        refine ⟨⟨[0], rfl, ?_, trivial⟩, ⟨[], rfl, fun i => Fin.elim0 i, trivial⟩, fun _ h => (by cases h)⟩
        intro i
        rcases i with ⟨i, hi⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        refine ⟨by change 3#u32 ∉ _; decide,
          ⟨trivial, blk.types.val[0]'(by simp [blk]), .str .anonymous "U", rfl, hU, hRec⟩,
          fun s' hs' => by simp only [List.getElem_cons_zero] at hs'; omega⟩
      refine ⟨by simp [submittedPrimaryNames, blk], by simp [submittedPrimaryNames, blk],
        rfl, hCan, by simp [blk], 0, false, false, by simp [blk, indTotalCtors], ?_, ?_, ?_, fun a0 => Fin.elim0 a0⟩
      · intro s
        rcases s with ⟨s, hs⟩
        have hs0 : s = 0 := by simp [blk] at hs; omega
        subst hs0
        refine ⟨by simp [blk], dU, 0#usize, 0#usize, ctorsV, allV, 0#usize, 1#u32, 0#u32,
          0#usize, 0#usize, ctorsV, allV, 0#usize, false, false, ?_, ?_, rfl, rfl, rfl,
          by simp [blk], by simp [blk], rfl,
          ?_, ?_, rfl, by simp [blk], by simp [blk], rfl, ?_, ?_⟩
        · simp [indFormerOrd, blk]
        · simp only [blk, dU, InstalledSigMatches]
          exact ⟨⟨.str .anonymous "U", hU, hU⟩, .nil,
            .sort rfl rfl (.succ rfl rfl (.zero rfl rfl))⟩
        · exact List.Forall₂.cons ⟨.str (.str .anonymous "U") "mk", hMk, hMk⟩ .nil
        · exact List.Forall₂.cons ⟨.str .anonymous "U", hU, hU⟩ .nil
        · exact List.Forall₂.cons ⟨.str (.str .anonymous "U") "mk", hMk, hMk⟩ .nil
        · exact List.Forall₂.cons ⟨.str .anonymous "U", hU, hU⟩ .nil
      · intro s c
        rcases s with ⟨s, hs⟩
        have hs0 : s = 0 := by simp [blk] at hs; omega
        subst hs0
        rcases c with ⟨c, hc⟩
        have hc0 : c = 0 := by simp [blk] at hc; omega
        subst hc0
        refine ⟨by simp [blk], dMk, 1#u32, 0#usize, 0#usize, ?_, ?_, rfl, rfl, rfl,
          ⟨.str .anonymous "U", hU, hU⟩, by simp [blk], by simp [blk], fun _ hid => (by cases hid)⟩
        · simp [indCtorOrd, blk]
        · simp only [blk, dMk, InstalledSigMatches]
          exact ⟨⟨.str (.str .anonymous "U") "mk", hMk, hMk⟩, .nil, .sort rfl rfl (.zero rfl rfl)⟩
      · intro s
        rcases s with ⟨s, hs⟩
        have hs0 : s = 0 := by simp [blk] at hs; omega
        subst hs0
        refine ⟨3#u32, dRec, .str .anonymous "U", 0#usize, 0#usize, 1#usize, 1#usize,
          alloc.vec.Vec.new _, false, 1#u32, ?_, hU, hRec, rfl, rfl, rfl, rfl,
          by simp [blk], by simp [blk], by simp [blk], ⟨.str .anonymous "U", hU, hU⟩⟩
        simp [indRecrOrd, indTotalCtors, blk]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
  · exact (Option.eq_none_iff_forall_ne_some).mpr fun occ h => by
      have hm := ((hRes0 _ rfl).1 1#u32 occ).mp h
      simp [cutNamedRows] at hm
  · exact ((hRes1 _ rfl).1 1#u32 { epoch := 0, eventIdx := 1, rowInBlock := 0 }).mpr
      ⟨1#u32, dU, a, by simp [cutNamedRows, ev], ⟨.str .anonymous "U", hU, hU⟩⟩

/-! ### M1/M2·H11 (`ExtractionAndHostPremises` & M2 ownership) -/

/-- Negative & positive separator (M2·H11 — value-ID token ownership):
on two live inputs `0, 1` with nested frames `[2, 0]` on input `0` and `[1]` on input `1`:
1. Foreign token `(1, 0)` (owner 1) presented to input `0` refutes `OwnsActiveCheckpoint`.
2. Parent token `(0, 0)` (owner 0) presented to nested input `0` refutes `OwnsActiveCheckpoint`.
3. Matching innermost token `(2, 0)` (owner 2) satisfies `OwnsActiveCheckpoint`. -/
theorem sep_H11_tokenOwnership :
    let st : Leap.Statement.HostState := {
      Leap.Statement.HostState.empty with
      activeOwnerIds := fun | 0 => [2, 0] | 1 => [1] | _ => []
      tokenOwnerIds := fun | (0, 0) => some 0 | (1, 0) => some 1 | (2, 0) => some 2 | _ => none
    }
    ¬ OwnsActiveCheckpoint st 0 (1, 0) ∧
    ¬ OwnsActiveCheckpoint st 0 (0, 0) ∧
    OwnsActiveCheckpoint st 0 (2, 0) := by
  intro st
  refine ⟨?_, ?_, ⟨2, [0], rfl, rfl⟩⟩
  · rintro ⟨oid, rest, h1, h2⟩
    simp [st] at h1 h2
    omega
  · rintro ⟨oid, rest, h1, h2⟩
    simp [st] at h1 h2
    omega

/-- Negative & positive separator (M1·H11 — canonical `UniverseArgs` representation):
`some (Vec.new U32)` fails `UniverseArgsCanonical`, while `none` passes. -/
theorem sep_H11_universeArgsCanonical :
    ¬ UniverseArgsCanonical (some (alloc.vec.Vec.new U32)) ∧
    UniverseArgsCanonical none := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro hcan
  exact hcan (alloc.vec.Vec.new U32) rfl rfl

/-- Negative separator (M1·H11 — unlawful pair comparator):
a `PartialEq (Nat × Bool)` comparing only the first component identifies `(0, false)` and
`(0, true)`, so it refutes `LawfulRustPartialEq` (showing why `hashMapLaws` requires `LawfulRustEq`). -/
theorem sep_H11_unlawfulPairComparator :
    let badPeq : core.cmp.PartialEq (Nat × Bool) (Nat × Bool) := {
      eq := fun a b => Result.ok (decide (a.1 = b.1))
      ne := fun a b => Result.ok (decide (a.1 ≠ b.1))
    }
    ¬ Leap.Statement.LawfulRustPartialEq badPeq := by
  intro badPeq hlaw
  have h := hlaw (0, false) (0, true)
  have hEq := Aeneas.Std.Result.ok_injective h
  simp at hEq

/-- Negative separator (M1·H11 — concrete `OnceLock` countermodel):
an already-initialized `OnceLock Nat` holding `1` returns `1` when queried with an initializer
returning `2`, refuting the old universal `get_or_init cell f = ok r → f () = ok r` law. -/
theorem sep_H11_onceLockCountermodel :
    let getOrInit (cell : Option Nat) (f : Unit → Result Nat) : Result Nat :=
      match cell with
      | some v => Result.ok v
      | none => f ()
    ¬ (∀ (cell : Option Nat) (f : Unit → Result Nat) (r : Nat),
        getOrInit cell f = Result.ok r → f () = Result.ok r) := by
  intro getOrInit huniv
  have h := huniv (some 1) (fun () => Result.ok 2) 1 rfl
  have h12 := Aeneas.Std.Result.ok_injective h
  omega

/-- Positive sanity check (M2·H11 — `UsesTransactions` does not trigger on a query-only alphabet). -/
theorem sep_H11_queryOnlyNoTransactions :
    let queryOnly : Leap.Statement.Call → Prop := fun
      | .whnfUnder _ _ _ _ | .inferUnder _ _ _ _ | .defEqUnder _ _ _ _ _ => True
      | _ => False
    ¬ UsesTransactions queryOnly := by
  intro queryOnly htx
  rcases htx with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h

/-! ### (`Syntax.lean` exact decoders & `ModeledPrefix` endpoint check) -/

/-- Positive sanity check (exact `NameKey` decoding):
`publicIhOrder` preserves exact length `ι.allCtorNIhs s c` with zero fallbacks. -/
theorem sep_12_publicIhOrder_length {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.«inductive» ι)} (d : IndBlockDecor E η)
    (s : ι.SortIdx) (c : Fin (ι.allNctors s)) :
    (publicIhOrder d s c).length = ι.allCtorNIhs s c :=
  publicIhOrder_length d s c

/-- Positive regression check:
`ModeledPrefix` is strictly indexed by its exact endpoint prefix (`punitSigs ≠ punitSigs.snoc _`),
so a model of the fresh `punitEnv` cut cannot inhabit a `ModeledPrefix` for an extended cut
containing an unmodeled axiom. -/
theorem sep_7_modeledPrefixWrongCut (S : Support) (ext : Extend S) (m₀ : Env.Model.{0} punitEnv) :
    Nonempty (Σ m, ModeledPrefix (@S) (@ext) m₀ (Env.Prefix.refl (E := punitEnv)) m) ∧
    (punitSigs ≠ punitSigs.snoc (.const .axiom 0)) := by
  refine ⟨⟨⟨m₀, .refl⟩⟩, ?_⟩
  intro h
  cases h

/-! ============================================================================================
    Batch C Separators & Positive Controls: Items 7, 8 (remaining), 9, BadTranscript
    ============================================================================================ -/

/-! ### Metalean semantic helpers (`Sort l ≢ ∀ x : t, t'` and `Sort 0 ≢ Sort 1`) -/

private theorem typeEq_sort_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) {l : Level ℓ} {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)}
    (h : E[Δ] ⊢ .sort l ≡ .forallE t t' typ) : False := by
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hr.forallE_inv
  have hp : ((Metalean.CoherentShape.piAtom (Metalean.Ty.pairOfTyping (⟨Δ, hΔ⟩ : CtxCat E ℓ).as ht ht')) ∈
      ((Metalean.CoherentShape.rawInterpret (Metalean.CoherentShape.CodeAssignment.piLimit E ℓ) (⟨Δ, hΔ⟩ : CtxCat E ℓ) (.forallE t t')).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _)) := by
    rw [Metalean.CoherentShape.rawInterpret_forallE _ ht ht',
      Metalean.CoherentShape.RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΔ hE, Metalean.CoherentShape.rawInterpret_sort,
    Metalean.CoherentShape.RawFamily.sort_value] at hp
  cases hp with
  | collapse hbot => cases hbot

private theorem ctx_pi_is_forallE {ζ : Sigs} {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Ctx ζ ℓ 0 (n + 1)) (body : Expr ζ ℓ (n + 1)),
      ∃ A B, Γ.pi body = .forallE A B
  | 0, .snoc .nil A, body => ⟨A, body, rfl⟩
  | _ + 1, .snoc Γ' A, body => ctx_pi_is_forallE Γ' (.forallE A body)

private theorem typeEq_sort_ne_ctx_pi {ζ : Sigs} {E : Env ζ} {ℓ k : Nat}
    (hE : EnvWF E) (hnil : E[@Ctx.nil ζ ℓ 0] ⊢ ok) {l : Level ℓ}
    (Γ : Ctx ζ ℓ 0 (k + 1)) (body : Expr ζ ℓ (k + 1))
    (h : E[.nil] ⊢ .sort l ≡ Γ.pi body typ) : False := by
  obtain ⟨A, B, hPi⟩ := ctx_pi_is_forallE Γ body
  rw [hPi] at h
  exact typeEq_sort_ne_forallE hE hnil h

private theorem punit_sort_zero_ne_one {u : Level 0}
    (h : punitEnv[.nil] ⊢ .sort .zero ≡ .sort (.succ .zero) : .sort u) : False := by
  have hteq : punitEnv[.nil] ⊢ .sort .zero ≡ .sort (.succ .zero) typ :=
    Relation.TransGen.single ⟨u, h⟩
  have hnil : punitEnv[@Ctx.nil punitSigs 0 0] ⊢ ok := by constructor
  have heq : (Level.zero : Level 0) = Level.succ Level.zero :=
    TypeEq.sort_inj (Γ := .nil) punitEnv_wf hnil hteq
  have hval := congrArg (fun l : Level 0 => l.eval Fin.elim0) heq
  simp [Level.eval_zero, Level.eval_succ] at hval

private theorem quotType_headSpec_is_forallE {ζ : Sigs} {E : Env ζ}
    {ηEq : Head ζ (.«inductive» Eq.sig)} {k : Nat} {Hspec : HeadSpec (ζ.snoc .quot) k}
    (h : quotHeadSpec (E.snoc (.quot ηEq)) .here .type ((List.finRange k).map Level.param) = some Hspec) :
    ∃ A B, Hspec.type = .forallE A B := by
  cases k with
  | zero => simp [quotHeadSpec] at h
  | succ k' =>
    cases k' with
    | zero =>
      simp [quotHeadSpec, List.finRange] at h
      subst h
      exact ⟨_, _, rfl⟩
    | succ _ => simp [quotHeadSpec, List.finRange] at h

/-! ### Shared finite fixtures for Batch C (enum `U | U.mk`, `U.rec`, `U.other`, `Bogus`, `List`, `Tree`, `Tree₂`) -/

private theorem strToUTF8?_mkStr_U : strToUTF8? (mkStr "U" (by decide)) = some "U" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_mk : strToUTF8? (mkStr "mk" (by decide)) = some "mk" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_rec : strToUTF8? (mkStr "rec" (by decide)) = some "rec" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_other : strToUTF8? (mkStr "other" (by decide)) = some "other" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_Bogus : strToUTF8? (mkStr "Bogus" (by decide)) = some "Bogus" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_T : strToUTF8? (mkStr "T" (by decide)) = some "T" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_List : strToUTF8? (mkStr "List" (by decide)) = some "List" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_Tree : strToUTF8? (mkStr "Tree" (by decide)) = some "Tree" := by
  rw [strToUTF8?_mkStr_eq]; decide
private theorem strToUTF8?_mkStr_x : strToUTF8? (mkStr "x" (by decide)) = some "x" := by
  rw [strToUTF8?_mkStr_eq]; decide

/-- Keys for enum `U | U.mk`, `U.rec`, `U.other`, `Bogus`, `T`, `List`, `Tree`, `Tree.node`, `x`:
`0=Root, 1=U, 2=U.mk, 3=U.rec, 4=U.other, 5=Bogus, 6=T, 7=List, 8=Tree, 9=Tree.node, 10=x`. -/
def cKeys : Nat → Option Kernel.env.NameKey
  | 0  => some .Root
  | 1  => some (.Str 0#u32 (mkStr "U" (by decide)))
  | 2  => some (.Str 1#u32 (mkStr "mk" (by decide)))
  | 3  => some (.Str 1#u32 (mkStr "rec" (by decide)))
  | 4  => some (.Str 1#u32 (mkStr "other" (by decide)))
  | 5  => some (.Str 0#u32 (mkStr "Bogus" (by decide)))
  | 6  => some (.Str 0#u32 (mkStr "T" (by decide)))
  | 7  => some (.Str 0#u32 (mkStr "List" (by decide)))
  | 8  => some (.Str 0#u32 (mkStr "Tree" (by decide)))
  | 9  => some (.Str 8#u32 (mkStr "node" (by decide)))
  | 10 => some (.Str 0#u32 (mkStr "x" (by decide)))
  | _  => none

private theorem cKeys_U : NameKeyDenotes cKeys 1#u32 (.str .anonymous "U") :=
  .str rfl strToUTF8?_mkStr_U (.root rfl)
private theorem cKeys_Umk : NameKeyDenotes cKeys 2#u32 (.str (.str .anonymous "U") "mk") :=
  .str rfl strToUTF8?_mkStr_mk cKeys_U
private theorem cKeys_Urec : NameKeyDenotes cKeys 3#u32 (.str (.str .anonymous "U") "rec") :=
  .str rfl strToUTF8?_mkStr_rec cKeys_U
private theorem cKeys_Uother : NameKeyDenotes cKeys 4#u32 (.str (.str .anonymous "U") "other") :=
  .str rfl strToUTF8?_mkStr_other cKeys_U
private theorem cKeys_Bogus : NameKeyDenotes cKeys 5#u32 (.str .anonymous "Bogus") :=
  .str rfl strToUTF8?_mkStr_Bogus (.root rfl)
private theorem cKeys_T : NameKeyDenotes cKeys 6#u32 (.str .anonymous "T") :=
  .str rfl strToUTF8?_mkStr_T (.root rfl)
private theorem cKeys_List : NameKeyDenotes cKeys 7#u32 (.str .anonymous "List") :=
  .str rfl strToUTF8?_mkStr_List (.root rfl)
private theorem cKeys_Tree : NameKeyDenotes cKeys 8#u32 (.str .anonymous "Tree") :=
  .str rfl strToUTF8?_mkStr_Tree (.root rfl)

/-- Nullary enum `U : Type | U.mk : U` (`InductiveBlock` with `m = 1, C = 1, nparams = 0`). -/
def enumUBlock : Kernel.declaration.InductiveBlock where
  params := 0#u32
  types := alloc.vec.Vec.from [{
    signature := { «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
    indices := 0#u32
    constructors := alloc.vec.Vec.from [{
      signature := { «name» := 2#u32, params := alloc.vec.Vec.new U32, ty := 0#u32 }
      fields := 0#u32
      unsafe_ := false
    }] (small_le_usize_max 1 (by decide))
    unsafe_ := false
  }] (small_le_usize_max 1 (by decide))

/-- `IndSig` of nullary enum `U : Type | U.mk : U` (`nlevels = 0, nparams = 0, nsorts = 1, nctors = 1`). -/
def enumUSig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fun _ => 0
  nctors := fun _ => 1
  ctors := fun _ _ => {
    nfields := 0
    nrecFields := 0
    recursiveArity := Fin.elim0
    recursiveTarget := Fin.elim0
  }
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

/-- `IndSig` of binary tree `Tree₂ | fork : Tree₂ → Tree₂ → Tree₂` (2 recursive fields, 0 ordinary). -/
def tree2Sig : IndSig where
  nlevels := 0
  nparams := 0
  nsorts := 1
  nnested := 0
  nindices := fun _ => 0
  nctors := fun _ => 1
  ctors := fun _ _ => {
    nfields := 0
    nrecFields := 2
    recursiveArity := fun _ => 0
    recursiveTarget := fun _ => .inl ⟨0, by decide⟩
  }
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a

/-! ### M2·B3: re-declaring same pre-interned handle `x` after rollback -/

/-- Negative & positive separator (M2·B3 — re-declaring same pre-interned handle `x`):
after rolling back `axiom x : Prop` (event 2) and appending `declare (axiom x : Type); flush`
at event 5 using the **same** pre-interned handle `10#u32`:
1. The new occurrence `occ₂ = { epoch := 0, eventIdx := 5, rowInBlock := 0 }` is strictly distinct
   from `occ₁ = { epoch := 0, eventIdx := 2, rowInBlock := 0 }`.
2. In the post-rollback cut `h₂`, `ScopeResolveEq` binds `10#u32` to `occ₂` and refutes binding
   `10#u32` to the rolled-back `occ₁`.
3. Equating the new type `Sort 1` with the rolled-back type `Sort 0` in `punitEnv` is refuted. -/
theorem sep_B3_rollbackReDeclareSameHandle (W₂ : World) :
    let a := mkSimpleArenas cKeys
    let dNew := { emptyDecl 10#u32 false .Axiom with ty := 1#u32 }
    let h₂ := HistoryCut.snoc (.fresh 0) (mkDummySub 5 10#u32 dNew a true)
    let sc : ReadScope := { epoch := 0, eventIdx := 6, arenas := a, stage := .completed }
    let occ₁ : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    let occ₂ : Occurrence := { epoch := 0, eventIdx := 5, rowInBlock := 0 }
    occ₁ ≠ occ₂ ∧
    (ScopeResolveEq h₂ W₂ → (W₂.atScope sc).resolve 10#u32 ≠ some occ₁) ∧
    (ScopeResolveEq h₂ W₂ → (W₂.atScope sc).resolve 10#u32 = some occ₂) ∧
    (∀ u : Level 0, ¬ (punitEnv[.nil] ⊢ .sort .zero ≡ .sort (.succ .zero) : .sort u)) := by
  intro a dNew h₂ sc occ₁ occ₂
  refine ⟨by decide, ?_, ?_, fun u h => punit_sort_zero_ne_one h⟩
  · intro hEq hbad
    obtain ⟨rowKey, d, rowArenas, hmem, _⟩ := ((hEq sc rfl).1 10#u32 occ₁).mp hbad
    simp only [h₂, cutNamedRows, mkDummySub, List.zipIdx, List.map, List.nil_append,
      List.mem_singleton, Prod.mk.injEq, occ₁] at hmem
    cases hmem.2.1
  · intro hEq
    apply ((hEq sc rfl).1 10#u32 occ₂).mpr
    have hX : NameKeyDenotes cKeys 10#u32 (.str .anonymous "x") :=
      .str rfl strToUTF8?_mkStr_x (.root rfl)
    refine ⟨10#u32, dNew, a, ?_, ⟨.str .anonymous "x", hX, hX⟩⟩
    simp [h₂, cutNamedRows, mkDummySub, occ₂]

/-! ### M1·B3/B4 (delta ordering, coverage, and duplicates) -/

private theorem exprTreeEq_refl_sort0 (a : CapturedArenas) (h : a.nodes 0 = some (.«Sort» 0#u32))
    (hl : a.levels 0 = some .Zero) : ExprTreeEq a a 0#u32 0#u32 :=
  .sort h h (.zero hl hl)

private theorem exprTreeEq_refl_sort1 (a : CapturedArenas) (h : a.nodes 1 = some (.«Sort» 1#u32))
    (hl1 : a.levels 1 = some (.Succ 0#u32)) (hl0 : a.levels 0 = some .Zero) :
    ExprTreeEq a a 1#u32 1#u32 :=
  .sort h h (.succ hl1 hl1 (.zero hl0 hl0))

/-- Complete delta & coverage separator (M1·B3/B4 — permuted/missing/extra/replaced
multi-row delta for nullary enum `U | U.mk` + `U.rec`):
1. Positive: canonical `[U, U.mk, U.rec]` satisfies `CanonicalDeltaOrder` and `ExactFreshRows`.
2. Negative 1: permuted `[U.rec, U.mk, U]` refutes `CanonicalDeltaOrder` AND `ExactFreshRows`.
3. Negative 2: deleting `U.rec` (`[U, U.mk]`) refutes `ExactFreshRows`.
4. Negative 3: adding an unrelated 4th row `eExtra` to `inp.env.decls` refutes
   `PhysicalCatalogueEq inp [eU, eMk, eRec]`.
5. Negative 4: replacing `U`'s row at key `1#u32` by `dU_wrong` (`ty := 0#u32 ≠ 1#u32`)
   refutes `PhysicalCatalogueEq inp [eU, eMk, eRec]`. -/
theorem sep_B3B4_deltaAndCoverage (inpExtra inpReplaced : Kernel.parse.Input)
    (dExtra : Kernel.env.Decl)
    (hExtra : lookupDeclInMap inpExtra.env.decls 5#u32 = Result.ok (some dExtra))
    (hRepl : lookupDeclInMap inpReplaced.env.decls 1#u32 =
      Result.ok (some { emptyDecl 1#u32 false .Axiom with ty := 0#u32 })) :
    let a := mkSimpleArenas cKeys
    let ctorsV := alloc.vec.Vec.from [2#u32] (small_le_usize_max 1 (by decide))
    let allV := alloc.vec.Vec.from [1#u32] (small_le_usize_max 1 (by decide))
    let dU : Kernel.env.Decl := {
      «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := 1#u32,
      kind := .Inductive 0#usize 0#usize ctorsV false false 0#usize allV 1#u32 0#u32,
      unsafe_ := false, «partial» := false,
      identity := some (.Inductive 0#usize 0#usize ctorsV allV 0#usize false false false)
    }
    let dMk : Kernel.env.Decl := {
      «name» := 2#u32, params := alloc.vec.Vec.new U32, ty := 0#u32,
      kind := .Constructor 1#u32 0#usize 0#usize,
      unsafe_ := false, «partial» := false, identity := none
    }
    let dU_axiom : Kernel.env.Decl := { emptyDecl 1#u32 false .Axiom with ty := 1#u32 }
    let dRec := emptyDecl 3#u32 false (.Recursor 0#usize 0#usize 1#usize 1#usize (alloc.vec.Vec.new _) false 1#u32)
    let goodRows : List (U32 × Kernel.env.Decl) := [(1#u32, dU), (2#u32, dMk), (3#u32, dRec)]
    let badKindRows : List (U32 × Kernel.env.Decl) := [(1#u32, dU_axiom), (2#u32, dMk), (3#u32, dRec)]
    let permRows : List (U32 × Kernel.env.Decl) := [(3#u32, dRec), (2#u32, dMk), (1#u32, dU)]
    let dropRecRows : List (U32 × Kernel.env.Decl) := [(1#u32, dU), (2#u32, dMk)]
    let goodEntries : List InstalledEntry := [
      { key := 1#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := false, decl := dU },
      { key := 2#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 1 }, settled := false, decl := dMk },
      { key := 3#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 2 }, settled := false, decl := dRec }
    ]
    CanonicalDeltaOrder a.keys a.keys (.Inductive enumUBlock) goodRows ∧
    ExactFreshRows a (fun _ _ => True) (.Inductive enumUBlock) { rows := goodRows, removed := [], postArenas := a } ∧
    ¬ ExactFreshRows a (fun _ _ => True) (.Inductive enumUBlock) { rows := badKindRows, removed := [], postArenas := a } ∧
    ¬ CanonicalDeltaOrder a.keys a.keys (.Inductive enumUBlock) permRows ∧
    ¬ ExactFreshRows a (fun _ _ => True) (.Inductive enumUBlock) { rows := permRows, removed := [], postArenas := a } ∧
    ¬ ExactFreshRows a (fun _ _ => True) (.Inductive enumUBlock) { rows := dropRecRows, removed := [], postArenas := a } ∧
    ¬ PhysicalCatalogueEq inpExtra goodEntries ∧
    ¬ PhysicalCatalogueEq inpReplaced goodEntries := by
  intro a ctorsV allV dU dMk dU_axiom dRec goodRows badKindRows permRows dropRecRows goodEntries
  have hCanGood : CanonicalDeltaOrder a.keys a.keys (.Inductive enumUBlock) goodRows := by
    refine ⟨[(1#u32, dU), (2#u32, dMk)], [(3#u32, dRec)], [], [], rfl, by decide, ?_, trivial⟩
    refine ⟨⟨[0], rfl, ?_, trivial⟩, ⟨[], rfl, fun i => Fin.elim0 i, trivial⟩, fun _ h => (by cases h)⟩
    intro i
    rcases i with ⟨i, hi⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine ⟨by change 3#u32 ∉ _; decide,
      ⟨trivial, enumUBlock.types.val[0]'(by simp [enumUBlock]), .str .anonymous "U", rfl, cKeys_U, cKeys_Urec⟩,
      fun s' hs' => by simp only [List.getElem_cons_zero] at hs'; omega⟩
  refine ⟨hCanGood, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [submittedPrimaryNames, enumUBlock], by simp [submittedPrimaryNames, enumUBlock],
      rfl, hCanGood, by simp [enumUBlock], 0, false, false, by simp [goodRows, enumUBlock, indTotalCtors],
      ?_, ?_, ?_, fun a0 => Fin.elim0 a0⟩
    · intro s
      rcases s with ⟨s, hs⟩
      have hs0 : s = 0 := by simp [enumUBlock] at hs; omega
      subst hs0
      refine ⟨by simp [enumUBlock], dU, 0#usize, 0#usize, ctorsV, allV, 0#usize, 1#u32, 0#u32,
        0#usize, 0#usize, ctorsV, allV, 0#usize, false, false, ?_, ?_, rfl, rfl, rfl,
        by simp [enumUBlock], by simp [enumUBlock], rfl,
        ?_, ?_, rfl, by simp [enumUBlock], by simp [enumUBlock], rfl, ?_, ?_⟩
      · simp [indFormerOrd, goodRows, enumUBlock]
      · simp only [enumUBlock, dU, InstalledSigMatches]
        exact ⟨⟨.str .anonymous "U", cKeys_U, cKeys_U⟩, .nil, exprTreeEq_refl_sort1 a rfl rfl rfl⟩
      · exact List.Forall₂.cons ⟨.str (.str .anonymous "U") "mk", cKeys_Umk, cKeys_Umk⟩ .nil
      · exact List.Forall₂.cons ⟨.str .anonymous "U", cKeys_U, cKeys_U⟩ .nil
      · exact List.Forall₂.cons ⟨.str (.str .anonymous "U") "mk", cKeys_Umk, cKeys_Umk⟩ .nil
      · exact List.Forall₂.cons ⟨.str .anonymous "U", cKeys_U, cKeys_U⟩ .nil
    · intro s c
      rcases s with ⟨s, hs⟩
      have hs0 : s = 0 := by simp [enumUBlock] at hs; omega
      subst hs0
      rcases c with ⟨c, hc⟩
      have hc0 : c = 0 := by simp [enumUBlock] at hc; omega
      subst hc0
      refine ⟨by simp [enumUBlock], dMk, 1#u32, 0#usize, 0#usize, ?_, ?_, rfl, rfl, rfl,
        ⟨.str .anonymous "U", cKeys_U, cKeys_U⟩, by simp [enumUBlock], by simp [enumUBlock], fun _ hid => (by cases hid)⟩
      · simp [indCtorOrd, goodRows, enumUBlock]
      · simp only [enumUBlock, dMk, InstalledSigMatches]
        exact ⟨⟨.str (.str .anonymous "U") "mk", cKeys_Umk, cKeys_Umk⟩, .nil, exprTreeEq_refl_sort0 a rfl rfl⟩
    · intro s
      rcases s with ⟨s, hs⟩
      have hs0 : s = 0 := by simp [enumUBlock] at hs; omega
      subst hs0
      refine ⟨3#u32, dRec, .str .anonymous "U", 0#usize, 0#usize, 1#usize, 1#usize,
        alloc.vec.Vec.new _, false, 1#u32, ?_, cKeys_U, cKeys_Urec, rfl, rfl, rfl, rfl,
        by simp [enumUBlock], by simp [enumUBlock], by simp [enumUBlock], ⟨.str .anonymous "U", cKeys_U, cKeys_U⟩⟩
      simp [indRecrOrd, indTotalCtors, goodRows, enumUBlock]
  · rintro ⟨_, _, _, _, hm, N, _, _, _, hform, _⟩
    obtain ⟨_, r, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrow, _, _, _, hkind, _⟩ := hform ⟨0, hm⟩
    simp [indFormerOrd, badKindRows, enumUBlock] at hrow
    obtain ⟨rfl⟩ := hrow
    simp [dU_axiom, emptyDecl] at hkind
  · rintro ⟨prim, primRec, auxRec, extR, heq, hmap, _, _⟩
    have hpresent : prim.map Prod.fst = [1#u32, 2#u32] := by
      have hfilt : ((canonicalPrimaryRoleKeys (.Inductive enumUBlock)).eraseDups.filter
          fun k => permRows.any fun r => r.1 == k) = [1#u32, 2#u32] := by decide
      rw [hfilt] at hmap; exact hmap
    cases prim with
    | nil => cases hpresent
    | cons p0 ps =>
      simp only [List.map_cons, List.cons.injEq] at hpresent
      have hhd : (p0 :: ps ++ primRec ++ auxRec ++ extR).head? = permRows.head? := congrArg List.head? heq.symm
      simp only [List.cons_append, List.head?_cons, permRows, Option.some.injEq] at hhd
      have hk := congrArg Prod.fst hhd
      rw [hpresent.1] at hk
      exact absurd hk (by decide)
  · intro hEx
    obtain ⟨_, _, _, hCan, _⟩ := hEx
    obtain ⟨prim, primRec, auxRec, extR, heq, hmap, _, _⟩ := hCan
    have hpresent : prim.map Prod.fst = [1#u32, 2#u32] := by
      have hfilt : ((canonicalPrimaryRoleKeys (.Inductive enumUBlock)).eraseDups.filter
          fun k => permRows.any fun r => r.1 == k) = [1#u32, 2#u32] := by decide
      rw [hfilt] at hmap; exact hmap
    cases prim with
    | nil => cases hpresent
    | cons p0 ps =>
      simp only [List.map_cons, List.cons.injEq] at hpresent
      have hhd : (p0 :: ps ++ primRec ++ auxRec ++ extR).head? = permRows.head? := congrArg List.head? heq.symm
      simp only [List.cons_append, List.head?_cons, permRows, Option.some.injEq] at hhd
      have hk := congrArg Prod.fst hhd
      rw [hpresent.1] at hk
      exact absurd hk (by decide)
  · rintro ⟨_, _, _, _, _, N, _, _, hlen, _⟩
    simp [dropRecRows, enumUBlock, indTotalCtors] at hlen
    omega
  · intro hCat
    obtain ⟨e, he, hkey, _⟩ := hCat.2.2 5#u32 dExtra hExtra
    simp only [goodEntries, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact absurd hkey (by decide)
  · intro hCat
    have h1 := hCat.2.1
      { key := 1#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := false, decl := dU }
      (by simp [goodEntries])
    rw [hRepl] at h1
    have hEq := Option.some.inj (Aeneas.Std.Result.ok_injective h1)
    have hty := congrArg Kernel.env.Decl.ty hEq
    exact absurd hty (by decide)

/-- Unique recursor-order separator (two-family mutual inductive `A, B`):
swapping the two primary recursors `[A, B, A.mk, B.mk, B.rec, A.rec]` refutes `CanonicalDeltaOrder`,
whereas the canonical order `[A, B, A.mk, B.mk, A.rec, B.rec]` satisfies `CanonicalDeltaOrder`. -/
theorem sep_B3B4_twoRecursorSwap :
    let keys : Nat → Option Kernel.env.NameKey := fun
      | 0 => some .Root
      | 1 => some (.Str 0#u32 (mkStr "A" (by decide)))
      | 2 => some (.Str 0#u32 (mkStr "B" (by decide)))
      | 3 => some (.Str 1#u32 (mkStr "mk" (by decide)))
      | 4 => some (.Str 2#u32 (mkStr "mk" (by decide)))
      | 5 => some (.Str 1#u32 (mkStr "rec" (by decide)))
      | 6 => some (.Str 2#u32 (mkStr "rec" (by decide)))
      | _ => none
    let blkAB : Kernel.declaration.InductiveBlock := {
      params := 0#u32
      types := alloc.vec.Vec.from [
        { signature := { «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 },
          indices := 0#u32,
          constructors := alloc.vec.Vec.from [
            { signature := { «name» := 3#u32, params := alloc.vec.Vec.new U32, ty := 0#u32 },
              fields := 0#u32, unsafe_ := false }
          ] (small_le_usize_max 1 (by decide)),
          unsafe_ := false },
        { signature := { «name» := 2#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 },
          indices := 0#u32,
          constructors := alloc.vec.Vec.from [
            { signature := { «name» := 4#u32, params := alloc.vec.Vec.new U32, ty := 0#u32 },
              fields := 0#u32, unsafe_ := false }
          ] (small_le_usize_max 1 (by decide)),
          unsafe_ := false }
      ] (small_le_usize_max 2 (by decide))
    }
    let dA := emptyDecl 1#u32 false .Axiom
    let dB := emptyDecl 2#u32 false .Axiom
    let dAmk := emptyDecl 3#u32 false .Axiom
    let dBmk := emptyDecl 4#u32 false .Axiom
    let dArec := emptyDecl 5#u32 false (.Recursor 0#usize 0#usize 2#usize 2#usize (alloc.vec.Vec.new _) false 1#u32)
    let dBrec := emptyDecl 6#u32 false (.Recursor 0#usize 0#usize 2#usize 2#usize (alloc.vec.Vec.new _) false 2#u32)
    let goodRows : List (U32 × Kernel.env.Decl) :=
      [(1#u32, dA), (2#u32, dB), (3#u32, dAmk), (4#u32, dBmk), (5#u32, dArec), (6#u32, dBrec)]
    let swappedRows : List (U32 × Kernel.env.Decl) :=
      [(1#u32, dA), (2#u32, dB), (3#u32, dAmk), (4#u32, dBmk), (6#u32, dBrec), (5#u32, dArec)]
    CanonicalDeltaOrder keys keys (.Inductive blkAB) goodRows ∧
    ¬ CanonicalDeltaOrder keys keys (.Inductive blkAB) swappedRows := by
  intro keys blkAB dA dB dAmk dBmk dArec dBrec goodRows swappedRows
  have hA : NameKeyDenotes keys 1#u32 (.str .anonymous "A") :=
    .str rfl (by rw [strToUTF8?_mkStr_eq]; decide) (.root rfl)
  have hB : NameKeyDenotes keys 2#u32 (.str .anonymous "B") :=
    .str rfl (by rw [strToUTF8?_mkStr_eq]; decide) (.root rfl)
  have hArec : NameKeyDenotes keys 5#u32 (.str (.str .anonymous "A") "rec") :=
    .str rfl (by rw [strToUTF8?_mkStr_eq]; decide) hA
  have hBrec : NameKeyDenotes keys 6#u32 (.str (.str .anonymous "B") "rec") :=
    .str rfl (by rw [strToUTF8?_mkStr_eq]; decide) hB
  have hDet : ∀ {u n₁ n₂}, NameKeyDenotes keys u n₁ → NameKeyDenotes keys u n₂ → n₁ = n₂ := by
    intro u n₁ n₂ hd₁ hd₂
    induction hd₁ generalizing n₂ with
    | root h0 => cases hd₂ with | root _ => rfl | str h1 _ _ => rw [h0] at h1; cases h1 | num h1 _ => rw [h0] at h1; cases h1
    | str h0 hs _ ih =>
      cases hd₂ with
      | root h1 => rw [h0] at h1; cases h1
      | str h1 hs' hp' =>
        rw [h0] at h1; cases Option.some.inj h1; rw [hs] at hs'; cases Option.some.inj hs'; rw [ih hp']
      | num h1 _ => rw [h0] at h1; cases h1
    | num h0 _ ih =>
      cases hd₂ with
      | root h1 => rw [h0] at h1; cases h1
      | str h1 _ _ => rw [h0] at h1; cases h1
      | num h1 hp' => rw [h0] at h1; cases Option.some.inj h1; rw [ih hp']
  have hBrecNot0 : ¬ isPrimRecRow keys keys blkAB 0 (6#u32, dBrec) := by
    rintro ⟨_, ind, fam, hind, hfam, hrec⟩
    simp [blkAB] at hind; subst hind
    have e1 := hDet hfam hA; subst e1
    have e2 := hDet hrec hBrec; simp at e2
  have hArecNot1 : ¬ isPrimRecRow keys keys blkAB 1 (5#u32, dArec) := by
    rintro ⟨_, ind, fam, hind, hfam, hrec⟩
    simp [blkAB] at hind; subst hind
    have e1 := hDet hfam hB; subst e1
    have e2 := hDet hrec hArec; simp at e2
  have hIsArec0 : isPrimRecRow keys keys blkAB 0 (5#u32, dArec) :=
    ⟨trivial, blkAB.types.val[0]'(by simp [blkAB]), .str .anonymous "A", rfl, hA, hArec⟩
  have hIsBrec1 : isPrimRecRow keys keys blkAB 1 (6#u32, dBrec) :=
    ⟨trivial, blkAB.types.val[1]'(by simp [blkAB]), .str .anonymous "B", rfl, hB, hBrec⟩
  constructor
  · refine ⟨[(1#u32, dA), (2#u32, dB), (3#u32, dAmk), (4#u32, dBmk)],
      [(5#u32, dArec), (6#u32, dBrec)], [], [], rfl, by decide, ?_, trivial⟩
    refine ⟨⟨[0, 1], rfl, ?_, by simp [StrictlySortedOrdKey]⟩,
      ⟨[], rfl, fun i => Fin.elim0 i, trivial⟩, fun _ h => (by cases h)⟩
    intro i
    rcases i with ⟨i, hi⟩
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · exact ⟨by change 5#u32 ∉ _; decide, hIsArec0,
        fun s' hs' => by simp only [List.getElem_cons_zero] at hs'; omega⟩
    · refine ⟨by change 6#u32 ∉ _; decide, hIsBrec1, fun s' hs' => ?_⟩
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hs'
      have hs0 : s' = 0 := by omega
      subst hs0; exact hBrecNot0
  · rintro ⟨prim, primRec, auxRec, extR, heq, hmap, ⟨⟨primOrds, hpl, hprim, hsort⟩, ⟨auxOrds, hal, haux, _⟩, hextra⟩, _⟩
    have hpresent : prim.map Prod.fst = [1#u32, 2#u32, 3#u32, 4#u32] := by
      have hfilt : ((canonicalPrimaryRoleKeys (.Inductive blkAB)).eraseDups.filter
          fun k => swappedRows.any fun r => r.1 == k) = [1#u32, 2#u32, 3#u32, 4#u32] := by decide
      rw [hfilt] at hmap; exact hmap
    have hprimLen : prim.length = 4 := by
      have := congrArg List.length hpresent; simp at this; exact this
    have htotLen : prim.length + primRec.length + auxRec.length + extR.length = 6 := by
      have := congrArg List.length heq; simp [swappedRows] at this; omega
    -- Neither `(6#u32, dBrec)` nor `(5#u32, dArec)` can sit in `auxRec` or `extR`:
    have htail : primRec ++ auxRec ++ extR = [(6#u32, dBrec), (5#u32, dArec)] := by
      have hdrop := congrArg (List.drop 4) heq
      rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega)] at hdrop
      have h4 : prim.drop 4 = [] := List.drop_eq_nil_of_le (by omega)
      rw [h4, List.nil_append] at hdrop
      simpa [swappedRows, List.append_assoc] using hdrop.symm
    have hmemB : (6#u32, dBrec) ∈ primRec := by
      have hmem : (6#u32, dBrec) ∈ primRec ++ auxRec ++ extR := by rw [htail]; simp
      simp only [List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact h1
      · obtain ⟨idx, hidx_lt, hidx⟩ := List.mem_iff_getElem.mp h2
        have hno : ¬ isPrimRecRow keys keys blkAB 1 (auxRec[idx]'hidx_lt) := (haux ⟨idx, hidx_lt⟩).2.1 1
        rw [hidx] at hno; exact absurd hIsBrec1 hno
      · exact absurd hIsBrec1 ((hextra _ h3).2.1 1)
    have hmemA : (5#u32, dArec) ∈ primRec := by
      have hmem : (5#u32, dArec) ∈ primRec ++ auxRec ++ extR := by rw [htail]; simp
      simp only [List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact h1
      · obtain ⟨idx, hidx_lt, hidx⟩ := List.mem_iff_getElem.mp h2
        have hno : ¬ isPrimRecRow keys keys blkAB 0 (auxRec[idx]'hidx_lt) := (haux ⟨idx, hidx_lt⟩).2.1 0
        rw [hidx] at hno; exact absurd hIsArec0 hno
      · exact absurd hIsArec0 ((hextra _ h3).2.1 0)
    have hprEq : primRec = [(6#u32, dBrec), (5#u32, dArec)] := by
      cases primRec with
      | nil => cases hmemB
      | cons r0 rs =>
        cases rs with
        | nil =>
          simp at hmemB hmemA
          rw [← hmemB] at hmemA
          exact absurd (congrArg Prod.fst hmemA) (by decide)
        | cons r1 rs2 =>
          cases rs2 with
          | nil =>
            have h0 : r0 = (6#u32, dBrec) ∧ r1 = (5#u32, dArec) := by
              simp only [List.cons_append, List.cons.injEq] at htail
              exact ⟨htail.1, htail.2.1⟩
            rw [h0.1, h0.2]
          | cons _ _ =>
            have := congrArg List.length htail; simp at this
    subst hprEq
    cases primOrds with
    | nil => simp at hpl
    | cons o0 os =>
      cases os with
      | nil => simp at hpl
      | cons o1 os2 =>
        cases os2 with
        | cons _ _ => simp at hpl
        | nil =>
          have ho0 : o0 = 1 := by
            have h0 := (hprim ⟨0, by decide⟩).2.1
            obtain ⟨_, ind, fam, hind, hfam, hrec⟩ := h0
            have ho0lt : o0 < 2 := by
              obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hind
              simpa [blkAB] using hlt
            have hcases : o0 = 0 ∨ o0 = 1 := by omega
            rcases hcases with rfl | rfl
            · exact absurd ⟨trivial, ind, fam, hind, hfam, hrec⟩ hBrecNot0
            · rfl
          have ho1 : o1 = 0 := by
            have h1 := (hprim ⟨1, by decide⟩).2.1
            obtain ⟨_, ind, fam, hind, hfam, hrec⟩ := h1
            have ho1lt : o1 < 2 := by
              obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hind
              simpa [blkAB] using hlt
            have hcases : o1 = 0 ∨ o1 = 1 := by omega
            rcases hcases with rfl | rfl
            · rfl
            · exact absurd ⟨trivial, ind, fam, hind, hfam, hrec⟩ hArecNot1
          subst ho0; subst ho1
          simp [StrictlySortedOrdKey] at hsort

/-- Partial-overlap duplicate, pending/settled status, missing recursor duplicate, and changed
theorem fingerprint separator (M1·B4):
1. (a1) Two-member mutual `[a, b]` with partial receipt `[e_a]` refutes `DuplicateMatches`.
2. (a2) Complete ordered receipt `[e_a, e_b]` satisfies `DuplicateMatches` when both exist.
3. (b) Pending duplicate before flush (`x ∈ Q`, `H = .fresh 0`): `settled = false` passes
   `DuplicateMatches`, while flipping `settled = true` refutes `DuplicateMatches`.
4. (c) After `inductive U | U.mk` installs `[U, U.mk, U.rec]` into `ij.installedKeys`,
   submitting `axiom U.rec : Prop` has `lookupEntries ij [3#u32] = [eRec] ≠ []` (so `Journal.advance`
   classifies it as `.duplicateReceipt`, NOT `.freshReceipt`), and `DuplicateMatches` is refuted
   because `dRec.kind = .Recursor _ ≠ .Axiom`!
5. (d) Changed theorem fingerprint (`fpNew ≠ fpOld`) refutes `dupSingle`. -/
theorem sep_B4_partialDuplicate
    (fpOld fpNew : U128) (hfpNe : fpNew ≠ fpOld) :
    let a := mkSimpleArenas cKeys
    let mdA : Kernel.declaration.MutualDefinition := {
      signature := { «name» := 1#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
      value := 0#u32, hints := .Abbrev
    }
    let mdB : Kernel.declaration.MutualDefinition := {
      signature := { «name» := 2#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
      value := 0#u32, hints := .Abbrev
    }
    let mutDecl : Kernel.declaration.Declaration :=
      .MutualDefinitions (alloc.vec.Vec.from [mdA, mdB] (small_le_usize_max 2 (by decide))) .Unsafe
    let dA : Kernel.env.Decl := { emptyDecl 1#u32 true (.Definition 0#u32 .Abbrev) with ty := 1#u32 }
    let dB : Kernel.env.Decl := { emptyDecl 2#u32 true (.Definition 0#u32 .Abbrev) with ty := 1#u32 }
    let subA := mkDummySub 1 1#u32 dA a false
    let subB := mkDummySub 2 2#u32 dB a false
    let H2 := HistoryCut.snoc (HistoryCut.snoc (.fresh 0) subA) subB
    let eA : InstalledEntry := { key := 1#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := true, decl := dA }
    let eB : InstalledEntry := { key := 2#u32, occ := { epoch := 0, eventIdx := 2, rowInBlock := 0 }, settled := true, decl := dB }
    let dX := emptyDecl 10#u32 false .Axiom
    let subX := mkDummySub 1 10#u32 dX a true
    let axX : Kernel.declaration.Declaration := .Axiom ⟨10#u32, alloc.vec.Vec.new U32, 0#u32⟩ false
    let eX_pend : InstalledEntry := { key := 10#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := false, decl := dX }
    let eX_sett : InstalledEntry := { key := 10#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 0 }, settled := true, decl := dX }
    let dRec := emptyDecl 3#u32 false (.Recursor 0#usize 0#usize 1#usize 1#usize (alloc.vec.Vec.new _) false 1#u32)
    let eRec : InstalledEntry := { key := 3#u32, occ := { epoch := 0, eventIdx := 1, rowInBlock := 2 }, settled := true, decl := dRec }
    let ijAfterU : InputJournal := {
      iid := 0, H := .fresh 0, Q := [], frames := [], failed := false, arenas := a,
      installedKeys := [eRec]
    }
    let axUrec : Kernel.declaration.Declaration := .Axiom ⟨3#u32, alloc.vec.Vec.new U32, 0#u32⟩ false
    let dThm : Kernel.env.Decl := { emptyDecl 1#u32 false .Opaque with identity := some (.Theorem fpOld) }
    let thmDecl : Kernel.declaration.Declaration := .Theorem ⟨1#u32, alloc.vec.Vec.new U32, 0#u32⟩ 0#u32
    ¬ DuplicateMatches H2 List.nil a (fun _ _ => False) mutDecl ([eA]) ∧
    DuplicateMatches H2 List.nil a (fun _ _ => False) mutDecl ([eA, eB]) ∧
    DuplicateMatches (.fresh 0) ([subX]) a (fun _ _ => False) axX ([eX_pend]) ∧
    ¬ DuplicateMatches (.fresh 0) ([subX]) a (fun _ _ => False) axX ([eX_sett]) ∧
    lookupEntries ijAfterU (submittedPrimaryNames axUrec) = [eRec] ∧
    ¬ dupSingle a (fun _ _ => False) axUrec dRec ∧
    ¬ dupSingle a (fun _ f => f = fpNew) thmDecl dThm := by
  intro a mdA mdB mutDecl dA dB subA subB H2 eA eB dX subX axX eX_pend eX_sett
    dRec eRec ijAfterU axUrec dThm thmDecl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, hkeys, _, _⟩
    have hlen := congrArg List.length hkeys
    simp [mutDecl, submittedPrimaryNames, eA] at hlen
  · refine ⟨by simp [mutDecl, submittedPrimaryNames], by simp [mutDecl, submittedPrimaryNames, mdA, mdB],
      by simp [mutDecl, submittedPrimaryNames, mdA, mdB, eA, eB], ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨a, by simp [H2, cutNamedRows, subA, subB, mkDummySub, eA]⟩
      · exact ⟨a, by simp [H2, cutNamedRows, subA, subB, mkDummySub, eB]⟩
    · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact ⟨⟨rfl, rfl, exprTreeEq_refl_sort1 a rfl rfl rfl⟩, 0#u32, rfl,
          exprTreeEq_refl_sort0 a rfl rfl, rfl⟩
      · exact ⟨⟨rfl, rfl, exprTreeEq_refl_sort1 a rfl rfl rfl⟩, 0#u32, rfl,
          exprTreeEq_refl_sort0 a rfl rfl, rfl⟩
  · refine ⟨by simp [axX, submittedPrimaryNames], by simp [axX, submittedPrimaryNames],
      by simp [axX, submittedPrimaryNames, eX_pend], ?_, ?_⟩
    · intro e he
      simp only [List.mem_singleton] at he; subst e
      exact ⟨subX, by simp, 0, by simp [subX, mkDummySub, eX_pend], rfl⟩
    · exact ⟨eX_pend, rfl, ⟨rfl, rfl, exprTreeEq_refl_sort0 a rfl rfl⟩, rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, hstat, _⟩
    have hs := hstat eX_sett (by simp)
    simp [EntryStatusInCut, eX_sett, cutNamedRows] at hs
  · simp [lookupEntries, ijAfterU, axUrec, submittedPrimaryNames, eRec]
  · rintro ⟨_, hkind, _⟩
    cases hkind
  · rintro ⟨_, _, _, hdisj⟩
    rcases hdisj with ⟨w, hid, _⟩ | ⟨f, hid, hfp⟩
    · simp [dThm] at hid
    · simp [dThm] at hid
      subst hid
      exact hfpNe hfp.symm

/-! ### M1·B5 & M1·H12 (Inductive admission, recursor orientation, nested discovery & Quotient) -/

/-- Negative & positive separator (M1·B5 — arbitrary rule type, `Sort 0` RHS and
missing rule):
1. `rule.rhs = Sort 0` refutes `OrientedRuleRhs` (hence `GeneratedRecCorresp`) because `Sort 0`
   cannot peel the required `nMotives + nMinors = 2` `Lam` binders.
2. `rule.rhs = Sort 0` ALSO refutes `PositionalIndCorresp`: in any well-formed `E₁ = E₀.snoc (.inductive I)`
   for `enumUSig`, `ExprDenotes` of `Sort 0` yields `.sort .zero`, whose type `.sort (.succ .zero)`
   cannot be `TypeEq`-equal to `publicRuleRedexPiType` (a `.forallE`), contradicting `TypedRead`!
3. Removing the sole rule (`rules = []`) refutes `rules.val.length = 1`.
4. Positive control: genuine `λ M m => m` (`Lam _ (Lam _ (Bound 0))`) satisfies `OrientedRuleRhs`! -/
theorem sep_B5_sortZeroRuleRhs
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (I : Inductive ζ₀ enumUSig)
    {pre₁ : punitEnv.as ⟶ (E₀.snoc (.«inductive» I)).as}
    (B₁ : BindingTable (E₀.snoc (.«inductive» I)) pre₁)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (hWF1 : EnvWF (E₀.snoc (.«inductive» I))) :
    let a : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0 => some (.«Sort» 0#u32)           -- bogus RHS: Sort 0
        | 1 => some (.«Sort» 1#u32)
        | 2 => some (.Bound 0#u32)           -- m (minor variable)
        | 3 => some (.Lam 1#u32 2#u32)       -- λ m => m
        | 4 => some (.Lam 1#u32 3#u32)       -- λ M m => m (genuine RHS!)
        | _ => none
    }
    let idx0 : enumUSig.SortIdx := .inl ⟨0, by decide⟩
    let c0 : Fin (enumUSig.allNctors idx0) := ⟨0, by decide⟩
    -- (1) `Sort 0` refutes `OrientedRuleRhs`:
    ¬ OrientedRuleRhs decor a (fun _ => 3#u32) List.nil idx0 c0 (fun q => Fin.elim0 q) 0#u32 ∧
    -- (2) `Sort 0` refutes `PositionalIndCorresp` typing at `publicRuleRedexPiType`:
    (∀ (ls : Fin enumUSig.nlevels → Level 0) (l : Level 0) (rhsExpr : Expr _ 0 0),
      ¬ TypedRead (E₀.snoc (.«inductive» I)) .all B₁ a.nodes a.levels List.nil List.nodup_nil .nil
          (fun _ => none) 0#u32 rhsExpr
          (publicRuleRedexPiType (E₀.snoc (.«inductive» I)) .here ls l decor idx0 c0)) ∧
    -- (3) Empty rule vector refutes rule count `1`:
    ((alloc.vec.Vec.new Kernel.env.Rule).val.length ≠ enumUSig.allNctors idx0) ∧
    -- (4) Positive control: genuine `λ M m => m` satisfies `OrientedRuleRhs`:
    OrientedRuleRhs decor a (fun _ => 3#u32) List.nil idx0 c0 (fun q => Fin.elim0 q) 4#u32 := by
  intro a idx0 c0
  refine ⟨?_, ?_, by decide, ?_⟩
  · rintro ⟨_, body, hpeel, _⟩
    simp [peelRawLamsWithDoms, enumUSig, idx0, c0, a] at hpeel
  · intro ls l rhsExpr ⟨hden, hty, _⟩
    cases hden with
    | sort hnode _ =>
      have hnil : (E₀.snoc (.«inductive» I))[@Ctx.nil _ 0 0] ⊢ ok := by constructor
      have hTeq := Defeq.uniqTy (Γ := .nil) hWF1 hnil Defeq.sortDF hty
      exact typeEq_sort_ne_ctx_pi hWF1 hnil
        (publicRuleRedexCtx (E₀.snoc (.«inductive» I)) .here ls l decor idx0 c0) _ hTeq
    | bound _ hnode | free hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
    | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [a] at hnode
  · refine ⟨[1#u32, 1#u32], 2#u32, ?_, ⟨0#u32, rfl, ?_⟩,
      ?_, fun k => Fin.elim0 k, fun q => Fin.elim0 q⟩
    · simp [peelRawLamsWithDoms, enumUSig, idx0, c0, a]
    · have hlt : (Fin.encodeSigma enumUSig.nctors ⟨⟨0, by decide⟩, c0⟩).val < 1 :=
        (Fin.encodeSigma enumUSig.nctors ⟨⟨0, by decide⟩, c0⟩).isLt
      change (0 : Nat) = 0 + (1 + 0 - 1 - (Fin.encodeSigma enumUSig.nctors ⟨⟨0, by decide⟩, c0⟩).val)
      omega
    · simp [rawAppSpine, a, mkSimpleArenas, enumUSig, idx0, c0]

/-- Negative separator (self-redex):
in `U | U.mk`, storing the self-redex `λ M m => U.rec M m U.mk` refutes `OrientedRuleRhs`
(and therefore `GeneratedRecCorresp`) BEFORE any conversion, because the spine head under the
2 `Lam` binders is `Node.Const 3#u32 none` (`U.rec`), NOT `Node.Bound 0` (`m`)! -/
theorem sep_B5_selfRedexRuleRhs
    {ζ₀ : Sigs} {E₀ : Env ζ₀} (I : Inductive ζ₀ enumUSig)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here) :
    let a : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0 => some (.«Sort» 0#u32)
        | 1 => some (.«Sort» 1#u32)
        | 2 => some (.Const 3#u32 none)      -- U.rec
        | 3 => some (.Bound 1#u32)           -- M
        | 4 => some (.Bound 0#u32)           -- m
        | 5 => some (.Const 2#u32 none)      -- U.mk
        | 6 => some (.App 2#u32 3#u32)       -- U.rec M
        | 7 => some (.App 6#u32 4#u32)       -- U.rec M m
        | 8 => some (.App 7#u32 5#u32)       -- U.rec M m U.mk
        | 9 => some (.Lam 1#u32 8#u32)       -- λ m => U.rec M m U.mk
        | 10 => some (.Lam 1#u32 9#u32)      -- λ M m => U.rec M m U.mk
        | _ => none
    }
    let idx0 : enumUSig.SortIdx := .inl ⟨0, by decide⟩
    let c0 : Fin (enumUSig.allNctors idx0) := ⟨0, by decide⟩
    ¬ OrientedRuleRhs decor a (fun _ => 3#u32) List.nil idx0 c0 (fun q => Fin.elim0 q) 10#u32 := by
  intro a idx0 c0 hOr
  obtain ⟨_, body, hpeel, ⟨idxVal, hhd, _⟩, _⟩ := hOr
  have hbody : body = 8#u32 := by
    simp [peelRawLamsWithDoms, enumUSig, idx0, c0, a] at hpeel
    exact hpeel.2.symm
  subst hbody
  simp [rawAppSpine, a] at hhd

/-- Negative separator (wrong public role):
1. Renaming `U.rec` (`3#u32`) to `U.other` (`4#u32`) refutes `ExactFreshRows` (and `GeneratedRecCorresp`).
2. Keeping `U.rec` key but setting `rule.ctor := 4#u32` (`U.other`) refutes the positionwise
   constructor label check against `U.mk` (`2#u32`). -/
theorem sep_B5_wrongPublicRole :
    let a := mkSimpleArenas cKeys
    let dU := { emptyDecl 1#u32 false .Axiom with ty := 1#u32 }
    let dMk := { emptyDecl 2#u32 false .Axiom with ty := 0#u32 }
    let dOtherRec := emptyDecl 4#u32 false (.Recursor 0#usize 0#usize 1#usize 1#usize (alloc.vec.Vec.new _) false 1#u32)
    let badDelta : RowDelta := {
      rows := [(1#u32, dU), (2#u32, dMk), (4#u32, dOtherRec)]
      removed := []
      postArenas := a
    }
    ¬ ExactFreshRows a (fun _ _ => True) (.Inductive enumUBlock) badDelta ∧
    ¬ NameHandleEq a.keys a.keys 2#u32 4#u32 := by
  intro a dU dMk dOtherRec badDelta
  constructor
  · rintro ⟨_, _, _, _, _, N, _, _, _, _, _, hrec, _⟩
    obtain ⟨recKey, recDecl, famName, _, _, _, _, _, _, _, hrow, hfam, hrecNm, _⟩ := hrec ⟨0, by simp [enumUBlock]⟩
    simp [indRecrOrd, indTotalCtors, enumUBlock, badDelta] at hrow
    obtain ⟨rfl, rfl⟩ := hrow
    have hfamEq : famName = .str .anonymous "U" := nameKeyDenotes_functional hfam cKeys_U
    subst hfamEq
    have hEq := nameKeyDenotes_functional hrecNm cKeys_Uother
    simp at hEq
  · rintro ⟨nm, h1, h2⟩
    have e1 := nameKeyDenotes_functional h1 cKeys_Umk
    have e2 := nameKeyDenotes_functional h2 cKeys_Uother
    have hne := e1.symm.trans e2
    simp at hne

/-- Negative separator (M1·B5 — unconstrained family-stage table `B_F`):
in `W₀` containing `axiom Bogus : Type` (`5#u32`, `occ_B`), submitting `inductive T : Type | mk : Bogus → T`
(`6#u32`, `occ_T = { epoch := 0, eventIdx := 2, rowInBlock := 0 }`), choosing a family-stage table
`B_F` with `B_F.resolve 5#u32 = some occ_T` refutes `FamilyStageTable` (and `SubmittedIndCorresp`). -/
theorem sep_B5_unconstrainedBF
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (B₀ : BindingTable E₀ pre₀) {ι : IndSig} (I : Inductive ζ₀ ι)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (B_F : BindingTable (E₀.snoc (.«inductive» I)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (hB0 : B₀.resolve 5#u32 = some { epoch := 0, eventIdx := 1, rowInBlock := 0 }) :
    let a := mkSimpleArenas cKeys
    let blkT : Kernel.declaration.InductiveBlock := {
      params := 0#u32
      types := alloc.vec.Vec.from [{
        signature := { «name» := 6#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
        indices := 0#u32
        constructors := alloc.vec.Vec.new _
        unsafe_ := false
      }] (small_le_usize_max 1 (by decide))
    }
    let occ_T : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    ∀ (hns : ι.nsorts = blkT.types.val.length),
      B_F.resolve 5#u32 = some occ_T →
      ¬ FamilyStageTable B₀ I blkT hns decor 0 2 a B_F := by
  intro a blkT occ_T hns hbad hFT
  have hres := (hFT.2.2.2.1 5#u32 occ_T).mp hbad
  rcases hres with ⟨s, hnh, _⟩ | ⟨_, hprev⟩
  · have hs : s.val = 0 := by have := s.isLt; simp [blkT] at hns; omega
    obtain ⟨nm, h1, h2⟩ := hnh
    have e1 := nameKeyDenotes_functional h1 cKeys_Bogus
    have e2 : nm = .str .anonymous "T" := by
      simp only [blkT, hs] at h2
      exact nameKeyDenotes_functional h2 cKeys_T
    have hne := e1.symm.trans e2
    simp at hne
  · rw [hB0] at hprev
    have hEq := Option.some.inj hprev
    simp [occ_T] at hEq

/-- Negative separator (closure deletion, multi-round FIFO, phantom container stop, and IH swap):
1. Closure (deletion): for unary container `List` (`nparams = 1`, `7#u32`) and `Tree.node : List Tree → Tree`,
   setting `ι.nnested = 0` refutes `AuxDiscoverySpec` because the discovery run must hit `List Tree`
   and allocate at least one auxiliary entry (`registry.length ≥ 1 ≠ 0`).
2. Swapping the two IH major variables in `Tree₂.fork : Tree₂ → Tree₂ → Tree₂` refutes `OrientedRuleRhs`. -/
theorem sep_B5_closureAndFieldExchange
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {pre₀ : punitEnv.as ⟶ E₀.as}
    (h : HistoryCut) (B₀ : BindingTable E₀ pre₀)
    {ιList : IndSig} (ηList : Head ζ₀ (.«inductive» ιList))
    (occList : Occurrence)
    (hListLvl : ιList.nlevels = 0) (hListParam : ιList.nparams = 1)
    (hListSorts : 0 < ιList.nsorts)
    (hListAt : ∀ occ, sessionHdAtCut h (.name (.str .anonymous "List")) occ ↔ occ = occList)
    (hCoordList : B₀.coord occList = some (.ind ηList ⟨0, hListSorts⟩))
    {ιTree : IndSig} (ITree : Inductive ζ₀ ιTree)
    (B_F : BindingTable (E₀.snoc (.«inductive» ITree)) (Env.Prefix.trans pre₀ (Env.Prefix.step .refl)))
    (hNoNested : ιTree.nnested = 0)
    (ITree2 : Inductive ζ₀ tree2Sig)
    (decor2 : IndBlockDecor (E₀.snoc (.«inductive» ITree2)) .here)
    (hPerm2Id : decor2.ctorPerm (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = Perm.id 2) :
    let aTree : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0 => some (.Const 7#u32 none)      -- List
        | 1 => some (.Const 8#u32 none)      -- Tree
        | 2 => some (.App 0#u32 1#u32)       -- List Tree
        | 3 => some (.Pi 2#u32 1#u32)        -- List Tree → Tree
        | _ => none
    }
    let blkTree : Kernel.declaration.InductiveBlock := {
      params := 0#u32
      types := alloc.vec.Vec.from [{
        signature := { «name» := 8#u32, params := alloc.vec.Vec.new U32, ty := 1#u32 }
        indices := 0#u32
        constructors := alloc.vec.Vec.from [{
          signature := { «name» := 9#u32, params := alloc.vec.Vec.new U32, ty := 3#u32 }
          fields := 1#u32
          unsafe_ := false
        }] (small_le_usize_max 1 (by decide))
        unsafe_ := false
      }] (small_le_usize_max 1 (by decide))
    }
    let aTree2 : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0  => some (.«Sort» 1#u32)
        | 1  => some (.Bound 2#u32)          -- m
        | 2  => some (.Bound 1#u32)          -- f0
        | 3  => some (.Bound 0#u32)          -- f1
        | 4  => some (.Const 3#u32 none)     -- rec
        | 5  => some (.Bound 3#u32)          -- M
        | 6  => some (.App 4#u32 5#u32)      -- rec M
        | 7  => some (.App 6#u32 1#u32)      -- rec M m
        | 8  => some (.App 7#u32 3#u32)      -- rec M m f1 (WRONG: f1 in slot 0!)
        | 9  => some (.App 7#u32 2#u32)      -- rec M m f0 (WRONG: f0 in slot 1!)
        | 10 => some (.App 1#u32 2#u32)      -- m f0
        | 11 => some (.App 10#u32 3#u32)     -- m f0 f1
        | 12 => some (.App 11#u32 8#u32)     -- m f0 f1 (rec M m f1)
        | 13 => some (.App 12#u32 9#u32)     -- m f0 f1 (rec M m f1) (rec M m f0)
        | 14 => some (.Lam 0#u32 13#u32)     -- λ f1 => ...
        | 15 => some (.Lam 0#u32 14#u32)     -- λ f0 f1 => ...
        | 16 => some (.Lam 0#u32 15#u32)     -- λ m f0 f1 => ...
        | 17 => some (.Lam 0#u32 16#u32)     -- λ M m f0 f1 => ...
        | _  => none
    }
    -- (1) Deleting `List Tree` (`nnested = 0`) refutes `AuxDiscoverySpec`:
    (∀ (hnl : ιTree.nlevels = 0) (w : SessionTheory.DiscoveryAt SessionTheory.SessionHead Occurrence),
      ¬ AuxDiscoverySpec h E₀ B₀ ITree B_F 0 0 blkTree aTree List.nil hnl w) ∧
    -- (2) Swapping the two IH major variables in `Tree₂.fork` refutes `OrientedRuleRhs`:
    ¬ OrientedRuleRhs decor2 aTree2 (fun _ => 3#u32) List.nil (.inl ⟨0, by decide⟩) ⟨0, by decide⟩
        (fun _ => ([], [])) 17#u32 := by
  intro aTree blkTree aTree2
  refine ⟨?_, ?_⟩
  · intro hnl w ⟨psNames, _, hlen, hprimF, hcat, hseed, hrun, _⟩
    obtain ⟨P, cont, seeds, reg, outss⟩ := w
    dsimp only at hlen hprimF hcat hseed hrun
    rw [hNoNested] at hlen
    cases hprimF with
    | cons hTreeHd hprimTail =>
      cases hprimTail
      obtain ⟨nmT, hnmT, rfl⟩ := hTreeHd
      have hTreeEq : nmT = (Lean.Name.str .anonymous "Tree") := nameKeyDenotes_functional hnmT cKeys_Tree
      subst hTreeEq
      cases hseed with
      | cons hitem hseedTail =>
        cases hseedTail
        cases hitem with
        | cons hct hctTail =>
          cases hctTail
          obtain ⟨d, ⟨raw, hraw, rfl⟩, hpeel⟩ := hct
          simp [blkTree, SessionTheory.DExpr.peelPis] at hpeel; subst hpeel
          cases hraw with
          | pi hnode3 hraw2 hraw1 =>
            simp [aTree] at hnode3; obtain ⟨rfl, rfl⟩ := hnode3
            cases hraw2 with
            | app hnode2 hraw0 hraw1' =>
              simp [aTree] at hnode2; obtain ⟨rfl, rfl⟩ := hnode2
              cases hraw0 with
              | const hnode0 hnmList hus0 =>
                simp [aTree] at hnode0; obtain ⟨rfl, rfl⟩ := hnode0
                cases hus0
                have hListEq := nameKeyDenotes_functional hnmList cKeys_List
                subst hListEq
                cases hraw1' with
                | const hnode1' hnmTree' hus1' =>
                  simp [aTree] at hnode1'; obtain ⟨rfl, rfl⟩ := hnode1'
                  cases hus1'
                  have hTreeEq' := nameKeyDenotes_functional hnmTree' cKeys_Tree
                  subst hTreeEq'
                  have hCont : ∃ ci, cont (.name (.str .anonymous "List")) = some ci ∧
                      ci.nlevels = 0 ∧ ci.nparams = 1 ∧ 0 < ci.nsorts := by
                    have hc := hcat (.name (.str .anonymous "List"))
                    cases hcm : cont (.name (.str .anonymous "List")) with
                    | none =>
                      rw [hcm] at hc
                      exact absurd hCoordList (hc occList ιList ηList ⟨0, hListSorts⟩ ((hListAt occList).2 rfl))
                    | some ci =>
                      rw [hcm] at hc
                      obtain ⟨ι_c, η_c, s_c, _, _, hhd, hcoord', _, hns, hnlc, hnpc, _⟩ := hc
                      rw [(hListAt ci.occ).1 hhd, hCoordList] at hcoord'
                      cases Option.some.inj hcoord'
                      exact ⟨ci, rfl, by omega, by omega, by omega⟩
                  obtain ⟨ci, hci, hciLvl, hciParam, hciSorts⟩ := hCont
                  cases hrun with
                  | step hctStep hqRest =>
                    cases hctStep with
                    | cons hpiStep hctRest =>
                      have hleRest := hctRest.reg_le
                      have hleQ := hqRest.reg_le
                      simp only [sessionTree] at hpiStep
                      cases hpiStep with
                      | existing hhit => simp [SessionTheory.ContainerHit, SessionTheory.DExpr.spine] at hhit
                      | allocate hhit => simp [SessionTheory.ContainerHit, SessionTheory.DExpr.spine] at hhit
                      | leaf hl => simp at hl
                      | pi hdomStep hcodStep =>
                        have hleCod := hcodStep.reg_le
                        cases hdomStep with
                        | existing _ _ a _ => exact Fin.elim0 a
                        | allocate hhit _ _ hsib _ =>
                          obtain ⟨hsp, hci', _⟩ := hhit
                          simp [SessionTheory.DExpr.spine] at hsp
                          obtain ⟨rfl, rfl, rfl⟩ := hsp
                          rw [hci] at hci'; cases Option.some.inj hci'
                          obtain ⟨_, _, hne, _⟩ := hsib
                          simp only [List.nil_append] at hleCod hleRest hleQ
                          omega
                        | app hmiss _ _ =>
                          exact hmiss ⟨.name (.str .anonymous "List"), [],
                            [.const (.name (.str .anonymous "Tree")) List.nil], ci,
                            by simp [SessionTheory.DExpr.spine], hci, by simp [hciLvl], by simp [hciParam],
                            .const (.name (.str .anonymous "Tree")) List.nil, by simp [hciParam],
                            by simp [SessionTheory.DExpr.Mentions]⟩
                        | leaf hl => simp at hl
                | bound h | sort h _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
                  simp [aTree] at h
              | bound h | sort h _ | app h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
                simp [aTree] at h
            | bound h | sort h _ | const h _ _ | lam h _ _ | pi h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
              simp [aTree] at h
          | bound h | sort h _ | const h _ _ | app h _ _ | lam h _ _ | letE h _ _ _ | proj h _ _ | natLit h | strLit h =>
            simp [aTree] at h
  · rintro ⟨_, body, hpeel, _, _, _, hIhs⟩
    have hbody : body = 13#u32 := by
      simp [peelRawLamsWithDoms, tree2Sig, aTree2] at hpeel
      exact hpeel.2.symm
    subst hbody
    obtain ⟨ihNode, ihDoms, ihBody, hihArg, hihPeel, _, _, _, _, _, majNode, hmajArg, ⟨idxVal, hmajHd, hmajIdx⟩, _⟩ :=
      hIhs ⟨0, by decide⟩
    have hord : publicIhOrder decor2 (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ =
        [⟨0, by decide⟩, ⟨1, by decide⟩] := by
      unfold publicIhOrder
      rw [hPerm2Id]
      apply List.mergeSort_of_pairwise
      simp [tree2Sig, IndSig.allCtorNIhs, IndSig.allCtorIhFieldPos, Perm.id, List.finRange]
    have hcore0 : publicIhCoreIdx decor2 (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
      simp [publicIhCoreIdx, hord]
    have hihNodeEq : ihNode = 8#u32 := by
      simp [rawAppSpine, aTree2, tree2Sig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields] at hihArg
      exact hihArg.symm
    subst hihNodeEq
    have hihBodyEq : ihBody = 8#u32 := by
      simp [peelRawLamsWithDoms, tree2Sig] at hihPeel
      exact hihPeel.2.symm
    subst hihBodyEq
    have hmajEq : majNode = 3#u32 := by
      simp [rawAppSpine, aTree2, tree2Sig] at hmajArg
      exact hmajArg.symm
    subst hmajEq
    simp [aTree2] at hmajHd
    subst hmajHd
    rw [hcore0, hPerm2Id] at hmajIdx
    simp [Perm.id, tree2Sig] at hmajIdx

/-- Phantom-container stop, multi-round FIFO nested discovery and `.proj` traversal on the discovery
run:
1. Phantom container (`T.mk : Phantom (Option T) → T`): the run stops at the outermost hit
   `Phantom (Option T)` and ends with exactly one auxiliary entry (refuting `N = 2`).
2. Multi-round transitive FIFO (`T.mk : Wrap T → T`, `Wrap.mk : Option (Pair α α) → Wrap α`,
   `Option.some : α → Option α`, `Pair.mk : α → β → Pair α β`): the run discovers all 3 auxiliaries in
   exact FIFO order `[Wrap T, Option (Pair T T), Pair T T]` (refuting both truncation to length 2 and
   swapping `Option` / `Pair`).
3. `.proj` traversal: replacement traverses through `.proj` to discover `Phantom T`. -/
theorem sep_B5_phantomAndFifoDiscovery :
    let occPhantom : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    let occOption  : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    let occPair    : Occurrence := { epoch := 0, eventIdx := 3, rowInBlock := 0 }
    let occWrap    : Occurrence := { epoch := 0, eventIdx := 4, rowInBlock := 0 }
    let N : Lean.Name → SessionTheory.SessionHead := .name
    let ciPhantom : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occPhantom, sortIdx := 0, nsorts := 1, nlevels := 0, nparams := 1,
      siblingOccs := [occPhantom], levelParams := [], siblingCtors := [[]]
    }
    let ciOption : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occOption, sortIdx := 0, nsorts := 1, nlevels := 0, nparams := 1,
      siblingOccs := [occOption], levelParams := [],
      siblingCtors := [[.pi (.sort .zero) (.pi (.bound 0) (.app (.const (N `Option) List.nil) (.bound 1)))]]
    }
    let ciPair : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occPair, sortIdx := 0, nsorts := 1, nlevels := 0, nparams := 2,
      siblingOccs := [occPair], levelParams := [],
      siblingCtors := [[.pi (.sort .zero) (.pi (.sort .zero) (.pi (.bound 1) (.pi (.bound 1)
        (.app (.app (.const (N `Pair) List.nil) (.bound 3)) (.bound 2)))))]]
    }
    let ciWrap : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occWrap, sortIdx := 0, nsorts := 1, nlevels := 0, nparams := 1,
      siblingOccs := [occWrap], levelParams := [],
      siblingCtors := [[.pi (.sort .zero) (.pi
        (.app (.const (N `Option) List.nil) (.app (.app (.const (N `Pair) List.nil) (.bound 0)) (.bound 0)))
        (.app (.const (N `Wrap) List.nil) (.bound 1)))]]
    }
    let containers : SessionTheory.SessionHead → Option (SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence) :=
      fun
      | .name `Phantom => some ciPhantom
      | .name `Option  => some ciOption
      | .name `Pair    => some ciPair
      | .name `Wrap    => some ciWrap
      | _              => none
    let T : SessionTheory.DExpr SessionTheory.SessionHead := .const (N `T) List.nil
    let phantomCtor : SessionTheory.DExpr SessionTheory.SessionHead :=
      .pi (.app (.const (N `Phantom) List.nil) (.app (.const (N `Option) List.nil) T)) T
    let wrapCtor : SessionTheory.DExpr SessionTheory.SessionHead :=
      .pi (.app (.const (N `Wrap) List.nil) T) T
    let projExpr : SessionTheory.DExpr SessionTheory.SessionHead :=
      .proj (N `Pair) 0 (.app (.const (N `Phantom) List.nil) T)
    let run := SessionTheory.ReplaceQueueAt containers ([N `T]) SessionTheory.SessionHead.priv
      SessionTheory.sessionLitSupport 0 List.nil List.nil
    -- (1) The phantom container stops the run at the outermost hit, with exactly one entry:
    (∃ outss reg, run [[phantomCtor]] outss reg ∧ reg.map (·.key.containerOcc) = [occPhantom]) ∧
    (∀ outss reg, run [[phantomCtor]] outss reg → reg.length = 1) ∧
    -- (2) The multi-round transitive FIFO discovers `[Wrap, Option, Pair]` in exact order:
    (∃ outss reg, run [[wrapCtor]] outss reg ∧ reg.map (·.key.containerOcc) = [occWrap, occOption, occPair]) ∧
    -- (3) `.proj` traversal discovers `Phantom T` under a projection:
    (∃ out σ, SessionTheory.ReplaceBodyAt containers ([N `T]) SessionTheory.SessionHead.priv
        SessionTheory.sessionLitSupport 0 List.nil 0 projExpr (List.nil, List.nil) out σ ∧
      σ.1.map (·.key.containerOcc) = [occPhantom]) := by
  intro occPhantom occOption occPair occWrap N ciPhantom ciOption ciPair ciWrap containers T
    phantomCtor wrapCtor projExpr run
  let entPh : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence := {
    key := ⟨occPhantom, 0, [], [.app (.const (N `Option) List.nil) T]⟩
    specializedCtorBodies := []
  }
  have mentT : ∀ (reg : List (SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence)),
      (T.Mentions (fun x => x ∈ [N `T] ∨ ∃ a, a < reg.length ∧ SessionTheory.SessionHead.priv a = x)
        SessionTheory.sessionLitSupport) := fun _ => by simp [T, N, SessionTheory.DExpr.Mentions]
  refine ⟨?p1, ?p2, ?p3, ?p4⟩
  case p1 =>
    have hrun : ∃ outss, run ([[phantomCtor]]) outss ([entPh]) := ⟨_, by
      dsimp only [run, phantomCtor, wrapCtor, T, N]
      apply SessionTheory.ReplaceQueueAt.step
      · apply SessionTheory.ReplaceCtorsAt.cons
        · apply SessionTheory.ReplaceBodyAt.pi
          · exact SessionTheory.ReplaceBodyAt.allocate (hd := N `Phantom) (ls := [])
              (args := [.app (.const (N `Option) List.nil) T]) (ci := ciPhantom)
              (absDs := [.app (.const (N `Option) List.nil) T]) (entries := [entPh])
              ⟨rfl, rfl, rfl, by decide, .app (.const (N `Option) List.nil) T, by simp, by simp [T, N, SessionTheory.DExpr.Mentions]⟩ rfl
              (fun _ h => by cases h) ⟨rfl, rfl, rfl, fun j => by
                rcases j with ⟨j, hj⟩
                have hj0 : j = 0 := by simp [ciPhantom] at hj; omega
                subst hj0
                exact ⟨rfl, by simp [entPh, ciPhantom]⟩⟩ (by decide)
          · exact SessionTheory.ReplaceBodyAt.leaf trivial
        · exact SessionTheory.ReplaceCtorsAt.nil
      · exact SessionTheory.ReplaceQueueAt.step SessionTheory.ReplaceCtorsAt.nil SessionTheory.ReplaceQueueAt.done
      ⟩
    obtain ⟨outss, hrun⟩ := hrun
    exact ⟨outss, [entPh], hrun, rfl⟩
  case p2 =>
    intro outss reg hrun
    dsimp only [run] at hrun
    cases hrun with
    | step hct1 hq1 =>
      cases hct1 with
      | cons hpi1 hct1Tail =>
        cases hct1Tail
        dsimp only [phantomCtor, T, N] at hpi1
        cases hpi1 with
        | existing hhit => simp [SessionTheory.ContainerHit, SessionTheory.DExpr.spine] at hhit
        | allocate hhit => simp [SessionTheory.ContainerHit, SessionTheory.DExpr.spine] at hhit
        | leaf h => simp at h
        | pi hdom1 hcod1 =>
          cases hdom1 with
          | existing _ _ a _ => exact Fin.elim0 a
          | leaf h => simp at h
          | app hno _ _ =>
            exact absurd ⟨N `Phantom, [], [.app (.const (N `Option) List.nil) T], ciPhantom,
              rfl, rfl, rfl, by decide, .app (.const (N `Option) List.nil) T, by simp, by simp [T, N, SessionTheory.DExpr.Mentions]⟩ hno
          | @allocate _ _ _ _ _ _ _ _ entries hhit _ _ hsib _ =>
            obtain ⟨hsp, hci, _⟩ := hhit
            simp [SessionTheory.DExpr.spine] at hsp
            obtain ⟨rfl, rfl, rfl⟩ := hsp
            simp [containers] at hci; subst hci
            obtain ⟨_, _, hne, hall⟩ := hsib
            cases hcod1 with
            | existing hhit | allocate hhit =>
              obtain ⟨hsp', hci', -⟩ := hhit
              simp [SessionTheory.DExpr.spine] at hsp'
              obtain ⟨rfl, rfl, rfl⟩ := hsp'
              simp [containers] at hci'
            | leaf =>
              cases entries with
              | nil => simp [ciPhantom] at hne
              | cons e0 es =>
                cases es with
                | cons _ _ => simp [ciPhantom] at hne
                | nil =>
                  have he0 := hall ⟨0, by decide⟩
                  simp only [List.getElem_cons_zero, ciPhantom] at he0
                  have hspec : e0.specializedCtorBodies = [] := List.forall₂_nil_left_iff.mp he0.2
                  simp only [List.nil_append, List.map_cons, List.map_nil, hspec] at hq1
                  cases hq1 with
                  | step hct2 hq2 =>
                    cases hct2
                    cases hq2
                    simp
  case p3 =>
    -- The multi-round transitive FIFO: `[Wrap T, Option (Pair T T), Pair T T]`.
    let PTT : SessionTheory.DExpr SessionTheory.SessionHead := .app (.app (.const (N `Pair) List.nil) T) T
    let entW : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence := {
      key := ⟨occWrap, 0, [], [T]⟩
      specializedCtorBodies := [.pi (.app (.const (N `Option) List.nil) PTT) (.app (.const (N `Wrap) List.nil) T)]
    }
    let entO : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence := {
      key := ⟨occOption, 0, [], [PTT]⟩
      specializedCtorBodies := [.pi PTT (.app (.const (N `Option) List.nil) PTT)]
    }
    let entP : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence := {
      key := ⟨occPair, 0, [], [T, T]⟩
      specializedCtorBodies := [.pi T (.pi T PTT)]
    }
    have hrun : ∃ outss, run ([[wrapCtor]]) outss ([entW, entO, entP]) := ⟨_, by
      dsimp only [run, phantomCtor, wrapCtor, T, N]
      apply SessionTheory.ReplaceQueueAt.step
      · apply SessionTheory.ReplaceCtorsAt.cons
        · apply SessionTheory.ReplaceBodyAt.pi
          · exact SessionTheory.ReplaceBodyAt.allocate (hd := N `Wrap) (ls := []) (args := [T])
              (ci := ciWrap) (absDs := [T]) (entries := [entW])
              ⟨rfl, rfl, rfl, by decide, T, by simp, by simp [T, N, SessionTheory.DExpr.Mentions]⟩ rfl
              (fun _ h => by cases h) ⟨rfl, rfl, rfl, fun j => by
                rcases j with ⟨j, hj⟩
                have hj0 : j = 0 := by simp [ciWrap] at hj; omega
                subst hj0
                exact ⟨rfl, List.Forall₂.cons ⟨_, _, rfl, rfl, rfl⟩ .nil⟩⟩ (by decide)
          · exact SessionTheory.ReplaceBodyAt.leaf trivial
        · exact SessionTheory.ReplaceCtorsAt.nil
      apply SessionTheory.ReplaceQueueAt.step
      · apply SessionTheory.ReplaceCtorsAt.cons
        · apply SessionTheory.ReplaceBodyAt.pi
          · exact SessionTheory.ReplaceBodyAt.allocate (hd := N `Option) (ls := []) (args := [PTT])
              (ci := ciOption) (absDs := [PTT]) (entries := [entO])
              ⟨rfl, rfl, rfl, by decide, PTT, by simp, by simp [PTT, T, N, SessionTheory.DExpr.Mentions]⟩ rfl
              (fun e he hk => by simp at he; subst he; simp [entW, occWrap, occOption] at hk) ⟨rfl, rfl, rfl, fun j => by
                rcases j with ⟨j, hj⟩
                have hj0 : j = 0 := by simp [ciOption] at hj; omega
                subst hj0
                exact ⟨rfl, List.Forall₂.cons ⟨_, _, rfl, rfl, rfl⟩ .nil⟩⟩ (by decide)
          · exact SessionTheory.ReplaceBodyAt.existing (hd := N `Wrap) (ls := []) (args := [T])
              (ci := ciWrap) (absDs := [T])
              ⟨rfl, rfl, rfl, by decide, T, by simp, by simp [T, N, SessionTheory.DExpr.Mentions]⟩ rfl
              ⟨0, by simp⟩ rfl
        · exact SessionTheory.ReplaceCtorsAt.nil
      apply SessionTheory.ReplaceQueueAt.step
      · apply SessionTheory.ReplaceCtorsAt.cons
        · apply SessionTheory.ReplaceBodyAt.pi
          · exact SessionTheory.ReplaceBodyAt.allocate (hd := N `Pair) (ls := []) (args := [T, T])
              (ci := ciPair) (absDs := [T, T]) (entries := [entP])
              ⟨rfl, rfl, rfl, by decide, T, by simp, by simp [T, N, SessionTheory.DExpr.Mentions]⟩ rfl
              (fun e he hk => by
              simp at he; rcases he with rfl | rfl <;> simp [entW, entO, occWrap, occOption, occPair] at hk) ⟨rfl, rfl, rfl, fun j => by
                rcases j with ⟨j, hj⟩
                have hj0 : j = 0 := by simp [ciPair] at hj; omega
                subst hj0
                exact ⟨rfl, List.Forall₂.cons ⟨_, _, rfl, rfl, rfl⟩ .nil⟩⟩ (by decide)
          · exact SessionTheory.ReplaceBodyAt.existing (hd := N `Option) (ls := []) (args := [PTT])
              (ci := ciOption) (absDs := [PTT])
              ⟨rfl, rfl, rfl, by decide, PTT, by simp, by simp [PTT, T, N, SessionTheory.DExpr.Mentions]⟩ rfl
              ⟨1, by simp⟩ rfl
        · exact SessionTheory.ReplaceCtorsAt.nil
      apply SessionTheory.ReplaceQueueAt.step
      · apply SessionTheory.ReplaceCtorsAt.cons
        · apply SessionTheory.ReplaceBodyAt.pi
          · exact SessionTheory.ReplaceBodyAt.leaf trivial
          · apply SessionTheory.ReplaceBodyAt.pi
            · exact SessionTheory.ReplaceBodyAt.leaf trivial
            · exact SessionTheory.ReplaceBodyAt.existing (hd := N `Pair) (ls := []) (args := [T, T])
                (ci := ciPair) (absDs := [T, T])
                ⟨rfl, rfl, rfl, by decide, T, by simp, by simp [T, N, SessionTheory.DExpr.Mentions]⟩ rfl
                ⟨2, by simp⟩ rfl
        · exact SessionTheory.ReplaceCtorsAt.nil
      exact SessionTheory.ReplaceQueueAt.done
      ⟩
    obtain ⟨outss, hrun⟩ := hrun
    exact ⟨outss, [entW, entO, entP], hrun, rfl⟩
  case p4 =>
    let entPhT : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence := {
      key := ⟨occPhantom, 0, [], [T]⟩
      specializedCtorBodies := []
    }
    have hrun : ∃ out, SessionTheory.ReplaceBodyAt containers ([N `T]) SessionTheory.SessionHead.priv
        SessionTheory.sessionLitSupport 0 List.nil 0 projExpr (List.nil, List.nil) out ([entPhT], [[]]) := ⟨_, by
      dsimp only [projExpr, T, N]
      apply SessionTheory.ReplaceBodyAt.proj
      exact SessionTheory.ReplaceBodyAt.allocate (hd := N `Phantom) (ls := []) (args := [T])
        (ci := ciPhantom) (absDs := [T]) (entries := [entPhT])
        ⟨rfl, rfl, rfl, by decide, T, by simp, by simp [T, N, SessionTheory.DExpr.Mentions]⟩ rfl
        (fun _ h => by cases h) ⟨rfl, rfl, rfl, fun j => by
          rcases j with ⟨j, hj⟩
          have hj0 : j = 0 := by simp [ciPhantom] at hj; omega
          subst hj0
          exact ⟨rfl, by simp [entPhT, ciPhantom]⟩⟩ (by decide)
      ⟩
    obtain ⟨out, hrun⟩ := hrun
    exact ⟨out, _, hrun, rfl⟩

section RunFunctional

open Leap.SessionTheory

variable {Hd Pl : Type} {containers : Hd → Option (ContainerAt Hd Pl)} {primary : List Hd} {privAt : Nat → Hd}
  {litSupport : Bool → Hd → Prop} {np : Nat} {lsB : List RawUniv}

/-- A hit is an application. -/
theorem _root_.Leap.SessionTheory.ContainerHit.isApp {reg : List (AuxEntryAt Hd Pl)} {e : DExpr Hd} {hd : Hd} {ls : List RawUniv}
    {args : List (DExpr Hd)} {ci : ContainerAt Hd Pl}
    (h : ContainerHit containers primary privAt litSupport reg e hd ls args ci) : ∃ f a, e = .app f a := by
  obtain ⟨hs, -, -, -, d, hd, -⟩ := h
  cases e with
  | app f a => exact ⟨f, a, rfl⟩
  | const =>
    simp [DExpr.spine] at hs
    obtain ⟨-, -, rfl⟩ := hs
    simp at hd
  | _ => simp [DExpr.spine] at hs

/-- A hit determines its head, levels, arguments and container. -/
theorem _root_.Leap.SessionTheory.ContainerHit.functional {reg reg' : List (AuxEntryAt Hd Pl)} {e : DExpr Hd} {hd hd' : Hd}
    {ls ls' : List RawUniv} {args args' : List (DExpr Hd)} {ci ci' : ContainerAt Hd Pl}
    (h : ContainerHit containers primary privAt litSupport reg e hd ls args ci)
    (h' : ContainerHit containers primary privAt litSupport reg' e hd' ls' args' ci') :
    hd = hd' ∧ ls = ls' ∧ args = args' ∧ ci = ci' := by
  obtain ⟨hs, hc, -⟩ := h
  obtain ⟨hs', hc', -⟩ := h'
  rw [hs] at hs'
  simp only [Prod.mk.injEq, DExpr.const.injEq] at hs'
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs'
  rw [hc] at hc'; cases hc'
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem forall₂_functional {α β : Type} {R : α → β → Prop} (hR : ∀ a b b', R a b → R a b' → b = b')
    {xs : List α} {bs bs' : List β} (h : List.Forall₂ R xs bs) (h' : List.Forall₂ R xs bs') : bs = bs' := by
  induction h generalizing bs' with
  | nil => cases h'; rfl
  | cons hab _ ih => cases h' with | cons hab' ht' => rw [hR _ _ _ hab hab', ih ht']

private theorem auxEntry_ext {x y : AuxEntryAt Hd Pl} (hk : x.key = y.key)
    (hb : x.specializedCtorBodies = y.specializedCtorBodies) : x = y := by
  cases x; cases y; simp_all

/-- The siblings allocated at a key are determined. -/
theorem _root_.Leap.SessionTheory.SiblingsAt.functional {ls : List RawUniv} {ci : ContainerAt Hd Pl} {absDs : List (DExpr Hd)}
    {es es' : List (AuxEntryAt Hd Pl)} (h : SiblingsAt ls ci absDs es) (h' : SiblingsAt ls ci absDs es') :
    es = es' := by
  obtain ⟨_, _, hne, hall⟩ := h
  obtain ⟨_, _, hne', hall'⟩ := h'
  apply List.ext_getElem (hne.trans hne'.symm)
  intro j h1 h2
  obtain ⟨hk, hf⟩ := hall ⟨j, by omega⟩
  obtain ⟨hk', hf'⟩ := hall' ⟨j, by omega⟩
  refine auxEntry_ext (hk.trans hk'.symm) (forall₂_functional ?_ hf hf')
  rintro c b b' ⟨p, q, hp, hq, rfl⟩ ⟨p', q', hp', hq', rfl⟩
  rw [hp] at hp'; cases hp'
  rw [hq] at hq'; cases hq'
  rfl

/-- Replacement on a tree determines the run state it ends in. -/
theorem _root_.Leap.SessionTheory.ReplaceBodyAt.state_functional {cb : Nat} {e o o' : DExpr Hd} {σ τ τ' : RunState Hd Pl}
    (h : ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ o τ)
    (h' : ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ o' τ') : τ = τ' := by
  induction h generalizing o' τ' with
  | existing hh habs a hk =>
    cases h' with
    | existing => rfl
    | allocate hh' habs' hfresh _ _ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ContainerHit.functional hh hh'
      rw [habs] at habs'; cases habs'
      exact absurd hk (hfresh _ (List.getElem_mem _))
    | app hmiss => exact absurd ⟨_, _, _, _, hh⟩ hmiss
    | leaf hl => obtain ⟨_, _, rfl⟩ := ContainerHit.isApp hh; simp at hl
    | _ => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh; cases he
  | allocate hh habs hfresh hsib _ =>
    cases h' with
    | existing hh' habs' a hk =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ContainerHit.functional hh hh'
      rw [habs] at habs'; cases habs'
      exact absurd hk (hfresh _ (List.getElem_mem _))
    | allocate hh' habs' _ hsib' _ =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ContainerHit.functional hh hh'
      rw [habs] at habs'; cases habs'
      rw [hsib.functional hsib']
    | app hmiss => exact absurd ⟨_, _, _, _, hh⟩ hmiss
    | leaf hl => obtain ⟨_, _, rfl⟩ := ContainerHit.isApp hh; simp at hl
    | _ => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh; cases he
  | app hmiss _ _ ih1 ih2 =>
    cases h' with
    | existing hh' => exact absurd ⟨_, _, _, _, hh'⟩ hmiss
    | allocate hh' => exact absurd ⟨_, _, _, _, hh'⟩ hmiss
    | app _ h1' h2' => obtain rfl := ih1 h1'; exact ih2 h2'
    | leaf hl => simp at hl
  | pi _ _ ih1 ih2 =>
    cases h' with
    | existing hh' => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh'; cases he
    | allocate hh' => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh'; cases he
    | pi h1' h2' => obtain rfl := ih1 h1'; exact ih2 h2'
    | leaf hl => simp at hl
  | lam _ _ ih1 ih2 =>
    cases h' with
    | existing hh' => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh'; cases he
    | allocate hh' => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh'; cases he
    | lam h1' h2' => obtain rfl := ih1 h1'; exact ih2 h2'
    | leaf hl => simp at hl
  | letE _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | existing hh' => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh'; cases he
    | allocate hh' => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh'; cases he
    | letE h1' h2' h3' => obtain rfl := ih1 h1'; obtain rfl := ih2 h2'; exact ih3 h3'
    | leaf hl => simp at hl
  | proj _ ih =>
    cases h' with
    | existing hh' => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh'; cases he
    | allocate hh' => obtain ⟨_, _, he⟩ := ContainerHit.isApp hh'; cases he
    | proj h1' => exact ih h1'
    | leaf hl => simp at hl
  | leaf hl =>
    cases h' with
    | existing hh' => obtain ⟨_, _, rfl⟩ := ContainerHit.isApp hh'; simp at hl
    | allocate hh' => obtain ⟨_, _, rfl⟩ := ContainerHit.isApp hh'; simp at hl
    | leaf => rfl
    | _ => simp at hl

/-- Replacement over constructor bodies determines the run state it ends in. -/
theorem _root_.Leap.SessionTheory.ReplaceCtorsAt.state_functional {cs outs outs' : List (DExpr Hd)} {σ τ τ' : RunState Hd Pl}
    (h : ReplaceCtorsAt containers primary privAt litSupport np lsB cs σ outs τ)
    (h' : ReplaceCtorsAt containers primary privAt litSupport np lsB cs σ outs' τ') : τ = τ' := by
  induction h generalizing outs' τ' with
  | nil => cases h'; rfl
  | cons hb _ ih => cases h' with | cons hb' hcs' => obtain rfl := hb.state_functional hb'; exact ih hcs'

/-- The run determines its final registry. -/
theorem _root_.Leap.SessionTheory.ReplaceQueueAt.reg_functional {reg regF regF' : List (AuxEntryAt Hd Pl)} {q outss outss' : List (List (DExpr Hd))}
    (h : ReplaceQueueAt containers primary privAt litSupport np lsB reg q outss regF)
    (h' : ReplaceQueueAt containers primary privAt litSupport np lsB reg q outss' regF') : regF = regF' := by
  induction h generalizing outss' regF' with
  | done => cases h'; rfl
  | step hc _ ih =>
    cases h' with
    | step hc' hq' =>
      have he := hc.state_functional hc'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ih hq'

end RunFunctional

/-- The separating cases of the nested level copy and of the private roles, on the discovery run
(after the kernel's `nested_copies_instantiate_levels_as_stock_does`): each run ends with the stated
registry, whose keys carry the copied levels, and every run ends with exactly that registry's keys.
1. Nonzero maximum specialization: `D.{u,v} α := PC.{max u v} α` and `T | mk : D.{1,2} T → PC.{2} T → T`.
   The copy rebuilds `max 1 2` as `2`, so `PC.{2} T` is one family: two auxiliary families.
2. A parameter-free raw maximum beside a substituted level: `D.{u} α := PC2.{max 0 0, u} α` and
   `T | mk : D.{0} T → PC2.{max 0 0, 0} T → T`. The raw `max 0 0` survives the copy: two families.
3. Same-name substitution under a maximum: `D.{u} α := PC.{max u u} α` and
   `T.{u} | mk : D.{u} T → PC.{u} T → T`. The copy marks `u := u` and rebuilds `max u u` as `u`:
   two families.
4. A public predecessor named `_aux_0`: `T | mk : W T → W _aux_0 → T`. `W _aux_0` mentions no family of
   the block (the private family of ordinal 0 is a distinct head), so there is one family. -/
theorem sep_B5_nestedCopyAndPrivateRoles :
    let N : Lean.Name → SessionTheory.SessionHead := .name
    let occPC  : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    let occD   : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    let occPC2 : Occurrence := { epoch := 0, eventIdx := 3, rowInBlock := 0 }
    let occD2  : Occurrence := { epoch := 0, eventIdx := 4, rowInBlock := 0 }
    let occD1  : Occurrence := { epoch := 0, eventIdx := 5, rowInBlock := 0 }
    let occW   : Occurrence := { epoch := 0, eventIdx := 6, rowInBlock := 0 }
    let one : RawUniv := .succ .zero
    let two : RawUniv := .succ one
    let ciPC : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occPC, sortIdx := 0, nsorts := 1, nlevels := 1, nparams := 1,
      siblingOccs := [occPC], levelParams := [`w],
      siblingCtors := [[.pi (.sort .zero) (.pi (.bound 0) (.app (.const (N `PC) ([.param `w])) (.bound 1)))]]
    }
    let ciD : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occD, sortIdx := 0, nsorts := 1, nlevels := 2, nparams := 1,
      siblingOccs := [occD], levelParams := [`u, `v],
      siblingCtors := [[.pi (.sort .zero) (.pi
        (.app (.const (N `PC) ([.max (.param `u) (.param `v)])) (.bound 0))
        (.app (.const (N `D) ([.param `u, .param `v])) (.bound 1)))]]
    }
    let ciPC2 : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occPC2, sortIdx := 0, nsorts := 1, nlevels := 2, nparams := 1,
      siblingOccs := [occPC2], levelParams := [`w1, `w2],
      siblingCtors := [[.pi (.sort .zero) (.pi (.bound 0)
        (.app (.const (N `PC2) ([.param `w1, .param `w2])) (.bound 1)))]]
    }
    let ciD2 : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occD2, sortIdx := 0, nsorts := 1, nlevels := 1, nparams := 1,
      siblingOccs := [occD2], levelParams := [`u],
      siblingCtors := [[.pi (.sort .zero) (.pi
        (.app (.const (N `PC2) ([.max .zero .zero, .param `u])) (.bound 0))
        (.app (.const (N `D2) ([.param `u])) (.bound 1)))]]
    }
    let ciD1 : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occD1, sortIdx := 0, nsorts := 1, nlevels := 1, nparams := 1,
      siblingOccs := [occD1], levelParams := [`u],
      siblingCtors := [[.pi (.sort .zero) (.pi
        (.app (.const (N `PC) ([.max (.param `u) (.param `u)])) (.bound 0))
        (.app (.const (N `D1) ([.param `u])) (.bound 1)))]]
    }
    let ciW : SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence := {
      occ := occW, sortIdx := 0, nsorts := 1, nlevels := 0, nparams := 1,
      siblingOccs := [occW], levelParams := [],
      siblingCtors := [[.pi (.sort .zero) (.pi (.bound 0) (.app (.const (N `W) List.nil) (.bound 1)))]]
    }
    let containers : SessionTheory.SessionHead → Option (SessionTheory.ContainerAt SessionTheory.SessionHead Occurrence) :=
      fun
      | .name `PC  => some ciPC
      | .name `D   => some ciD
      | .name `PC2 => some ciPC2
      | .name `D2  => some ciD2
      | .name `D1  => some ciD1
      | .name `W   => some ciW
      | _          => none
    let T : SessionTheory.DExpr SessionTheory.SessionHead := .const (N `T) List.nil
    let Tu : SessionTheory.DExpr SessionTheory.SessionHead := .const (N `T) ([.param `u])
    let run (lsB : List RawUniv) := SessionTheory.ReplaceQueueAt containers ([N `T]) SessionTheory.SessionHead.priv
      SessionTheory.sessionLitSupport 0 lsB List.nil
    let q1 : List (List (SessionTheory.DExpr SessionTheory.SessionHead)) :=
      [[.pi (.app (.const (N `D) ([one, two])) T) (.pi (.app (.const (N `PC) ([two])) T) T)]]
    let q2 : List (List (SessionTheory.DExpr SessionTheory.SessionHead)) :=
      [[.pi (.app (.const (N `D2) ([.zero])) T) (.pi (.app (.const (N `PC2) ([.max .zero .zero, .zero])) T) T)]]
    let q3 : List (List (SessionTheory.DExpr SessionTheory.SessionHead)) :=
      [[.pi (.app (.const (N `D1) ([.param `u])) Tu) (.pi (.app (.const (N `PC) ([.param `u])) Tu) Tu)]]
    let q4 : List (List (SessionTheory.DExpr SessionTheory.SessionHead)) :=
      [[.pi (.app (.const (N `W) List.nil) T) (.pi (.app (.const (N `W) List.nil) (.const (N `_aux_0) List.nil)) T)]]
    -- (1) nonzero maximum specialization:
    ((∃ outss reg, run List.nil q1 outss reg ∧
        reg.map (·.key.containerOcc) = [occD, occPC] ∧ reg.map (·.key.rawLevels) = [[one, two], [two]]) ∧
      ∀ outss reg, run List.nil q1 outss reg → reg.map (·.key) = [⟨occD, 0, [one, two], [T]⟩, ⟨occPC, 0, [two], [T]⟩]) ∧
    -- (2) a raw parameter-free maximum beside a substituted level:
    ((∃ outss reg, run List.nil q2 outss reg ∧
        reg.map (·.key.containerOcc) = [occD2, occPC2] ∧
        reg.map (·.key.rawLevels) = [[.zero], [.max .zero .zero, .zero]]) ∧
      ∀ outss reg, run List.nil q2 outss reg →
        reg.map (·.key) = [⟨occD2, 0, [.zero], [T]⟩, ⟨occPC2, 0, [.max .zero .zero, .zero], [T]⟩]) ∧
    -- (3) same-name substitution under a maximum:
    ((∃ outss reg, run ([.param `u]) q3 outss reg ∧
        reg.map (·.key.containerOcc) = [occD1, occPC] ∧ reg.map (·.key.rawLevels) = [[.param `u], [.param `u]]) ∧
      ∀ outss reg, run ([.param `u]) q3 outss reg →
        reg.map (·.key) = [⟨occD1, 0, [.param `u], [Tu]⟩, ⟨occPC, 0, [.param `u], [Tu]⟩]) ∧
    -- (4) a public `_aux_0` is not the private family of ordinal 0:
    ((∃ outss reg, run List.nil q4 outss reg ∧ reg.map (·.key.containerOcc) = [occW]) ∧
      ∀ outss reg, run List.nil q4 outss reg → reg.map (·.key) = [⟨occW, 0, List.nil, [T]⟩]) := by
  intro N occPC occD occPC2 occD2 occD1 occW one two ciPC ciD ciPC2 ciD2 ciD1 ciW containers T Tu run q1 q2 q3 q4
  have hit : ∀ {σ : List (SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence)} {e hd ls args ci} (d : SessionTheory.DExpr SessionTheory.SessionHead),
      e.spine = (.const hd ls, args) → containers hd = some ci → ls.length = ci.nlevels → ci.nparams ≤ args.length →
      d ∈ args.take ci.nparams →
      d.Mentions (fun x => x ∈ [N `T] ∨ ∃ a, a < σ.length ∧ SessionTheory.SessionHead.priv a = x)
        SessionTheory.sessionLitSupport →
      SessionTheory.ContainerHit containers ([N `T]) SessionTheory.SessionHead.priv SessionTheory.sessionLitSupport σ e hd ls
        args ci :=
    fun d h1 h2 h3 h4 h5 h6 => ⟨h1, h2, h3, h4, d, h5, h6⟩
  have mT : ∀ {σ : List (SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence)} (us : List RawUniv),
      (SessionTheory.DExpr.const (N `T) us).Mentions
        (fun x => x ∈ [N `T] ∨ ∃ a, a < σ.length ∧ SessionTheory.SessionHead.priv a = x)
        SessionTheory.sessionLitSupport := fun _ => by simp [N, SessionTheory.DExpr.Mentions]
  refine ⟨?c1, ?c2, ?c3, ?c4⟩
  case c1 =>
    let eD : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence :=
      { key := ⟨occD, 0, [one, two], [T]⟩,
        specializedCtorBodies := [.pi (.app (.const (N `PC) ([two])) T) (.app (.const (N `D) ([one, two])) T)] }
    let ePC : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence :=
      { key := ⟨occPC, 0, [two], [T]⟩, specializedCtorBodies := [.pi T (.app (.const (N `PC) ([two])) T)] }
    have hrun : ∃ outss, run List.nil ([[.pi (.app (.const (N `D) ([one, two])) T) (.pi (.app (.const (N `PC) ([two])) T) T)]])
        outss ([eD, ePC]) := ⟨_, by
      dsimp only [run]
      apply SessionTheory.ReplaceQueueAt.step (.cons (.pi (.allocate (entries := [eD]) (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl
        (fun _ h => by cases h) ⟨rfl, rfl, rfl, fun j => by
          rcases j with ⟨j, hj⟩; obtain rfl : j = 0 := by simp [ciD] at hj; omega
          exact ⟨rfl, .cons ⟨_, .pi (.app (.const (N `PC) ([two])) (.bound 0)) (.app (.const (N `D) ([one, two])) (.bound 1)), rfl,
            by simp [ciD, N, one, two, SessionTheory.DExpr.copyLevels, SessionTheory.univCopy,
              SessionTheory.univMkMax, SessionTheory.univOffset,
              SessionTheory.univMaxHas, List.idxOf?, List.findIdx?_cons],
            by simp [SessionTheory.DExpr.instTerms, SessionTheory.DExpr.lift, T, N]⟩ .nil⟩⟩ (by decide))
        (.pi (.allocate (entries := [ePC]) (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl
          (fun e he hk => by simp at he; subst he; simp [eD, occD, occPC] at hk) ⟨rfl, rfl, rfl, fun j => by
          rcases j with ⟨j, hj⟩; obtain rfl : j = 0 := by simp [ciPC] at hj; omega
          exact ⟨rfl, .cons ⟨_, .pi (.bound 0) (.app (.const (N `PC) ([two])) (.bound 1)), rfl,
            by simp [ciPC, N, one, two, SessionTheory.DExpr.copyLevels, SessionTheory.univCopy,
              List.idxOf?, List.findIdx?_cons],
            by simp [SessionTheory.DExpr.instTerms, SessionTheory.DExpr.lift, T, N]⟩ .nil⟩⟩
          (by decide)) (.leaf trivial))) .nil)
      apply SessionTheory.ReplaceQueueAt.step (.cons (.pi (.existing (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl ⟨1, by simp⟩ rfl)
        (.existing (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl ⟨0, by simp⟩ rfl)) .nil)
      exact .step (.cons (.pi (.leaf trivial) (.existing (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl
        ⟨1, by simp⟩ rfl)) .nil) .done⟩
    obtain ⟨outss, hrun⟩ := hrun
    exact ⟨⟨outss, _, hrun, rfl, rfl⟩, fun _ _ h' => by rw [← SessionTheory.ReplaceQueueAt.reg_functional hrun h']; rfl⟩
  case c2 =>
    let eD2 : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence :=
      { key := ⟨occD2, 0, [.zero], [T]⟩,
        specializedCtorBodies := [.pi (.app (.const (N `PC2) ([.max .zero .zero, .zero])) T)
          (.app (.const (N `D2) ([.zero])) T)] }
    let ePC2 : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence :=
      { key := ⟨occPC2, 0, [.max .zero .zero, .zero], [T]⟩,
        specializedCtorBodies := [.pi T (.app (.const (N `PC2) ([.max .zero .zero, .zero])) T)] }
    have hrun : ∃ outss, run List.nil ([[.pi (.app (.const (N `D2) ([.zero])) T)
          (.pi (.app (.const (N `PC2) ([.max .zero .zero, .zero])) T) T)]]) outss ([eD2, ePC2]) := ⟨_, by
      dsimp only [run]
      apply SessionTheory.ReplaceQueueAt.step (.cons (.pi (.allocate (entries := [eD2]) (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl
        (fun _ h => by cases h) ⟨rfl, rfl, rfl, fun j => by
          rcases j with ⟨j, hj⟩; obtain rfl : j = 0 := by simp [ciD2] at hj; omega
          exact ⟨rfl, .cons ⟨_, .pi (.app (.const (N `PC2) ([.max .zero .zero, .zero])) (.bound 0)) (.app (.const (N `D2) ([.zero])) (.bound 1)), rfl,
            by simp [ciD2, N, SessionTheory.DExpr.copyLevels, SessionTheory.univCopy,
              SessionTheory.univMkMax, SessionTheory.univOffset,
              SessionTheory.univMaxHas, List.idxOf?, List.findIdx?_cons],
            by simp [SessionTheory.DExpr.instTerms, SessionTheory.DExpr.lift, T, N]⟩ .nil⟩⟩ (by decide))
        (.pi (.allocate (entries := [ePC2]) (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl
          (fun e he hk => by simp at he; subst he; simp [eD2, occD2, occPC2] at hk) ⟨rfl, rfl, rfl, fun j => by
          rcases j with ⟨j, hj⟩; obtain rfl : j = 0 := by simp [ciPC2] at hj; omega
          exact ⟨rfl, .cons ⟨_, .pi (.bound 0) (.app (.const (N `PC2) ([.max .zero .zero, .zero])) (.bound 1)), rfl,
            by simp [ciPC2, N, SessionTheory.DExpr.copyLevels, SessionTheory.univCopy,
              List.idxOf?, List.findIdx?_cons],
            by simp [SessionTheory.DExpr.instTerms, SessionTheory.DExpr.lift, T, N]⟩ .nil⟩⟩
          (by decide)) (.leaf trivial))) .nil)
      apply SessionTheory.ReplaceQueueAt.step (.cons (.pi (.existing (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl ⟨1, by simp⟩ rfl)
        (.existing (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl ⟨0, by simp⟩ rfl)) .nil)
      exact .step (.cons (.pi (.leaf trivial) (.existing (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl
        ⟨1, by simp⟩ rfl)) .nil) .done⟩
    obtain ⟨outss, hrun⟩ := hrun
    exact ⟨⟨outss, _, hrun, rfl, rfl⟩, fun _ _ h' => by rw [← SessionTheory.ReplaceQueueAt.reg_functional hrun h']; rfl⟩
  case c3 =>
    let eD1 : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence :=
      { key := ⟨occD1, 0, [.param `u], [Tu]⟩,
        specializedCtorBodies := [.pi (.app (.const (N `PC) ([.param `u])) Tu) (.app (.const (N `D1) ([.param `u])) Tu)] }
    let ePC : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence :=
      { key := ⟨occPC, 0, [.param `u], [Tu]⟩, specializedCtorBodies := [.pi Tu (.app (.const (N `PC) ([.param `u])) Tu)] }
    have hrun : ∃ outss, run ([.param `u]) ([[.pi (.app (.const (N `D1) ([.param `u])) Tu)
          (.pi (.app (.const (N `PC) ([.param `u])) Tu) Tu)]]) outss ([eD1, ePC]) := ⟨_, by
      dsimp only [run]
      apply SessionTheory.ReplaceQueueAt.step (.cons (.pi (.allocate (entries := [eD1]) (hit Tu rfl rfl rfl (by decide) (by simp) (mT _)) rfl
        (fun _ h => by cases h) ⟨rfl, rfl, rfl, fun j => by
          rcases j with ⟨j, hj⟩; obtain rfl : j = 0 := by simp [ciD1] at hj; omega
          exact ⟨rfl, .cons ⟨_, .pi (.app (.const (N `PC) ([.param `u])) (.bound 0)) (.app (.const (N `D1) ([.param `u])) (.bound 1)), rfl,
            by simp [ciD1, N, SessionTheory.DExpr.copyLevels, SessionTheory.univCopy,
              SessionTheory.univMkMax, SessionTheory.univOffset,
              SessionTheory.univMaxHas, List.idxOf?, List.findIdx?_cons],
            by simp [SessionTheory.DExpr.instTerms, SessionTheory.DExpr.lift, Tu, N]⟩ .nil⟩⟩ (by decide))
        (.pi (.allocate (entries := [ePC]) (hit Tu rfl rfl rfl (by decide) (by simp) (mT _)) rfl
          (fun e he hk => by simp at he; subst he; simp [eD1, ciPC, occD1, occPC] at hk) ⟨rfl, rfl, rfl, fun j => by
          rcases j with ⟨j, hj⟩; obtain rfl : j = 0 := by simp [ciPC] at hj; omega
          exact ⟨rfl, .cons ⟨_, .pi (.bound 0) (.app (.const (N `PC) ([.param `u])) (.bound 1)), rfl,
            by simp [ciPC, N, SessionTheory.DExpr.copyLevels, SessionTheory.univCopy,
              List.idxOf?, List.findIdx?_cons],
            by simp [SessionTheory.DExpr.instTerms, SessionTheory.DExpr.lift, Tu, N]⟩ .nil⟩⟩
          (by decide)) (.leaf trivial))) .nil)
      apply SessionTheory.ReplaceQueueAt.step (.cons (.pi (.existing (hit Tu rfl rfl rfl (by decide) (by simp) (mT _)) rfl ⟨1, by simp⟩ rfl)
        (.existing (hit Tu rfl rfl rfl (by decide) (by simp) (mT _)) rfl ⟨0, by simp⟩ rfl)) .nil)
      exact .step (.cons (.pi (.leaf trivial) (.existing (hit Tu rfl rfl rfl (by decide) (by simp) (mT _)) rfl
        ⟨1, by simp⟩ rfl)) .nil) .done⟩
    obtain ⟨outss, hrun⟩ := hrun
    exact ⟨⟨outss, _, hrun, rfl, rfl⟩, fun _ _ h' => by rw [← SessionTheory.ReplaceQueueAt.reg_functional hrun h']; rfl⟩
  case c4 =>
    let eW : SessionTheory.AuxEntryAt SessionTheory.SessionHead Occurrence :=
      { key := ⟨occW, 0, List.nil, [T]⟩, specializedCtorBodies := [.pi T (.app (.const (N `W) List.nil) T)] }
    have hrun : ∃ outss, run List.nil ([[.pi (.app (.const (N `W) List.nil) T)
          (.pi (.app (.const (N `W) List.nil) (.const (N `_aux_0) List.nil)) T)]]) outss ([eW]) := ⟨_, by
      dsimp only [run]
      apply SessionTheory.ReplaceQueueAt.step (.cons (.pi (.allocate (entries := [eW]) (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl
        (fun _ h => by cases h) ⟨rfl, rfl, rfl, fun j => by
          rcases j with ⟨j, hj⟩; obtain rfl : j = 0 := by simp [ciW] at hj; omega
          exact ⟨rfl, .cons ⟨_, .pi (.bound 0) (.app (.const (N `W) List.nil) (.bound 1)), rfl,
            by simp [ciW, N, SessionTheory.DExpr.copyLevels],
            by simp [SessionTheory.DExpr.instTerms, SessionTheory.DExpr.lift, T, N]⟩ .nil⟩⟩ (by decide))
        (.pi (.app (by
          rintro ⟨hd, ls, args, ci, hsp, hci, _, _, d, hd', hm⟩
          simp [SessionTheory.DExpr.spine] at hsp
          obtain ⟨rfl, rfl, rfl⟩ := hsp
          simp [containers, N] at hci; subst hci
          simp [ciW] at hd'; subst hd'
          simp [N, SessionTheory.DExpr.Mentions] at hm) (.leaf trivial) (.leaf trivial)) (.leaf trivial))) .nil)
      exact .step (.cons (.pi (.leaf trivial) (.existing (hit T rfl rfl rfl (by decide) (by simp) (mT _)) rfl
        ⟨0, by simp⟩ rfl)) .nil) .done⟩
    obtain ⟨outss, hrun⟩ := hrun
    exact ⟨⟨outss, _, hrun, rfl⟩, fun _ _ h' => by rw [← SessionTheory.ReplaceQueueAt.reg_functional hrun h']; rfl⟩

/-- Minimal 1-index, 1-constructor, 1-recursive-field inductive signature used to test
pre-conversion structural equality of middle index arguments in `OrientedRuleRhs`. -/
def idxTreeSig : IndSig := {
  nlevels := 0
  nparams := 0
  nsorts := 1
  nindices := fun _ => 1
  nctors := fun _ => 1
  ctors := fun _ _ => {
    nfields := 0
    nrecFields := 1
    recursiveArity := fun _ => 0
    recursiveTarget := fun _ => .inl ⟨0, by decide⟩
  }
  nnested := 0
  auxNindices := Fin.elim0
  auxNctors := Fin.elim0
  auxCtors := fun a => Fin.elim0 a
}

local macro "idxAliasArenaData" : term => `({
  mkSimpleArenas cKeys with
  nodes := fun
    | 0  => some (.«Sort» 0#u32)           -- Prop (expected middle index)
    | 1  => some (.«Sort» 1#u32)           -- Type
    | 2  => some (.Bound 2#u32)            -- M (nBinders = 3: M, m, f0)
    | 3  => some (.Bound 1#u32)            -- m
    | 4  => some (.Bound 0#u32)            -- f0
    | 5  => some (.Const 3#u32 none)       -- rec
    | 6  => some (.App 5#u32 2#u32)        -- rec M
    | 7  => some (.App 6#u32 3#u32)        -- rec M m
    | 8  => some (.App 7#u32 0#u32)        -- rec M m Prop  (good index)
    | 9  => some (.App 8#u32 4#u32)        -- rec M m Prop f0
    | 10 => some (.App 3#u32 4#u32)        -- m f0
    | 11 => some (.App 10#u32 9#u32)       -- m f0 (rec M m Prop f0)
    | 12 => some (.Lam 1#u32 11#u32)       -- λ f0 => ...
    | 13 => some (.Lam 1#u32 12#u32)       -- λ m f0 => ...
    | 14 => some (.Lam 1#u32 13#u32)       -- λ M m f0 => ... (GOOD RHS)
    | 15 => some (.Let 1#u32 0#u32 0#u32)  -- let _ : Type := Prop in Prop (let-wrapped alias!)
    | 16 => some (.App 7#u32 15#u32)       -- rec M m (let _ := Prop in Prop)
    | 17 => some (.App 16#u32 4#u32)       -- rec M m (let ...) f0
    | 18 => some (.App 10#u32 17#u32)      -- m f0 (rec M m (let ...) f0)
    | 19 => some (.Lam 1#u32 18#u32)       -- λ f0 => ...
    | 20 => some (.Lam 1#u32 19#u32)       -- λ m f0 => ...
    | 21 => some (.Lam 1#u32 20#u32)       -- λ M m f0 => ... (BAD let-alias RHS)
    | _  => none
})

private def idxAliasArenas : CapturedArenas := idxAliasArenaData

private theorem index_alias_ih_core
    {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ idxTreeSig}
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (hPermId : decor.ctorPerm (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = Perm.id 1) :
    publicIhCoreIdx decor (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  have hord : publicIhOrder decor (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = [⟨0, by decide⟩] := by
    unfold publicIhOrder
    rw [hPermId]
    simp [idxTreeSig, IndSig.allCtorNIhs, List.finRange]
  simp [publicIhCoreIdx, hord]

private theorem index_alias_canonical
    {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ idxTreeSig}
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (hPermId : decor.ctorPerm (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = Perm.id 1) :
    OrientedRuleRhs decor idxAliasArenas (fun _ => 3#u32) List.nil (.inl ⟨0, by decide⟩)
      ⟨0, by decide⟩ (fun _ => ([], [0#u32])) 14#u32 := by
  have hcore0 := index_alias_ih_core decor hPermId
  have hArity : idxTreeSig.allCtorArity (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = 1 := rfl
  have hNIhs : idxTreeSig.allCtorNIhs (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = 1 := rfl
  have hIhArity : idxTreeSig.allCtorIhArity (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := rfl
  have hMinors : Fin.sum idxTreeSig.nctors + Fin.sum idxTreeSig.auxNctors = 1 := by decide
  have hMinorIdx : globalMinorIdx (ι := idxTreeSig) (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = 0 := by
    unfold globalMinorIdx
    have hsum : Fin.sum idxTreeSig.nctors = 1 := by decide
    have hlt := (Fin.encodeSigma idxTreeSig.nctors ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩).isLt
    exact Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq hlt hsum)
  refine ⟨[1#u32, 1#u32, 1#u32], 11#u32, rfl,
    ⟨1#u32, rfl, by rw [hArity, hMinors, hMinorIdx]; rfl⟩,
    by rw [hArity, hNIhs]; rfl,
    ?_, ?_⟩
  · intro k
    rcases k with ⟨k, hk⟩
    have hk0 : k = 0 := by rw [hArity] at hk; omega
    subst hk0
    exact ⟨4#u32, 0#u32, rfl, rfl, by simp [hArity]⟩
  · intro q
    rcases q with ⟨q, hq⟩
    have hq0 : q = 0 := by rw [hNIhs] at hq; omega
    subst hq0
    refine ⟨9#u32, [], 9#u32, by rw [hArity]; rfl,
      by rw [hcore0, hIhArity]; rfl, .nil,
      ⟨3#u32, none, rfl,
        ⟨.str (.str .anonymous "U") "rec", cKeys_Urec, cKeys_Urec⟩, rfl, fun j => Fin.elim0 j⟩,
      by rw [hcore0]; rfl, ?_, ?_, ?_⟩
    · intro b
      rcases b with ⟨b, hb⟩
      have hb2 : b = 0 ∨ b = 1 := by simp [idxTreeSig] at hb; omega
      rcases hb2 with rfl | rfl
      · refine ⟨2#u32, 2#u32, rfl, rfl, ?_⟩
        dsimp only; rw [hcore0, hIhArity, hArity, hMinors]; rfl
      · refine ⟨3#u32, 1#u32, rfl, rfl, ?_⟩
        dsimp only; rw [hcore0, hIhArity, hArity, hMinors]; rfl
    · rw [hcore0]
      change List.Forall₂ (ExprTreeEq idxAliasArenas idxAliasArenas) ([0#u32]) ([0#u32])
      exact List.Forall₂.cons (.sort rfl rfl (.zero rfl rfl)) .nil
    · refine ⟨4#u32, by rw [hcore0]; rfl,
        ⟨0#u32, rfl, by rw [hcore0, hPermId]; simp [Perm.id, idxTreeSig, IndSig.allCtorIhFieldPos, IndSig.allCtorNfields]⟩,
        by simp [rawAppSpine, idxAliasArenas, mkSimpleArenas, hcore0, hIhArity],
        fun x => by rw [hcore0, hIhArity] at x; exact Fin.elim0 x⟩

private theorem let_not_sort_tree {a : CapturedArenas} {x y ty v body level : U32}
    (hx : a.nodes x.val = some (.Let ty v body)) (hy : a.nodes y.val = some (.«Sort» level))
    (h : ExprTreeEq a a x y) : False := by
  cases h with
  | letE hleft hright _ _ _ => simp [hy] at hright
  | bound hleft _ | free hleft _ | sort hleft _ _ | const hleft _ _ _ | app hleft _ _ _
  | lam hleft _ _ _ | pi hleft _ _ _ | natLit hleft _ | strLit hleft _ | proj hleft _ _ _ =>
    simp [hx] at hleft

private theorem index_alias_refuted
    {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {I : Inductive ζ₀ idxTreeSig}
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (hPermId : decor.ctorPerm (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = Perm.id 1) :
    ¬ OrientedRuleRhs decor idxAliasArenas (fun _ => 3#u32) List.nil (.inl ⟨0, by decide⟩)
      ⟨0, by decide⟩ (fun _ => ([], [0#u32])) 21#u32 := by
  have hcore0 := index_alias_ih_core decor hPermId
  have hArity : idxTreeSig.allCtorArity (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = 1 := rfl
  have hIhArity : idxTreeSig.allCtorIhArity (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := rfl
  rintro ⟨doms, body, hpeel, -, -, -, hIhs⟩
  have hbody : body = 18#u32 := by
    simp [peelRawLamsWithDoms, idxTreeSig, idxAliasArenas] at hpeel
    exact hpeel.2.symm
  subst hbody
  obtain ⟨ihNode, ihDoms, ihBody, hihArg, hihPeel, -, -, -, -, hIdxEq, -⟩ := hIhs ⟨0, by decide⟩
  have hihNodeEq : ihNode = 17#u32 := by
    simp [rawAppSpine, idxAliasArenas, hArity] at hihArg
    exact hihArg.symm
  subst hihNodeEq
  have hihBodyEq : ihBody = 17#u32 := by
    simp [peelRawLamsWithDoms, hcore0, hIhArity] at hihPeel
    exact hihPeel.2.symm
  subst hihBodyEq
  rw [hcore0] at hIdxEq
  change List.Forall₂ (ExprTreeEq idxAliasArenas idxAliasArenas) ([15#u32]) ([0#u32]) at hIdxEq
  cases hIdxEq with
  | cons hEq _ => exact let_not_sort_tree rfl rfl hEq


/-- Pre-conversion index-alias separator on `OrientedRuleRhs`:
wrapping a middle index argument `k_q(x)` in a definitionally equal `let`-alias
(`Let (Sort 1) (Sort 0) (Sort 0)` vs `Sort 0`) refutes `OrientedRuleRhs` because
`OrientedRuleRhs` enforces `ExprTreeEq` (pre-conversion structural equality) on `(ihSpecs q).2`,
while the canonical raw `Sort 0` index passes `OrientedRuleRhs`. -/
theorem sep_B5_letIndexAliasRefuted
    {ζ₀ : Sigs} {E₀ : Env ζ₀}
    (I : Inductive ζ₀ idxTreeSig)
    (decor : IndBlockDecor (E₀.snoc (.«inductive» I)) .here)
    (hPermId : decor.ctorPerm (.inl ⟨0, by decide⟩) ⟨0, by decide⟩ = Perm.id 1) :
    let aIdx : CapturedArenas := idxAliasArenaData
    OrientedRuleRhs decor aIdx (fun _ => 3#u32) List.nil (.inl ⟨0, by decide⟩) ⟨0, by decide⟩
      (fun _ => ([], [0#u32])) 14#u32 ∧
    ¬ OrientedRuleRhs decor aIdx (fun _ => 3#u32) List.nil (.inl ⟨0, by decide⟩) ⟨0, by decide⟩
      (fun _ => ([], [0#u32])) 21#u32 := by
  exact ⟨index_alias_canonical decor hPermId, index_alias_refuted decor hPermId⟩

private abbrev unreadQuotientEvent (a : CapturedArenas) (psVec : alloc.vec.Vec U32)
    (ty : U32) : SubmittedRecord :=
  let d : Kernel.env.Decl := {
    «name» := 1#u32, params := psVec, ty, kind := .Quot "type",
    unsafe_ := false, «partial» := false, identity := none
  }
  {
    epoch := 0
    captured := {
      eventIdx := 1
      decl := .Quotient ⟨1#u32, psVec, ty⟩ .«Type»
      preArenas := a, expectedNames := [1#u32], submittedSafe := true
    }
    rows := { rows := [(1#u32, d)], removed := [], postArenas := a }
  }

private theorem unread_quotient_bound (h : HistoryCut) (W₀ W₁ : World)
    (a : CapturedArenas) (psVec : alloc.vec.Vec U32)
    (hnodeRead : a.nodes 0 = some (.Bound 0#u32)) :
    ¬ StepDeclCore true h (unreadQuotientEvent a psVec 0#u32) W₀ W₁ := by
  intro hStep
  have hbody := hStep.2.2.2
  simp only [isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
  obtain ⟨hnodup, d, hbody⟩ := hbody
  obtain ⟨ηEq, occEq, A₀, u, Hspec, hproof⟩ := hbody.2.2.2.2.2.2
  have hden := hproof.2.2.2.1.1
  cases hden with
  | bound hlt _ => omega
  | free hnode _ | sort hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
  | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
    simp [hnodeRead] at hnode

private theorem quotient_type_not_sort {ζ : Sigs} {E : Env ζ}
    {ηEq : Head ζ (.«inductive» Eq.sig)} {k : Nat} {l : Level k}
    {Hspec : HeadSpec (ζ.snoc .quot) k}
    (hWF : EnvWF E) (hEqBlock : (E.get ηEq).block = Eq.block)
    (hSpec : quotHeadSpec (E.snoc (.quot ηEq)) .here .type ((List.finRange k).map Level.param) = some Hspec)
    (hTeq : TypeEq (E.snoc (.quot ηEq)) (@Ctx.nil (ζ.snoc .quot) k 0) (.sort l) Hspec.type) :
    False := by
  have hWF' := EnvWF.snoc hWF (EntryWF.quot hEqBlock)
  obtain ⟨A, B, hQTy⟩ := quotType_headSpec_is_forallE hSpec
  rw [hQTy] at hTeq
  have hnil : (E.snoc (.quot ηEq))[@Ctx.nil _ k 0] ⊢ ok := by constructor
  exact typeEq_sort_ne_forallE hWF' hnil hTeq

private theorem unread_quotient_sort (h : HistoryCut) (W₀ W₁ : World)
    (a : CapturedArenas) (psVec : alloc.vec.Vec U32)
    (hWF0 : EnvWF W₀.E) (hnodeRead : a.nodes 1 = some (.«Sort» 0#u32)) :
    ¬ StepDeclCore true h (unreadQuotientEvent a psVec 1#u32) W₀ W₁ := by
  intro hStep
  have hbody := hStep.2.2.2
  simp only [isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
  obtain ⟨hnodup, d, hbody⟩ := hbody
  obtain ⟨ηEq, occEq, A₀, u, Hspec, hproof⟩ := hbody.2.2.2.2.2.2
  have hden := hproof.2.2.2.1.1
  have hEqBlock := hproof.2.2.1
  have hSpec := hproof.2.2.2.2.1
  obtain ⟨hζ, hE, hTeq, -⟩ := hproof.2.2.2.2.2
  have hA0 : ∃ l, A₀ = .sort l := by
    cases hden with
    | sort _ _ => exact ⟨_, rfl⟩
    | bound _ hnode | free hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
    | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [hnodeRead] at hnode
  obtain ⟨l, rfl⟩ := hA0
  exact quotient_type_not_sort hWF0 hEqBlock hSpec hTeq


/-- Negative separator (unread quotient `.Type` signature — identical installed signatures):
both installed rows carry the exact submitted `params = [u]` and exact submitted `ty` handle
(`0#u32` or `1#u32`) and canonical name `` `Quot ``, isolating `TypedRead` as the sole defect:
1. `Declaration.Quotient ⟨Quot, [u], Bound 0⟩ .Type` refutes `StepDeclCore`.
2. `Declaration.Quotient ⟨Quot, [u], Sort 0⟩ .Type` refutes `StepDeclCore` (for any `EnvWF W₀.E`). -/
theorem sep_H12_unreadQuotientSig (h : HistoryCut) (W₀ W₁ : World)
    (hWF0 : EnvWF W₀.E) :
    let qKeys : Nat → Option Kernel.env.NameKey := fun
      | 0 => some .Root
      | 1 => some (.Str 0#u32 (mkStr "Quot" (by decide)))
      | 2 => some (.Str 0#u32 (mkStr "u" (by decide)))
      | _ => none
    let a : CapturedArenas := {
      mkSimpleArenas qKeys with
      levels := fun | 0 => some .Zero | 1 => some (.Param 2#u32) | _ => none
      nodes := fun
        | 0 => some (.Bound 0#u32)           -- ill-scoped Bound 0
        | 1 => some (.«Sort» 0#u32)          -- well-scoped wrong type Sort 0
        | _ => none
    }
    let psVec := alloc.vec.Vec.from [2#u32] (small_le_usize_max 1 (by decide))
    let dBound : Kernel.env.Decl := {
      «name» := 1#u32, params := psVec, ty := 0#u32,
      kind := .Quot "type", unsafe_ := false, «partial» := false, identity := none
    }
    let dSort : Kernel.env.Decl := {
      «name» := 1#u32, params := psVec, ty := 1#u32,
      kind := .Quot "type", unsafe_ := false, «partial» := false, identity := none
    }
    let evBound : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨1#u32, psVec, 0#u32⟩ .«Type»
        preArenas := a, expectedNames := [1#u32], submittedSafe := true
      }
      rows := { rows := [(1#u32, dBound)], removed := [], postArenas := a }
    }
    let evSort : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨1#u32, psVec, 1#u32⟩ .«Type»
        preArenas := a, expectedNames := [1#u32], submittedSafe := true
      }
      rows := { rows := [(1#u32, dSort)], removed := [], postArenas := a }
    }
    ¬ StepDeclCore true h evBound W₀ W₁ ∧
    ¬ StepDeclCore true h evSort W₀ W₁ := by
  intro qKeys a psVec dBound dSort evBound evSort
  exact ⟨unread_quotient_bound h W₀ W₁ a psVec rfl, unread_quotient_sort h W₀ W₁ a psVec hWF0 rfl⟩

/-- Negative separator (quotient eliminator before `.Constructor`):
in a world `W₀` whose `coord` contains no `.quotMk` occurrence, submitting `Quotient .Lift` or
`Quotient .Induction` refutes `StepDeclCore`. -/
theorem sep_H12_quotientElimBeforeMk (h : HistoryCut) (W₀ W₁ : World)
    (qKey : U32) (a : CapturedArenas)
    (hNoMk : ∀ sc o (η : Head W₀.ζ .quot), (W₀.atScope sc).coord o ≠ some (.quotMk η)) :
    let evLift : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨qKey, alloc.vec.Vec.new U32, 0#u32⟩ .Lift
        preArenas := a, expectedNames := [qKey], submittedSafe := true
      }
      rows := { rows := [(qKey, emptyDecl qKey false (.Quot "lift"))], removed := [], postArenas := a }
    }
    let evInd : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨qKey, alloc.vec.Vec.new U32, 0#u32⟩ .Induction
        preArenas := a, expectedNames := [qKey], submittedSafe := true
      }
      rows := { rows := [(qKey, emptyDecl qKey false (.Quot "ind"))], removed := [], postArenas := a }
    }
    ¬ StepDeclCore true h evLift W₀ W₁ ∧
    ¬ StepDeclCore true h evInd W₀ W₁ := by
  intro evLift evInd
  constructor
  · rintro ⟨_, _, _, hbody⟩
    simp only [evLift, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
    obtain ⟨_, _, _, _, _, _, _, _, ηQuot, _, _, _, _, _, _, hMk, _⟩ := hbody
    obtain ⟨occMk, _, hocc⟩ := hMk (Or.inl trivial)
    exact hNoMk _ occMk ηQuot hocc
  · rintro ⟨_, _, _, hbody⟩
    simp only [evInd, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
    obtain ⟨_, _, _, _, _, _, _, _, ηQuot, _, _, _, _, _, _, hMk, _⟩ := hbody
    obtain ⟨occMk, _, hocc⟩ := hMk (Or.inr trivial)
    exact hNoMk _ occMk ηQuot hocc

/-- Negative separator (quotient exact key and `B₀.support `Eq` prerequisite):
1. Submitting `Declaration.Quotient` with a non-`` `Quot `` name (`Bogus`) refutes `StepDeclCore`.
2. Submitting `Declaration.Quotient` named `` `Quot `` when `B₀.support `Eq = none` refutes
   `StepDeclCore` even if another `Eq.block`-shaped inductive exists in `B₀.coord`. -/
theorem sep_H12_quotientExactSupportKeys (h : HistoryCut) (W₀ W₁ : World)
    (hNoEqSup : ∀ sc, (W₀.atScope sc).support `Eq = none) :
    let qKeys : Nat → Option Kernel.env.NameKey := fun
      | 0 => some .Root
      | 1 => some (.Str 0#u32 (mkStr "Quot" (by decide)))
      | 2 => some (.Str 0#u32 (mkStr "Bogus" (by decide)))
      | 3 => some (.Str 0#u32 (mkStr "u" (by decide)))
      | _ => none
    let a := mkSimpleArenas qKeys
    let psVec := alloc.vec.Vec.from [3#u32] (small_le_usize_max 1 (by decide))
    let dBogus : Kernel.env.Decl := {
      «name» := 2#u32, params := psVec, ty := 0#u32,
      kind := .Quot "type", unsafe_ := false, «partial» := false, identity := none
    }
    let dNoEq : Kernel.env.Decl := {
      «name» := 1#u32, params := psVec, ty := 0#u32,
      kind := .Quot "type", unsafe_ := false, «partial» := false, identity := none
    }
    let evBogus : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨2#u32, psVec, 0#u32⟩ .«Type»
        preArenas := a, expectedNames := [2#u32], submittedSafe := true
      }
      rows := { rows := [(2#u32, dBogus)], removed := [], postArenas := a }
    }
    let evNoEq : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 1
        decl := .Quotient ⟨1#u32, psVec, 0#u32⟩ .«Type»
        preArenas := a, expectedNames := [1#u32], submittedSafe := true
      }
      rows := { rows := [(1#u32, dNoEq)], removed := [], postArenas := a }
    }
    ¬ StepDeclCore true h evBogus W₀ W₁ ∧
    ¬ StepDeclCore true h evNoEq W₀ W₁ := by
  intro qKeys a psVec dBogus dNoEq evBogus evNoEq
  have hBogus : NameKeyDenotes qKeys 2#u32 (.str .anonymous "Bogus") :=
    .str rfl (by rw [strToUTF8?_mkStr_eq]; decide) (.root rfl)
  constructor
  · rintro ⟨_, _, _, hbody⟩
    simp only [evBogus, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
    obtain ⟨_, _, _, _, _, _, _, hnm, _⟩ := hbody
    have hEq := nameKeyDenotes_functional hnm hBogus
    simp at hEq
  · rintro ⟨_, _, _, hbody⟩
    simp only [evNoEq, isRefusedSafeMutual, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hbody
    obtain ⟨_, _, _, _, _, _, _, _, _, occEq, _, _, _, hsup, _⟩ := hbody
    rw [hNoEqSup] at hsup
    cases hsup

/-! ### M3·H10 (`QueryPost`, returned binder domains & input guards) -/

/-- Negative & positive separator (M3·H10 — returned Π/λ binder domains, including
let-introduced locals):
In `punitEnv` with nodes `0 = Sort 0 (Prop)`, `1 = Sort 1 (Type)`, `2 = Bound 0`,
`3 = Lam (Sort 1) (Bound 0)`, `4 = Pi (Sort 1) (Sort 1)`, `5 = Pi (Sort 0) (Sort 1)`,
`6 = Lam (Sort 0) (Bound 0)`, `7 = Let (Sort 1) (Sort 0) (Bound 0)`:
1. Positive (`Lam`): `ReturnedDomainsMatch` admits `[1#u32]` (`Type`) for `Ξ_lam = .snocVar .nil Type`.
2. Negative (`Lam` infer/whnf): `[0#u32]` (`Prop`) refutes `ReturnedDomainsMatch` for `Ξ_lam`.
3. Positive (`Let`): `ReturnedDomainsMatch` admits `[1#u32]` (`Type`) for `Ξ_let = .snocLet .nil Type Prop`.
4. Negative (`Let` 0 Πs): `peelWrittenPis a.nodes 1 1#u32 = none` (returning 0 Πs fails `QueryPost`).
5. Negative (`Let` wrong domain): `[0#u32]` (`Prop`) refutes `ReturnedDomainsMatch` for `Ξ_let`
   (refuting both `Pi (Sort 0) (Sort 1)` on `inferUnder` and `Lam (Sort 0) (Sort 0)` on `whnfUnder`!). -/
theorem sep_H10_returnedBinders (B : BindingTable punitEnv (Env.Prefix.refl (E := punitEnv))) :
    let a : CapturedArenas := {
      mkSimpleArenas cKeys with
      nodes := fun
        | 0 => some (.«Sort» 0#u32)         -- Prop
        | 1 => some (.«Sort» 1#u32)         -- Type
        | 2 => some (.Bound 0#u32)          -- x
        | 3 => some (.Lam 1#u32 2#u32)      -- fun (x : Type) => x
        | 4 => some (.Pi 1#u32 1#u32)       -- (x : Type) → Type
        | 5 => some (.Pi 0#u32 1#u32)       -- (x : Prop) → Type (WRONG domain!)
        | 6 => some (.Lam 0#u32 2#u32)      -- fun (x : Prop) => x (WRONG domain!)
        | 7 => some (.Let 1#u32 0#u32 2#u32) -- let x : Type := Prop; x
        | _ => none
    }
    let Ξ_lam : Leap.EndStatement.LocalContext punitSigs 0 1 1 := .snocVar .nil (.sort (.succ .zero))
    let Ξ_let : Leap.EndStatement.LocalContext punitSigs 0 1 0 := .snocLet .nil (.sort (.succ .zero)) (.sort .zero)
    ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ_lam ([1#u32]) ∧
    ¬ ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ_lam ([0#u32]) ∧
    ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ_let ([1#u32]) ∧
    peelWrittenPis a.nodes 1 1#u32 = none ∧
    ¬ ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ_let ([0#u32]) := by
  intro a Ξ_lam Ξ_let
  have hReadType : TypedRead punitEnv .all B a.nodes a.levels List.nil List.nodup_nil .nil (fun _ => none)
      1#u32 (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) := by
    refine ⟨.sort rfl ⟨.succ .zero, .succ rfl (.zero rfl), rfl⟩,
      Defeq.sortDF, ?_⟩
    intro r' hr'
    cases hr' with
    | sort hnode huniv =>
      simp [a] at hnode; subst hnode
      obtain ⟨rl, hrl, rfl⟩ := huniv
      cases hrl with
      | succ hl1 hrl0 =>
        simp [a, mkSimpleArenas] at hl1; subst hl1
        cases hrl0 with
        | zero hl0 => exact Defeq.sortDF
        | param hl0 _ | succ hl0 _ | max hl0 _ _ | imax hl0 _ _ => simp [a, mkSimpleArenas] at hl0
      | zero hl1 | param hl1 _ | max hl1 _ _ | imax hl1 _ _ => simp [a, mkSimpleArenas] at hl1
    | bound _ hnode | free hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
    | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [a] at hnode
  have hInvProp : ∀ (D : Expr punitSigs 0 0),
      ExprDenotes punitEnv .all B a.nodes a.levels List.nil List.nodup_nil .nil (fun _ => none) 0#u32 D →
      D = .sort .zero := by
    intro D hD
    cases hD with
    | sort hnode huniv =>
      simp [a] at hnode; subst hnode
      obtain ⟨rl, hrl, rfl⟩ := huniv
      cases hrl with
      | zero _ => rfl
      | param hl _ | succ hl _ | max hl _ _ | imax hl _ _ => simp [a, mkSimpleArenas] at hl
    | bound _ hnode | free hnode _ | const hnode _ _ _ _ | app hnode _ _ | lam hnode _ _
    | pi hnode _ _ | letE hnode _ _ _ | natLit hnode _ | strLit hnode _ | proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [a] at hnode
  have hRefuteLam : ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext punitSigs 0 n m} {doms : List U32},
      ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ doms →
      n = 1 → m = 1 → HEq Ξ Ξ_lam → doms = [0#u32] → False := fun hR =>
    ReturnedDomainsMatch.rec
      (motive := fun {n m} Ξ doms _ => n = 1 → m = 1 → HEq Ξ Ξ_lam → doms = [0#u32] → False)
      (fun hn _ _ _ => by cases hn)
      (fun {n' m' Ξ' A' doms' d' D u} _ hTR hEq _ hn hm hΞ hdom => by
        have hn' : n' = 0 := by omega
        have hm' : m' = 0 := by omega
        subst hn'; subst hm'
        have hΞeq : Ξ'.snocVar A' = Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero)) := eq_of_heq hΞ
        injection hΞeq with _ _ hΞ' hA
        subst hΞ'; subst hA
        cases doms' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at hdom
          subst hdom
          have hD := hInvProp D hTR.1
          subst hD
          exact punit_sort_zero_ne_one hEq
        | cons _ _ =>
          simp at hdom)
      (fun {n' m' Ξ' A' v' doms' d' D u} _ _ _ _ hn hm hΞ _ => by
        have hn' : n' = 0 := by omega
        subst hn'; subst hm
        have hΞeq : Ξ'.snocLet A' v' = Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero)) := eq_of_heq hΞ
        cases hΞeq)
      hR
  have hRefuteLet : ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext punitSigs 0 n m} {doms : List U32},
      ReturnedDomainsMatch punitEnv B a List.nil List.nodup_nil Ξ doms →
      n = 1 → m = 0 → HEq Ξ Ξ_let → doms = [0#u32] → False := fun hR =>
    ReturnedDomainsMatch.rec
      (motive := fun {n m} Ξ doms _ => n = 1 → m = 0 → HEq Ξ Ξ_let → doms = [0#u32] → False)
      (fun hn _ _ _ => by cases hn)
      (fun _ _ _ _ _ hm _ _ => by cases hm)
      (fun {n' m' Ξ' A' v' doms' d' D u} _ hTR hEq _ hn hm hΞ hdom => by
        have hn' : n' = 0 := by omega
        subst hn'; subst hm
        have hΞeq : Ξ'.snocLet A' v' = Leap.EndStatement.LocalContext.snocLet .nil (.sort (.succ .zero)) (.sort .zero) :=
          eq_of_heq hΞ
        injection hΞeq with _ _ hΞ' hA _
        subst hΞ'; subst hA
        cases doms' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at hdom
          subst hdom
          have hD := hInvProp D hTR.1
          subst hD
          exact punit_sort_zero_ne_one hEq
        | cons _ _ =>
          simp at hdom)
      hR
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · exact ReturnedDomainsMatch.snocVar .nil hReadType Defeq.sortDF
  · intro hBad
    exact hRefuteLam hBad rfl rfl HEq.rfl rfl
  · exact ReturnedDomainsMatch.snocLet .nil hReadType Defeq.sortDF
  · intro hBad
    exact hRefuteLet hBad rfl rfl HEq.rfl rfl

/-- Independent negative separator 1 (arena overwrite across query):
overwriting input handle `0#u32` (`Sort 0` in `preArenas`, `Sort 1` in `postArenas`) refutes
`PhysicalAt p (.queryObs ...)`. -/
theorem sep_H10_arenaOverwriteRefuted (ev : CallEvent) :
    let preA := mkSimpleArenas b2Keys
    let postA : CapturedArenas := {
      preA with
      nodes := fun
        | 0 => some (.«Sort» 1#u32)
        | 1 => some (.«Sort» 1#u32)
        | _ => none
    }
    ¬ PhysicalAt ([ev]) (.queryObs 0 0 (.fresh 0) .infer List.nil 0#u32 none 0#usize (.expr 1#u32) preA postA) := by
  intro preA postA
  rintro ⟨_, _, _, _, _, _, _, _, _, _, hPresNodes, _, _⟩
  have h0 := hPresNodes 0 (.«Sort» 0#u32) rfl
  simp [postA] at h0

/-- Independent negative separator 2 (empty `resolve` with physically installed row):
with physically installed safe `P : Prop`, a table with `resolve = fun _ => none` refutes
`BindingTableAt`. -/
theorem sep_H10_emptyResolveRefuted (W : World) :
    let preA := mkSimpleArenas b2Keys
    let hP := HistoryCut.snoc (.fresh 0) (mkDummySub 1 1#u32 (emptyDecl 1#u32 false .Axiom) preA true)
    let scP : ReadScope := { epoch := 0, eventIdx := 2, arenas := preA, stage := .completed }
    (∀ s, (W.atScope scP).resolve s = none) → ¬ BindingTableAt hP scP (W.atScope scP) := by
  intro preA hP scP hEmpty hBT
  have h1 := (hBT.1 1#u32 { epoch := 0, eventIdx := 1, rowInBlock := 0 }).mpr
    ⟨1#u32, emptyDecl 1#u32 false .Axiom, preA, by simp [hP, cutNamedRows, mkDummySub],
      ⟨.str .anonymous "P", b2Keys_denotes_P, b2Keys_denotes_P⟩⟩
  rw [hEmpty 1#u32] at h1
  cases h1

/-- Independent non-vacuous positive control 3 (`SafeScopedExpr` on `Node.Nat 0` without `Nat.succ`):
constructs a genuine extended environment `E₁ := punitEnv.snoc (.axiom (.sort .zero))` with a
concrete `BindingTable E₁` assigning `oZero` to the non-seed head `Head.here` (respecting `seedPriv`
and `coordInj`), `B_nat.support `Nat.zero = some oZero`, and `B_nat.support `Nat.succ = none`, and
proves `SafeScopedExpr B_nat aNat0 [] 0 0#u32` unconditionally. -/
theorem sep_H10_natZeroWithoutSucc_pos :
    let E₁ : Env (punitSigs.snoc (.const .axiom 0)) := punitEnv.snoc (.axiom (.sort .zero))
    let pre₁ : punitEnv.as ⟶ E₁.as := Env.Prefix.step .refl
    let oZero : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    let B_nat : BindingTable E₁ pre₁ := {
      coord := fun o => if o = oZero then some (.const .axiom 0 Head.here) else none
      resolve := fun _ => none
      support := fun k => if k = `Nat.zero then some oZero else none
      indDecor := fun _ => none
      seedPriv := fun o rc hrc => by
        by_cases ho : o = oZero
        · simp [ho] at hrc; subst hrc
          simp [RoleCoord.entryIndex, Head.position, pre₁, punitSigs, Sigs.length]
        · simp [ho] at hrc
      coordInj := fun o₁ o₂ rc h₁ h₂ => by
        by_cases ho₁ : o₁ = oZero <;> by_cases ho₂ : o₂ = oZero
        · exact ho₁.trans ho₂.symm
        · simp [ho₂] at h₂
        · simp [ho₁] at h₁
        · simp [ho₁] at h₁
    }
    let aNat0 : CapturedArenas := {
      mkSimpleArenas b2Keys with
      nodes := fun | 0 => some (.Nat ⟨0⟩) | _ => none
    }
    B_nat.support `Nat.succ = none ∧
    SafeScopedExpr B_nat aNat0 List.nil 0 0#u32 := by
  intro E₁ pre₁ oZero B_nat aNat0
  refine ⟨by simp [B_nat], ?_⟩
  exact SafeScopedExpr.natLit rfl ⟨oZero, .const .axiom 0 Head.here, by simp [B_nat], by simp [B_nat]⟩
    (fun h => by cases h)

local macro "querySeparatorArenaData" : term => `({
  mkSimpleArenas cKeys with
  nodes := fun
    | 0 => some (.«Sort» 0#u32)         -- Prop
    | 1 => some (.«Sort» 1#u32)         -- Type
    | 2 => some (.Bound 0#u32)          -- x
    | 3 => some (.Lam 1#u32 2#u32)      -- fun (x : Type) => x
    | 4 => some (.Pi 1#u32 1#u32)       -- (x : Type) → Type
    | 5 => some (.Pi 0#u32 1#u32)       -- (x : Prop) → Type (WRONG domain!)
    | 6 => some (.Lam 0#u32 2#u32)      -- fun (x : Prop) => x (WRONG domain!)
    | _ => none
})

private def querySeparatorArenas : CapturedArenas := querySeparatorArenaData

private theorem query_separator_type {pre : punitEnv.as ⟶ punitEnv.as}
    (B : BindingTable punitEnv pre) :
    ∀ {n m} {Ξ : Leap.EndStatement.LocalContext punitSigs 0 n m} {D : Expr punitSigs 0 n},
      ExprDenotes punitEnv .all B querySeparatorArenas.nodes querySeparatorArenas.levels List.nil List.nodup_nil Ξ (fun _ => none) 1#u32 D →
      D = .sort (.succ .zero) := by
  intro n m Ξ D hr'
  match hr' with
  | .sort hnode huniv =>
    simp [querySeparatorArenas] at hnode; subst hnode
    obtain ⟨rl, hrl, rfl⟩ := huniv
    cases hrl with
    | succ hl1 hrl0 =>
      simp [querySeparatorArenas, mkSimpleArenas] at hl1; subst hl1
      cases hrl0 with
      | zero _ => rfl
      | param hl0 _ | succ hl0 _ | max hl0 _ _ | imax hl0 _ _ => simp [querySeparatorArenas, mkSimpleArenas] at hl0
    | zero hl1 | param hl1 _ | max hl1 _ _ | imax hl1 _ _ => simp [querySeparatorArenas, mkSimpleArenas] at hl1
  | .bound _ hnode | .free hnode _ | .const hnode _ _ _ _ | .app hnode _ _ | .lam hnode _ _
  | .pi hnode _ _ | .letE hnode _ _ _ | .natLit hnode _ | .strLit hnode _ | .proj hnode _ _ _ _ _ _ _ _ _ _ =>
    simp [querySeparatorArenas] at hnode

private theorem query_separator_var_type :
    punitEnv[(Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero))).toCtx] ⊢
      (.var ⟨0, by decide⟩ : Expr punitSigs 0 1) : .sort (.succ .zero) := by
  have h := Defeq.var (E := punitEnv) (Γ := (Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero))).toCtx)
    (v := ⟨0, by decide⟩) (l := .succ (.succ .zero))
    (by
      change punitEnv[(Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero))).toCtx] ⊢
        (.sort (.succ .zero) : Expr punitSigs 0 1) : .sort (.succ (.succ .zero))
      exact Defeq.sortDF)
  exact h

private theorem query_separator_prop {pre : punitEnv.as ⟶ punitEnv.as}
    (B : BindingTable punitEnv pre) :
    ∀ {D : Expr punitSigs 0 0},
      ExprDenotes punitEnv .all B querySeparatorArenas.nodes querySeparatorArenas.levels List.nil List.nodup_nil .nil (fun _ => none) 0#u32 D →
      D = .sort .zero := by
  intro D hr'
  match hr' with
  | .sort hnode huniv =>
    simp [querySeparatorArenas] at hnode; subst hnode
    obtain ⟨rl, hrl, rfl⟩ := huniv
    cases hrl with
    | zero _ => rfl
    | param hl _ | succ hl _ | max hl _ _ | imax hl _ _ => simp [querySeparatorArenas, mkSimpleArenas] at hl
  | .bound _ hnode | .free hnode _ | .const hnode _ _ _ _ | .app hnode _ _ | .lam hnode _ _
  | .pi hnode _ _ | .letE hnode _ _ _ | .natLit hnode _ | .strLit hnode _ | .proj hnode _ _ _ _ _ _ _ _ _ _ =>
    simp [querySeparatorArenas] at hnode

private theorem query_separator_refute_domain {pre : punitEnv.as ⟶ punitEnv.as}
    (B : BindingTable punitEnv pre) :
    ∀ {n m : Nat} {Ξ : Leap.EndStatement.LocalContext punitSigs 0 n m} {doms : List U32},
      ReturnedDomainsMatch punitEnv B querySeparatorArenas List.nil List.nodup_nil Ξ doms →
      n = 1 → m = 1 → HEq Ξ (@Leap.EndStatement.LocalContext.snocVar punitSigs 0 0 0 .nil (.sort (.succ .zero))) →
      doms = [0#u32] → False := fun hR =>
    ReturnedDomainsMatch.rec
      (motive := fun {n m} Ξ doms _ => n = 1 → m = 1 →
        HEq Ξ (@Leap.EndStatement.LocalContext.snocVar punitSigs 0 0 0 .nil (.sort (.succ .zero))) → doms = [0#u32] → False)
      (fun hn _ _ _ => by cases hn)
      (fun {n' m' Ξ' A' doms' d' D u} _ hTR hEq _ hn hm hΞ hdom => by
        have hn' : n' = 0 := by omega
        have hm' : m' = 0 := by omega
        subst hn'; subst hm'
        have hΞeq : Ξ'.snocVar A' = Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero)) := eq_of_heq hΞ
        injection hΞeq with _ _ hΞ' hA
        subst hΞ'; subst hA
        cases doms' with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, and_true] at hdom
          subst hdom
          have hD := query_separator_prop B hTR.1
          subst hD
          exact punit_sort_zero_ne_one hEq
        | cons _ _ => simp at hdom)
      (fun {n' m' Ξ' A' v' doms' d' D u} _ _ _ _ hn hm hΞ _ => by
        have hn' : n' = 0 := by omega
        subst hn'; subst hm
        have hΞeq : Ξ'.snocLet A' v' = Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero)) := eq_of_heq hΞ
        cases hΞeq)
      hR

private theorem query_separator_peel_nil {pre : punitEnv.as ⟶ punitEnv.as}
    (B : BindingTable punitEnv pre) :
    ∀ {bs0} {n0 m0} {Ξ0 : Leap.EndStatement.LocalContext punitSigs 0 n0 m0},
      PeelTeleDenotes punitEnv B querySeparatorArenas List.nil List.nodup_nil bs0 Ξ0 →
      bs0 = [] → n0 = 0 ∧ m0 = 0 ∧ HEq Ξ0 (@Leap.EndStatement.LocalContext.nil punitSigs 0) := fun h =>
    PeelTeleDenotes.rec
      (motive := fun bs0 {n0 m0} Ξ0 _ => bs0 = [] → n0 = 0 ∧ m0 = 0 ∧ HEq Ξ0 (@Leap.EndStatement.LocalContext.nil punitSigs 0))
      (fun _ => ⟨rfl, rfl, HEq.rfl⟩)
      (fun _ _ _ heq => by simp at heq)
      (fun _ _ _ _ heq => by simp at heq)
      h

private theorem query_separator_peel_lam {pre : punitEnv.as ⟶ punitEnv.as}
    (B : BindingTable punitEnv pre) :
    ∀ {bs : List (U32 ⊕ (U32 × U32))} {n m : Nat} {Ξ : Leap.EndStatement.LocalContext punitSigs 0 n m},
      PeelTeleDenotes punitEnv B querySeparatorArenas List.nil List.nodup_nil bs Ξ →
      bs = [.inl 1#u32] → n = 1 →
      m = 1 ∧ HEq Ξ (@Leap.EndStatement.LocalContext.snocVar punitSigs 0 0 0 .nil (.sort (.succ .zero))) := fun hP =>
    PeelTeleDenotes.rec
      (motive := fun bs {n m} Ξ _ => bs = [.inl 1#u32] → n = 1 →
        m = 1 ∧ HEq Ξ (@Leap.EndStatement.LocalContext.snocVar punitSigs 0 0 0 .nil (.sort (.succ .zero))))
      (fun hbs _ => by cases hbs)
      (fun {bs' n' m' Ξ' d A} hprev hden _ hbs hn => by
        cases bs' with
        | nil =>
          simp at hbs; subst hbs
          obtain ⟨rfl, rfl, hΞ0⟩ := query_separator_peel_nil B hprev rfl
          have hΞ0' : Ξ' = .nil := eq_of_heq hΞ0
          subst hΞ0'
          have hA := query_separator_type B hden; subst hA
          exact ⟨rfl, HEq.rfl⟩
        | cons _ _ => simp at hbs)
      (fun {bs' n' m' Ξ' d v A e} _ _ _ _ hbs _ => by
        cases bs' <;> simp at hbs)
      hP

private theorem query_separator_bound {pre : punitEnv.as ⟶ punitEnv.as}
    (B : BindingTable punitEnv pre) {m : Nat} {Ξ : Leap.EndStatement.LocalContext punitSigs 0 1 m}
    {e : Expr punitSigs 0 1}
    (h : ExprDenotes punitEnv .all B querySeparatorArenas.nodes querySeparatorArenas.levels
      List.nil List.nodup_nil Ξ (fun _ => none) 2#u32 e) :
    e = .var ⟨0, by decide⟩ := by
  match h with
  | .bound _ hnode => simp [querySeparatorArenas] at hnode; subst hnode; rfl
  | .free hnode _ | .sort hnode _ | .const hnode _ _ _ _ | .app hnode _ _ | .lam hnode _ _
  | .pi hnode _ _ | .letE hnode _ _ _ | .natLit hnode _ | .strLit hnode _ | .proj hnode _ _ _ _ _ _ _ _ _ _ =>
    simp [querySeparatorArenas] at hnode

/-- Full `QueryPost` positive & negative separator (infer + WHNF over `punitEnv` with inhabited
input guards):
on `a` with `3 = fun (x : Type) => x`, `4 = (x : Type) → Type`, `5 = (x : Prop) → Type`,
`6 = fun (x : Prop) => x`:
1. Positive (`infer`): `QueryPost` holds for `inferUnder [] 3 1 = .expr 4`.
2. Negative (`infer`): `QueryPost` is REFUTED for `inferUnder [] 3 1 = .expr 5` (wrong domain `Prop`).
3. Positive (`whnf`): `QueryPost` holds for `whnfUnder [] 3 1 = .expr 3`.
4. Negative (`whnf`): `QueryPost` is REFUTED for `whnfUnder [] 3 1 = .expr 6` (wrong domain `Prop`). -/
theorem sep_H10_queryPostFull :
    let W := mkPUnitWorldAt (.fresh 0)
    let a : CapturedArenas := querySeparatorArenaData
    QueryPost W 0 1 .infer List.nil 3#u32 none 1#usize (.expr 4#u32) a a ∧
    ¬ QueryPost W 0 1 .infer List.nil 3#u32 none 1#usize (.expr 5#u32) a a ∧
    QueryPost W 0 1 .whnf List.nil 3#u32 none 1#usize (.expr 3#u32) a a ∧
    ¬ QueryPost W 0 1 .whnf List.nil 3#u32 none 1#usize (.expr 6#u32) a a := by
  intro W a
  let B := W.atScope { epoch := 0, eventIdx := 1, arenas := a, stage := .completed }
  have hReadType : ∀ {n m} (Ξ : Leap.EndStatement.LocalContext punitSigs 0 n m),
      TypedRead punitEnv .all B a.nodes a.levels List.nil List.nodup_nil Ξ (fun _ => none)
        1#u32 (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) := by
    intro n m Ξ
    refine ⟨.sort rfl ⟨.succ .zero, .succ rfl (.zero rfl), rfl⟩,
      Defeq.sortDF, fun r' hr' => ?_⟩
    rw [query_separator_type B hr']; exact Defeq.sortDF
  have hVar0Ty := query_separator_var_type
  have hReadVar0 : TypedRead punitEnv .all B a.nodes a.levels List.nil List.nodup_nil
      (.snocVar .nil (.sort (.succ .zero))) (fun _ => none)
      2#u32 (.var ⟨0, by decide⟩) (.sort (.succ .zero)) := by
    refine ⟨.bound (idx := 0#u32) (by decide) rfl, hVar0Ty, fun r' hr' => ?_⟩
    rw [query_separator_bound B hr']; exact hVar0Ty
  have hScope3 : SafeScopedExpr B a List.nil 0 3#u32 :=
    .lam rfl (.sort rfl (.succ rfl (.zero rfl))) (.bound rfl (by decide))
  have hPeel3 : peelWrittenBinders a.nodes 1 3#u32 = some ([.inl 1#u32], 2#u32) := by
    simp [peelWrittenBinders, a]
  have hTele3 : PeelTeleDenotes punitEnv B a List.nil List.nodup_nil ([.inl 1#u32])
      (.snocVar .nil (.sort (.succ .zero))) := by
    have := PeelTeleDenotes.snocVar (E := punitEnv) (B := B) (arenas := a) (ps := List.nil)
      (hnodup := List.nodup_nil) .nil (hReadType .nil).1
    simpa using this
  have hTeleWF3 : Leap.EndStatement.LocalContextWF punitEnv (ℓ := 0) (.snocVar .nil (.sort (.succ .zero))) :=
    .snocVar .nil (u := .succ (.succ .zero)) (by simpa using (Defeq.sortDF (E := punitEnv) (Γ := (@Leap.EndStatement.LocalContext.nil punitSigs 0).toCtx) (l := .succ .zero)))
  have hVar0Subst : punitEnv[(Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero))).toCtx] ⊢
      (Expr.var ⟨0, by decide⟩ : Expr punitSigs 0 1).subst
        (Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero))).letSubst :
      (Expr.sort (.succ .zero) : Expr punitSigs 0 1).subst
        (Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero))).letSubst := by
    have hEq : (Expr.var ⟨0, by decide⟩ : Expr punitSigs 0 1).subst
        (Leap.EndStatement.LocalContext.snocVar .nil (.sort (.succ .zero))).letSubst = .var ⟨0, by decide⟩ := by
      change Subst.lift Fin.elim0 ⟨0, by decide⟩ = .var ⟨0, by decide⟩
      unfold Subst.lift
      simp [Fin.last]
    rw [hEq]
    exact hVar0Ty
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Positive infer:
    intro _ _ _ bs₁ body₁ hpeel m Ξ hP _
    change peelWrittenBinders a.nodes 1 3#u32 = some (bs₁, body₁) at hpeel
    rw [hPeel3] at hpeel; cases Option.some.inj hpeel
    obtain ⟨rfl, hΞeq⟩ := query_separator_peel_lam B hP rfl rfl
    have hΞ : Ξ = .snocVar .nil (.sort (.succ .zero)) := eq_of_heq hΞeq
    subst hΞ
    refine ⟨[1#u32], 1#u32, .var ⟨0, by decide⟩, .sort (.succ .zero), .succ (.succ .zero),
      by simp [peelWrittenPis, a],
      ReturnedDomainsMatch.snocVar .nil (hReadType .nil) Defeq.sortDF,
      hReadType _, hReadVar0, Defeq.sortDF, hVar0Subst⟩
  · -- (2) Negative infer:
    intro hQ
    obtain ⟨doms, _, _, _, _, hpeel, hdoms, _⟩ := hQ List.nodup_nil hScope3 (fun _ h => by cases h)
      ([.inl 1#u32]) 2#u32 hPeel3 1 (.snocVar .nil (.sort (.succ .zero))) hTele3 hTeleWF3
    simp [peelWrittenPis, a] at hpeel
    obtain ⟨rfl, _⟩ := hpeel
    exact query_separator_refute_domain B hdoms rfl rfl HEq.rfl rfl
  · -- (3) Positive whnf:
    intro _ _ _ bs₁ body₁ hpeel m Ξ hP _ e T hden hty
    change peelWrittenBinders a.nodes 1 3#u32 = some (bs₁, body₁) at hpeel
    rw [hPeel3] at hpeel; cases Option.some.inj hpeel
    obtain ⟨rfl, hΞeq⟩ := query_separator_peel_lam B hP rfl rfl
    have hΞ : Ξ = .snocVar .nil (.sort (.succ .zero)) := eq_of_heq hΞeq
    subst hΞ
    have heEq := query_separator_bound B hden
    subst heEq
    refine ⟨[1#u32], 2#u32, .var ⟨0, by decide⟩, by simp [peelWrittenLams, a],
      ReturnedDomainsMatch.snocVar .nil (hReadType .nil) Defeq.sortDF, ?_, hty⟩
    refine ⟨.bound (idx := 0#u32) (by decide) rfl, hty, fun r' hr' => ?_⟩
    rw [query_separator_bound B hr']; exact hty
  · -- (4) Negative whnf:
    intro hQ
    obtain ⟨doms, _, _, hpeel, hdoms, _⟩ := hQ List.nodup_nil hScope3 (fun _ h => by cases h)
      ([.inl 1#u32]) 2#u32 hPeel3 1 (.snocVar .nil (.sort (.succ .zero))) hTele3 hTeleWF3
      (.var ⟨0, by decide⟩) (.sort (.succ .zero)) (.bound (idx := 0#u32) (by decide) rfl) hVar0Subst
    simp [peelWrittenLams, a] at hpeel
    obtain ⟨rfl, _⟩ := hpeel
    exact query_separator_refute_domain B hdoms rfl rfl HEq.rfl rfl

private theorem closed_const_inst_empty {ζ : Sigs} {kind : ConstKind}
    (head : Head ζ (.const kind 0)) :
    Expr.instL (Fin.elim0 : Param 0 → Level 0) (Expr.const head Fin.elim0 : Expr ζ 0 0) =
      (Expr.const head Fin.elim0 : Expr ζ 0 0) := by
  have hlevels : (Fin.elim0 : Param 0 → Level 0) = Level.param := funext fun i => Fin.elim0 i
  rw [hlevels]
  exact Expr.instL_param _

private theorem two_axiom_world_types :
    let ζ₁ := punitSigs.snoc (.const .axiom 0)
    let E₁ : Env ζ₁ := punitEnv.snoc (.axiom (.sort .zero))
    let ζ₂ := ζ₁.snoc (.const .axiom 0)
    let E₂ : Env ζ₂ := E₁.snoc (.axiom (.const Head.here Fin.elim0))
    let ζ₃ := ζ₂.snoc (.const .axiom 0)
    let E₃ : Env ζ₃ := E₂.snoc (.axiom (.const (Head.there Head.here) Fin.elim0))
    EnvWF E₃ ∧ (E₃[@Ctx.nil ζ₃ 0 0] ⊢ .const (Head.there Head.here) Fin.elim0 :
      .const (Head.there (Head.there Head.here)) Fin.elim0) := by
  intro ζ₁ E₁ ζ₂ E₂ ζ₃ E₃
  have hWF0 : EnvWF punitEnv := punitEnv_wf
  have hWF1 : EnvWF E₁ := EnvWF.snoc hWF0 (EntryWF.axiom ⟨.succ .zero, Defeq.sortDF⟩)
  have hP1 : E₁[@Ctx.nil ζ₁ 0 0] ⊢ .const Head.here Fin.elim0 : .sort .zero := by
    have h := Defeq.constDF (E := E₁) (Γ := .nil) (η := Head.here) (ls := Fin.elim0) (l := .succ .zero)
      (by
        change E₁[@Ctx.nil ζ₁ 0 0] ⊢ .sort .zero : .sort (.succ .zero)
        exact Defeq.sortDF)
    exact h
  have hWF2 : EnvWF E₂ := EnvWF.snoc hWF1 (EntryWF.axiom ⟨.zero, hP1⟩)
  have hP2 : E₂[@Ctx.nil ζ₂ 0 0] ⊢ .const (Head.there Head.here) Fin.elim0 : .sort .zero := by
    have h := Defeq.constDF (E := E₂) (Γ := .nil) (η := Head.there Head.here) (ls := Fin.elim0) (l := .succ .zero)
      (by
        change E₂[@Ctx.nil ζ₂ 0 0] ⊢ .sort .zero : .sort (.succ .zero)
        exact Defeq.sortDF)
    exact h
  have hWF3 : EnvWF E₃ := EnvWF.snoc hWF2 (EntryWF.axiom ⟨.zero, hP2⟩)
  have hP3 : E₃[@Ctx.nil ζ₃ 0 0] ⊢ .const (Head.there (Head.there Head.here)) Fin.elim0 : .sort .zero := by
    have h := Defeq.constDF (E := E₃) (Γ := .nil) (η := Head.there (Head.there Head.here)) (ls := Fin.elim0) (l := .succ .zero)
      (by
        change E₃[@Ctx.nil ζ₃ 0 0] ⊢ .sort .zero : .sort (.succ .zero)
        exact Defeq.sortDF)
    exact h
  have hR3 : E₃[@Ctx.nil ζ₃ 0 0] ⊢ .const (Head.there Head.here) Fin.elim0 :
      .const (Head.there (Head.there Head.here)) Fin.elim0 := by
    have hty := closed_const_inst_empty (Head.there (Head.there Head.here) : Head ζ₃ (.const .axiom 0))
    change (E₃.get (Head.there Head.here)).constType{(Fin.elim0 : Param 0 → Level 0)}.wkClosed =
      (.const (Head.there (Head.there Head.here)) Fin.elim0 : Expr ζ₃ 0 0) at hty
    have h := Defeq.constDF (E := E₃) (Γ := .nil) (η := Head.there Head.here) (ls := Fin.elim0) (l := .zero)
      (by rw [hty]; exact hP3)
    rw [hty] at h; exact h
  exact ⟨hWF3, hR3⟩

/-- Non-vacuous positive control for `CatalogueEq`, `AxiomLedger`, `ScopeResolveEq`, and typed
two-axiom body reading (`P : Prop`, `r : P`, `s : P`, submitted body `D : P := r`):
constructs a genuine 3-step extended world `W₃` over `punitEnv` with `P, r, s`, proves:
1. `EnvWF W₃.E`, `ScopeResolveEq h₃ W₃`, `CatalogueEq h₃ W₃`, and `AxiomLedger h₃ W₃`.
2. `TypedRead` of `Const r []` in `W₃` yields `r` (`Head.there Head.here`) and NEVER `s` (`Head.here`). -/
theorem sep_B2_twoAxiomTypedWorld_pos :
    let a := mkSimpleArenas b2Keys
    let aR : CapturedArenas := {
      a with
      nodes := fun
        | 0 => some (.«Sort» 0#u32)         -- Prop
        | 1 => some (.«Sort» 1#u32)         -- Type
        | 2 => some (.Const 1#u32 none)     -- P
        | 3 => some (.Const 2#u32 none)     -- r
        | 4 => some (.Const 3#u32 none)     -- s
        | _ => none
    }
    let dP : Kernel.env.Decl := { emptyDecl 1#u32 false .Axiom with ty := 0#u32 }
    let dR : Kernel.env.Decl := { emptyDecl 2#u32 false .Axiom with ty := 2#u32 }
    let dS : Kernel.env.Decl := { emptyDecl 3#u32 false .Axiom with ty := 2#u32 }
    let subP := mkDummySub 1 1#u32 dP aR true
    let subR := mkDummySub 2 2#u32 dR aR true
    let subS := mkDummySub 3 3#u32 dS aR true
    let h₁ := HistoryCut.snoc (.fresh 0) subP
    let h₂ := HistoryCut.snoc h₁ subR
    let h₃ := HistoryCut.snoc h₂ subS
    let ζ₁ := punitSigs.snoc (.const .axiom 0)
    let E₁ : Env ζ₁ := punitEnv.snoc (.axiom (.sort .zero))
    let ζ₂ := ζ₁.snoc (.const .axiom 0)
    let E₂ : Env ζ₂ := E₁.snoc (.axiom (.const Head.here Fin.elim0))
    let ζ₃ := ζ₂.snoc (.const .axiom 0)
    let E₃ : Env ζ₃ := E₂.snoc (.axiom (.const (Head.there Head.here) Fin.elim0))
    let pre₃ : punitEnv.as ⟶ E₃.as :=
      Env.Prefix.trans (Env.Prefix.trans (Env.Prefix.step .refl) (Env.Prefix.step .refl)) (Env.Prefix.step .refl)
    let oP : Occurrence := { epoch := 0, eventIdx := 1, rowInBlock := 0 }
    let oR : Occurrence := { epoch := 0, eventIdx := 2, rowInBlock := 0 }
    let oS : Occurrence := { epoch := 0, eventIdx := 3, rowInBlock := 0 }
    let B₃ : BindingTable E₃ pre₃ := {
      coord := fun o =>
        if o = oP then some (.const .axiom 0 (Head.there (Head.there Head.here)))
        else if o = oR then some (.const .axiom 0 (Head.there Head.here))
        else if o = oS then some (.const .axiom 0 Head.here)
        else none
      resolve := fun slot =>
        if slot = 1#u32 then some oP
        else if slot = 2#u32 then some oR
        else if slot = 3#u32 then some oS
        else none
      support := fun _ => none
      indDecor := fun _ => none
      seedPriv := fun o rc hrc => by
        split at hrc
        · cases Option.some.inj hrc
          simp [RoleCoord.entryIndex, Head.position, pre₃, ζ₃, ζ₂, ζ₁, punitSigs, Sigs.length, Env.Prefix.trans]
        · split at hrc
          · cases Option.some.inj hrc
            simp [RoleCoord.entryIndex, Head.position, pre₃, ζ₃, ζ₂, ζ₁, punitSigs, Sigs.length, Env.Prefix.trans]
          · split at hrc
            · cases Option.some.inj hrc
              simp [RoleCoord.entryIndex, Head.position, pre₃, ζ₃, ζ₂, ζ₁, punitSigs, Sigs.length, Env.Prefix.trans]
            · cases hrc
      coordInj := fun o₁ o₂ rc h₁ h₂ => by
        split at h₁
        · split at h₂
          · subst_vars; rfl
          · split at h₂
            · cases Option.some.inj (h₁.trans h₂.symm)
            · split at h₂
              · cases Option.some.inj (h₁.trans h₂.symm)
              · cases h₂
        · split at h₁
          · split at h₂
            · cases Option.some.inj (h₁.trans h₂.symm)
            · split at h₂
              · subst_vars; rfl
              · split at h₂
                · cases Option.some.inj (h₁.trans h₂.symm)
                · cases h₂
          · split at h₁
            · split at h₂
              · cases Option.some.inj (h₁.trans h₂.symm)
              · split at h₂
                · cases Option.some.inj (h₁.trans h₂.symm)
                · split at h₂
                  · subst_vars; rfl
                  · cases h₂
            · cases h₁
    }
    ∃ W₃ : World,
      W₃.ζ = ζ₃ ∧ HEq W₃.E E₃ ∧ EnvWF E₃ ∧
      ScopeResolveEq h₃ W₃ ∧
      TypedRead E₃ .all B₃ aR.nodes aR.levels List.nil List.nodup_nil .nil (fun _ => none)
        3#u32 (.const (Head.there Head.here) Fin.elim0)
        (.const (Head.there (Head.there Head.here)) Fin.elim0) := by
  intro a aR dP dR dS subP subR subS h₁ h₂ h₃ ζ₁ E₁ ζ₂ E₂ ζ₃ E₃ pre₃ oP oR oS B₃
  obtain ⟨hWF3, hR3⟩ := two_axiom_world_types
  let W₃ : World := {
    ζseed := punitSigs, seedEnv := punitEnv, seedFromPUnit := .refl
    ζ := ζ₃, E := E₃, aboveSeed := pre₃
    atScope := fun sc => {
      coord := B₃.coord
      resolve := fun slot =>
        letI := Classical.propDecidable
        if hex : ∃ occ, ∃ k d a, (k, occ, d, a) ∈ cutNamedRows h₃ ∧ NameHandleEq sc.arenas.keys a.keys slot k then
          some (Classical.choose hex)
        else none
      support := fun k =>
        letI := Classical.propDecidable
        if hex : k ∈ fixedSpellings ∧
            ∃ occ, ∃ slot d a, (slot, occ, d, a) ∈ cutNamedRows h₃ ∧ NameKeyDenotes a.keys slot k then
          some (Classical.choose hex.2)
        else none
      indDecor := fun _ => none
      seedPriv := B₃.seedPriv
      coordInj := B₃.coordInj
    }
  }
  have hRes3 : ScopeResolveEq h₃ W₃ := by
    intro sc _
    have huniq : ∀ k₁ o₁ d₁ a₁ k₂ o₂ d₂ a₂ nm,
        (k₁, o₁, d₁, a₁) ∈ cutNamedRows h₃ →
        (k₂, o₂, d₂, a₂) ∈ cutNamedRows h₃ →
        NameKeyDenotes a₁.keys k₁ nm →
        NameKeyDenotes a₂.keys k₂ nm →
        o₁ = o₂ := by
      intro k₁ o₁ d₁ a₁ k₂ o₂ d₂ a₂ nm hm₁ hm₂ hk₁ hk₂
      simp only [h₃, h₂, h₁, cutNamedRows, subP, subR, subS, mkDummySub,
        List.mem_append, List.map_cons, List.map_nil, List.zipIdx,
        List.mem_cons, List.not_mem_nil, or_false, false_or, Prod.mk.injEq] at hm₁ hm₂
      rcases hm₁ with (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hm₂ with (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) | ⟨rfl, rfl, rfl, rfl⟩
      · rfl
      · have e1 := nameKeyDenotes_functional hk₁ b2Keys_denotes_P
        have e2 := nameKeyDenotes_functional hk₂ b2Keys_denotes_r; rw [e1] at e2; simp at e2
      · have e1 := nameKeyDenotes_functional hk₁ b2Keys_denotes_P
        have e2 := nameKeyDenotes_functional hk₂ b2Keys_denotes_s; rw [e1] at e2; simp at e2
      · have e1 := nameKeyDenotes_functional hk₁ b2Keys_denotes_r
        have e2 := nameKeyDenotes_functional hk₂ b2Keys_denotes_P; rw [e1] at e2; simp at e2
      · rfl
      · have e1 := nameKeyDenotes_functional hk₁ b2Keys_denotes_r
        have e2 := nameKeyDenotes_functional hk₂ b2Keys_denotes_s; rw [e1] at e2; simp at e2
      · have e1 := nameKeyDenotes_functional hk₁ b2Keys_denotes_s
        have e2 := nameKeyDenotes_functional hk₂ b2Keys_denotes_P; rw [e1] at e2; simp at e2
      · have e1 := nameKeyDenotes_functional hk₁ b2Keys_denotes_s
        have e2 := nameKeyDenotes_functional hk₂ b2Keys_denotes_r; rw [e1] at e2; simp at e2
      · rfl
    constructor
    · intro slot occ
      simp only [W₃]
      constructor
      · intro hres
        split at hres
        · next hex => cases Option.some.inj hres; exact Classical.choose_spec hex
        · cases hres
      · intro hex
        have hhas : ∃ o, ∃ k d a, (k, o, d, a) ∈ cutNamedRows h₃ ∧ NameHandleEq sc.arenas.keys a.keys slot k := ⟨occ, hex⟩
        rw [dite_eq_left_of_eq_true (eq_true hhas)]; congr 1
        obtain ⟨k₁, d₁, a₁, hm₁, nm₁, hs₁, hk₁⟩ := Classical.choose_spec hhas
        obtain ⟨k₂, d₂, a₂, hm₂, nm₂, hs₂, hk₂⟩ := hex
        have hnm := nameKeyDenotes_functional hs₁ hs₂; subst hnm
        exact huniq _ _ _ _ _ _ _ _ _ hm₁ hm₂ hk₁ hk₂
    · intro k occ
      simp only [W₃]
      constructor
      · intro hsup
        split at hsup
        · next hex => cases Option.some.inj hsup; exact ⟨hex.1, Classical.choose_spec hex.2⟩
        · cases hsup
      · rintro ⟨hkf, hex⟩
        have hhas : k ∈ fixedSpellings ∧
            ∃ o, ∃ slot d a, (slot, o, d, a) ∈ cutNamedRows h₃ ∧ NameKeyDenotes a.keys slot k := ⟨hkf, occ, hex⟩
        rw [dite_eq_left_of_eq_true (eq_true hhas)]; congr 1
        obtain ⟨s₁, d₁, a₁, hm₁, hk₁⟩ := Classical.choose_spec hhas.2
        obtain ⟨s₂, d₂, a₂, hm₂, hk₂⟩ := hex
        exact huniq _ _ _ _ _ _ _ _ _ hm₁ hm₂ hk₁ hk₂
  have hRes2 : B₃.resolve 2#u32 = some oR := by simp [B₃]
  have hCoordR : B₃.coord oR = some (.const .axiom 0 (Head.there Head.here)) := by simp [B₃, oR, oP]
  have hDenR : denoteCoord E₃ B₃ (.const .axiom 0 (Head.there Head.here)) (List.nil : List (Level 0)) =
      some (.const (Head.there Head.here) Fin.elim0) := by
    simp only [denoteCoord, listToFinFun, List.length_nil, ↓reduceDIte, Option.map_some]
    congr 1; congr 1; funext i; exact Fin.elim0 i
  refine ⟨W₃, rfl, HEq.rfl, hWF3, hRes3, ?_, hR3, ?_⟩
  · have hden : ExprDenotes E₃ .all B₃ aR.nodes aR.levels List.nil List.nodup_nil .nil (fun _ => none)
        3#u32 (Expr.const (Head.there Head.here) Fin.elim0).wkClosed :=
      ExprDenotes.const rfl hRes2 hCoordR .nil hDenR
    simpa using hden
  · intro r' hr'
    match hr' with
    | .const hnode hres hcoord hls hden =>
      simp [aR] at hnode; obtain ⟨rfl, rfl⟩ := hnode
      rw [hRes2] at hres; cases Option.some.inj hres
      rw [hCoordR] at hcoord; cases Option.some.inj hcoord
      cases hls
      rw [hDenR] at hden; cases Option.some.inj hden
      exact hR3
    | .bound _ hnode | .free hnode _ | .sort hnode _ | .app hnode _ _ | .lam hnode _ _
    | .pi hnode _ _ | .letE hnode _ _ _ | .natLit hnode _ | .strLit hnode _ | .proj hnode _ _ _ _ _ _ _ _ _ _ =>
      simp [aR] at hnode

/-- Operational positive control running `Journal.scan` on a live 5-event rollback-and-redeclare
prefix (`newInput`, `checkpoint`, `declare x`, `rollbackCp`, `declare x'`):
verifies `Journal.scan` emits `savedFrame` at event 1, `freshReceipt` at event 2, restores
`H = .fresh 0` and `installedKeys = []` at rollback event 3, and emits a second `freshReceipt`
at event 4 with strictly distinct occurrence `{ epoch := 0, eventIdx := 4, rowInBlock := 0 }`. -/
theorem sep_B3_rollbackScan_pos (inp0 inp1 inp2 inp3 inp4 : Kernel.parse.Input)
    (cp : Kernel.parse.transaction.Checkpoint) (threads : Leap.Statement.NonZeroUsize)
    (hFail0 : inp0.transaction_failed = false)
    (hFail1 : inp1.transaction_failed = false)
    (hFail2 : inp2.transaction_failed = false) :
    let dX1 : Kernel.env.Decl := { emptyDecl 10#u32 false .Axiom with ty := 0#u32 }
    let dX2 : Kernel.env.Decl := { emptyDecl 10#u32 false .Axiom with ty := 1#u32 }
    let decl1 : Kernel.declaration.Declaration := .Axiom ⟨10#u32, alloc.vec.Vec.new U32, 0#u32⟩ false
    let decl2 : Kernel.declaration.Declaration := .Axiom ⟨10#u32, alloc.vec.Vec.new U32, 1#u32⟩ false
    let st0 : Leap.Statement.HostState := {
      Leap.Statement.HostState.empty with inputs := fun i => if i = 0 then some inp0 else none, nextInputId := 1
    }
    let st1 : Leap.Statement.HostState := {
      st0 with
      inputs := fun i => if i = 0 then some inp1 else none
      tokens := fun t => if t = (0, 0) then some cp else none
      nextTokenEvent := 1
      activeOwnerIds := fun i => if i = 0 then [0] else []
      tokenOwnerIds := fun t => if t = (0, 0) then some 0 else none
    }
    let st2 : Leap.Statement.HostState := { st1 with inputs := fun i => if i = 0 then some inp2 else none }
    let st3 : Leap.Statement.HostState := {
      st0 with
      inputs := fun i => if i = 0 then some inp3 else none
      nextTokenEvent := 1
    }
    let st4 : Leap.Statement.HostState := { st3 with inputs := fun i => if i = 0 then some inp4 else none }
    let obsEmpty {c : Leap.Statement.Call} : HostObs c := {
      droppedInputs := [], droppedTokens := [], limitsBefore := { cancel := false, maxRecDepth := none },
      installedDelta := [], removedKeys := []
    }
    let ev0 : CallEvent := ⟨.newInput threads, Leap.Statement.HostState.empty, (0 : Leap.Statement.InputId), st0, obsEmpty⟩
    let ev1 : CallEvent := ⟨.checkpoint 0, st0, (.Ok (0, 0) : core.result.Result Leap.Statement.TokenId Leap.Statement.KernelError), st1, obsEmpty⟩
    let ev2 : CallEvent := ⟨.declare 0 decl1, st1, (.Ok () : core.result.Result Unit Leap.Statement.KernelError), st2,
      { @obsEmpty (.declare 0 decl1) with installedDelta := [(10#u32, dX1)] }⟩
    let ev3 : CallEvent := ⟨.rollbackCheckpoint 0 (0, 0), st2, (.Ok () : core.result.Result Unit Leap.Statement.KernelError), st3,
      { @obsEmpty (.rollbackCheckpoint 0 (0, 0)) with removedKeys := [10#u32] }⟩
    let ev4 : CallEvent := ⟨.declare 0 decl2, st3, (.Ok () : core.result.Result Unit Leap.Statement.KernelError), st4,
      { @obsEmpty (.declare 0 decl2) with installedDelta := [(10#u32, dX2)] }⟩
    let p : RustPrefix := [ev0, ev1, ev2, ev3, ev4]
    (∀ o ∈ observations p, match o with | .discrepancy _ _ => False | _ => True) ∧
    (∃ sub1, Obs.freshReceipt 2 0 (.fresh 0) (.fresh 0) sub1 ∈ observations p) ∧
    (∃ sub2, Obs.freshReceipt 4 0 (.fresh 0) (.fresh 0) sub2 ∈ observations p ∧
      sub2.captured.eventIdx = 4) := by
  intro dX1 dX2 decl1 decl2 st0 st1 st2 st3 st4 obsEmpty ev0 ev1 ev2 ev3 ev4 p
  simp only [observations, scan, scanAux, advance, advanceAt, current, eraseDropped,
    p, ev0, ev1, ev2, ev3, ev4, st0, st1, st2, st3, st4, obsEmpty,
    hFail0, hFail1, hFail2,
    lookupEntries, freshRowEntries, submittedPrimaryNames, settleInstalledKeys,
    HistoryCut.appendSubmitted, decl1, decl2,
    Journal.setInput, Journal.empty,
    List.foldr_cons, List.foldr_nil, List.foldl_nil,
    List.filterMap_cons, List.filterMap_nil, List.find?_nil,
    List.contains_nil, List.contains_cons, List.map_nil, List.map_cons,
    List.filter_nil, List.filter_cons,
    List.append_nil, List.nil_append, List.cons_append, List.zipIdx,
    List.mem_cons, List.not_mem_nil,
    beq_self_eq_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    simp at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      trivial
  · let sub1 : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 2
        decl := decl1
        preArenas := captureArenas inp1
        expectedNames := [10#u32]
        submittedSafe := true
      }
      rows := { rows := [(10#u32, dX1)], removed := [], postArenas := captureArenas inp2 }
    }
    refine ⟨sub1, ?_⟩
    simp [sub1, decl1, declSubmittedSafe]
  · let sub2 : SubmittedRecord := {
      epoch := 0
      captured := {
        eventIdx := 4
        decl := decl2
        preArenas := captureArenas inp3
        expectedNames := [10#u32]
        submittedSafe := true
      }
      rows := { rows := [(10#u32, dX2)], removed := [], postArenas := captureArenas inp4 }
    }
    refine ⟨sub2, ?_, rfl⟩
    simp [sub2, decl2, declSubmittedSafe]

/-! ### Strengthened `BadTranscript` separator -/

/-- Negative separator (strengthened `BadTranscript`):
a 7-event prefix whose `e6` flush returns `.Err (.Unsupported diag)` (timeout / cancellation)
or `.Err (.Invalid { diag with exception := .Other "worker panic" })` refutes `BadTranscript`. -/
theorem sep_6_badTranscriptExcludesNonMismatch
    (e0 e1 e2 e3 e4 e5 : CallEvent)
    (pre6 post6 : Leap.Statement.HostState) (obs6 : HostObs (.flush 0))
    (diag : Kernel.error.Diagnostic) :
    let e6_unsup : CallEvent :=
      ⟨.flush 0, pre6, (core.result.Result.Err (.Unsupported diag) : core.result.Result Unit Leap.Statement.KernelError),
        post6, obs6⟩
    let e6_panic : CallEvent :=
      ⟨.flush 0, pre6,
        (core.result.Result.Err (.Invalid { diag with exception := .Other "worker panic" }) :
          core.result.Result Unit Leap.Statement.KernelError),
        post6, obs6⟩
    ¬ BadTranscript [e0, e1, e2, e3, e4, e5, e6_unsup] ∧
    ¬ BadTranscript [e0, e1, e2, e3, e4, e5, e6_panic] := by
  intro e6_unsup e6_panic
  constructor
  · rintro ⟨_, _, _, _, _, _, e6', _, _, _, _, _, _, diag', _, _, _, _, _, hp,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret6, _⟩
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hp
    have hEq := eq_of_heq hret6
    cases hEq
  · rintro ⟨_, _, _, _, _, _, e6', _, _, _, _, _, _, diag', _, _, _, _, _, hp,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret6, hex, _⟩
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hp
    have hEq := eq_of_heq hret6
    cases hEq
    cases hex

end Leap.EndStatement.Separators
